import Greedy
import Check
namespace Check
noncomputable section

/-! ### Checking that every clause survives the extension -/

def c3 (t : At) : At := mapAt (fun v => 3 + v) t

def occ (v : Nat) (t : At) : Bool := Nat.beq t.1 v || (Nat.beq t.2.1 v || Nat.beq t.2.2 v)

/-- head variables that do not occur in the body -/
def Cl.free (c : Cl) : List Nat := c.hv.filter fun v => !(c.body.any (occ v))

def spl : List Nat → St → List St
  | [], st => [st]
  | v :: vs, st => spl vs ⟨st.s, st.F, st.r (3 + v) :: st.O⟩ ++ spl vs (st.merge (3 + v) 2)

def chkCl (I : List Cl) (N : List En) (c : Cl) (hs : List Hint) : Option (List Hint) :=
  foldO (go I N c.eq (c3 c.hd) (c.body.map c3) 0) (spl c.free ⟨[], [], [0, 1]⟩) hs

def chkI (I : List Cl) (N : List En) : List Cl → List Hint → Bool
  | [], _ => true
  | c :: cs, hs => match chkCl I N c hs with
    | none => false
    | some hs' => chkI I N cs hs'

def atLt (k : Nat) (t : At) : Bool := Nat.blt t.1 k && (Nat.blt t.2.1 k && Nat.blt t.2.2 k)

def wfE (e : En) : Bool := atLt 64 e.hd && e.cfg.all (atLt 64)
def wfC (c : Cl) : Bool := atLt 61 c.hd && c.body.all (atLt 61)

def isNew : List En → Bool
  | e :: _ => !e.dg && (e.cfg.isEmpty && (Nat.beq e.hd.1 0 && (Nat.beq e.hd.2.1 1 && Nat.beq e.hd.2.2 2)))
  | [] => false

variable {R : Rel} {n : Nat} {ν : Nat → Nat} {st : St}

theorem atLt_iff {k : Nat} {t : At} : atLt k t = true ↔ t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k := by
  unfold atLt; simp [Nat.blt_eq]

theorem spl_sound (h2 : ν 2 = n) : ∀ {vs st}, Sem R n ν st → (∀ v ∈ vs, ν (3 + v) < n + 1) →
    ∃ st' ∈ spl vs st, Sem R n ν st'
  | [], st, h, _ => ⟨st, by simp [spl], h⟩
  | v :: vs, st, h, hv => by
    have hv0 := hv v (by simp)
    by_cases hlt : ν (3 + v) < n
    · obtain ⟨s, hs, h'⟩ := spl_sound h2 (vs := vs) (st := ⟨st.s, st.F, st.r (3 + v) :: st.O⟩)
        ⟨h.s, h.F, by
          intro o ho; rcases List.mem_cons.1 ho with rfl | ho
          · rw [h.r]; exact hlt
          · exact h.O o ho⟩ (fun u hu => hv u (by simp [hu]))
      exact ⟨s, by unfold spl; exact List.mem_append_left _ hs, h'⟩
    · obtain ⟨s, hs, h'⟩ := spl_sound h2 (vs := vs) (st := st.merge (3 + v) 2)
        (h.merge (by omega)) (fun u hu => hv u (by simp [hu]))
      exact ⟨s, by unfold spl; exact List.mem_append_right _ hs, h'⟩

theorem allOk_of {N : List En} : ∀ {us i}, (∀ k t, us[k]? = some t → AtOk R n ν N (i + k) t) → AllOk R n ν N i us
  | [], _, _ => trivial
  | u :: us, i, h => ⟨by simpa using h 0 u (by simp), allOk_of fun k t hk => by
      have := h (k + 1) t (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega]⟩

theorem ext_holds {I : List Cl} {N : List En} (B : Bdd R n) (hI : ∀ c ∈ I, c.holds R n) {a b : Nat} (ha : a < n)
    (hb : b < n) (und : ∀ z, ¬ R a b z) (wN : N.all wfE = true) {c : Cl} (wc : wfC c = true) {hs hs'}
    (e : chkCl I N c hs = some hs') : c.holds (Plus R n a b N) (n + 1) := by
  intro f hf hbody
  -- choose, for every body atom, the entry instance (if any) that provides it
  have pick : ∀ i : Nat, ∃ g : Nat → Nat, ∀ t, c.body[i]? = some t → sat R f t ∨ ∃ e ∈ N, g 0 = a ∧ g 1 = b ∧ g 2 = n ∧
      (e.dg = true → a = b) ∧ (∀ u ∈ e.cfg, sat R g u) ∧ (∀ v ∈ [e.hd.1, e.hd.2.1, e.hd.2.2], v ≠ 2 → g v < n) ∧
      f t.1 = g e.hd.1 ∧ f t.2.1 = g e.hd.2.1 ∧ f t.2.2 = g e.hd.2.2 := by
    intro i
    cases hi : c.body[i]? with
    | none => exact ⟨fun _ => 0, fun t h => by cases h⟩
    | some t =>
      rcases hbody t (List.mem_of_getElem? hi) with h | ⟨e, he, g, h⟩
      · exact ⟨fun _ => 0, fun u hu => by cases hu; exact Or.inl h⟩
      · exact ⟨g, fun u hu => by cases hu; exact Or.inr ⟨e, he, h⟩⟩
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice pick
  let ν : Nat → Nat := fun x => if x < 64 then (if x = 0 then a else if x = 1 then b else if x = 2 then n else f (x - 3))
    else τ (x / 64 - 1) (x % 64)
  have ν0 : ν 0 = a := by simp [ν]
  have ν1 : ν 1 = b := by simp [ν]
  have ν2 : ν 2 = n := by simp [ν]
  have ν3 : ∀ v, v < 61 → ν (3 + v) = f v := by
    intro v hv; simp only [ν]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega
  have νn : ∀ i v, v < 64 → τ i 0 = a → τ i 1 = b → τ i 2 = n → ν (nd i v) = τ i v := by
    intro i v hv h0 h1 h2
    unfold nd
    cases hb : Nat.blt v 3 with
    | true =>
      have : v < 3 := by simpa [Nat.blt_eq] using hb
      simp only [Bool.cond_true]
      rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
      · rw [ν0, h0]
      · rw [ν1, h1]
      · rw [ν2, h2]
    | false =>
      simp only [Bool.cond_false, ν]
      rw [ite_eq_right (by omega), show (64 * (i + 1) + v) / 64 - 1 = i by omega, show (64 * (i + 1) + v) % 64 = v by omega]
  have und' : ∀ z, ¬ R (ν 0) (ν 1) z := by rw [ν0, ν1]; exact und
  unfold wfC at wc
  simp only [Bool.and_eq_true, List.all_eq_true] at wc
  have whd := atLt_iff.1 wc.1
  have wbd := fun t ht => atLt_iff.1 (wc.2 t ht)
  have wN' : ∀ e ∈ N, (e.hd.1 < 64 ∧ e.hd.2.1 < 64 ∧ e.hd.2.2 < 64) ∧ ∀ t ∈ e.cfg, t.1 < 64 ∧ t.2.1 < 64 ∧ t.2.2 < 64 := by
    intro e he
    have := List.all_eq_true.1 wN e he
    unfold wfE at this
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact ⟨atLt_iff.1 this.1, fun t ht => atLt_iff.1 (this.2 t ht)⟩
  have ok : AllOk R n ν N 0 (c.body.map c3) := by
    apply allOk_of
    intro k t hk
    rw [List.getElem?_map] at hk
    cases hk' : c.body[k]? with
    | none => simp [hk'] at hk
    | some u =>
      simp only [hk', Option.map_some, Option.some.injEq] at hk
      subst hk
      have wu := wbd u (List.mem_of_getElem? hk')
      rw [Nat.zero_add]
      rcases hτ k u hk' with h | ⟨e, he, g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
      · left
        show R (ν (3 + u.1)) (ν (3 + u.2.1)) (ν (3 + u.2.2))
        rw [ν3 _ wu.1, ν3 _ wu.2.1, ν3 _ wu.2.2]; exact h
      · right
        have we := wN' e he
        have key : ∀ v, v < 64 → ν (nd k v) = τ k v := fun v hv => νn k v hv g0 g1 g2
        refine ⟨e, he, by rw [ν0, ν1]; exact g3, ?_, ?_, ?_, ?_, ?_⟩
        · intro w hw
          have ww := we.2 w hw
          show R (ν (nd k w.1)) (ν (nd k w.2.1)) (ν (nd k w.2.2))
          rw [key _ ww.1, key _ ww.2.1, key _ ww.2.2]; exact g4 w hw
        · intro v hv hv2
          have : v < 64 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact we.1.1
            · exact we.1.2.1
            · exact we.1.2.2
          rw [key v this]; exact g5 v hv hv2
        · show ν (3 + u.1) = _; rw [ν3 _ wu.1, key _ we.1.1]; exact g6
        · show ν (3 + u.2.1) = _; rw [ν3 _ wu.2.1, key _ we.1.2.1]; exact g7
        · show ν (3 + u.2.2) = _; rw [ν3 _ wu.2.2, key _ we.1.2.2]; exact g8
  have h0 : Sem R n ν ⟨[], [], [0, 1]⟩ := ⟨by simp, by simp, by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [ν0]; exact ha
    · rw [ν1]; exact hb⟩
  have hvlt : ∀ v ∈ c.hv, v < 61 := by
    intro v hv
    unfold Cl.hv at hv
    cases hq : c.eq with
    | true => simp only [hq, Bool.cond_true, List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> omega
    | false =>
      simp only [hq, Bool.cond_false, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> omega
  obtain ⟨s, hs, hS⟩ := spl_sound ν2 h0 (vs := c.free) (fun v hv => by
    have hv' := (List.mem_filter.1 hv).1
    rw [ν3 v (hvlt v hv')]; exact hf v hv')
  unfold chkCl at e
  obtain ⟨p, q, hg⟩ := foldO_sound e s hs (hS.bad B ν2 und')
  have G := go_sound B hI ν2 und' hS ok hg
  unfold Goal at G
  unfold Cl.concl
  cases hq : c.eq with
  | true =>
    simp only [hq, ite_true] at G ⊢
    have : ν (3 + c.hd.1) = ν (3 + c.hd.2.1) := G
    rwa [ν3 _ whd.1, ν3 _ whd.2.1] at this
  | false =>
    simp only [hq, Bool.false_eq_true, ite_false] at G ⊢
    have : Plus R n (ν 0) (ν 1) N (ν (3 + c.hd.1)) (ν (3 + c.hd.2.1)) (ν (3 + c.hd.2.2)) := G
    rwa [ν0, ν1, ν3 _ whd.1, ν3 _ whd.2.1, ν3 _ whd.2.2] at this

theorem chkI_sound {I : List Cl} {N : List En} : ∀ {cs hs}, chkI I N cs hs = true →
    ∀ c ∈ cs, ∃ h1 h2, chkCl I N c h1 = some h2
  | [], _, _, c, hc => by simp at hc
  | c :: cs, hs, e, d, hd => by
    unfold chkI at e
    cases hk : chkCl I N c hs with
    | none => simp [hk] at e
    | some h1 =>
      simp only [hk] at e
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, _, hk⟩
      · exact chkI_sound e d hd

/-! ### States and the limit -/

structure State (I : List Cl) where
  R : Rel
  n : Nat
  B : Bdd R n
  h : ∀ c ∈ I, c.holds R n

def State.le {I : List Cl} (s t : State I) : Prop := s.n ≤ t.n ∧ ∀ x y z, s.R x y z → t.R x y z

theorem State.le_refl {I : List Cl} (s : State I) : s.le s := ⟨Nat.le_refl _, fun _ _ _ h => h⟩
theorem State.le_trans {I : List Cl} {s t u : State I} (h : s.le t) (h' : t.le u) : s.le u :=
  ⟨Nat.le_trans h.1 h'.1, fun x y z k => h'.2 x y z (h.2 x y z k)⟩

theorem try1 {I : List Cl} {N : List En} (wN : N.all wfE = true) (wI : I.all wfC = true) (hN : isNew N = true) {hs}
    (chk : chkI I N I hs = true) (s : State I) (a b : Nat) (ha : a < s.n) (hb : b < s.n) :
    ∃ t : State I, s.le t ∧ ∃ z, t.R a b z := by
  by_cases h : ∃ z, s.R a b z
  · exact ⟨s, s.le_refl, h⟩
  · have und : ∀ z, ¬ s.R a b z := fun z hz => h ⟨z, hz⟩
    refine ⟨⟨Plus s.R s.n a b N, s.n + 1, ?_, ?_⟩, ⟨Nat.le_succ _, fun _ _ _ h => Or.inl h⟩, s.n, ?_⟩
    · rintro x y z (h | ⟨e, he, g, g0, g1, g2, g3, g4, g5, rfl, rfl, rfl⟩)
      · have := s.B _ _ _ h; omega
      · have key : ∀ v ∈ [e.hd.1, e.hd.2.1, e.hd.2.2], g v < s.n + 1 := by
          intro v hv
          by_cases h2 : v = 2
          · subst h2; omega
          · have := g5 v hv h2; omega
        exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩
    · intro c hc
      obtain ⟨h1, h2, e⟩ := chkI_sound chk c hc
      exact ext_holds s.B s.h ha hb und wN (List.all_eq_true.1 wI c hc) e
    · right
      cases N with
      | nil => simp [isNew] at hN
      | cons e N =>
        unfold isNew at hN
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hN
        obtain ⟨d, k, h1, h2, h3⟩ := hN
        have h1 := Nat.eq_of_beq_eq_true h1
        have h2 := Nat.eq_of_beq_eq_true h2
        have h3 := Nat.eq_of_beq_eq_true h3
        refine ⟨e, by simp, fun v => if v = 0 then a else if v = 1 then b else s.n, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [d]
        · simp [k]
        · rw [h1, h2, h3]; intro v hv hv2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · simpa using ha
          · simpa using hb
          · exact absurd rfl hv2
        · simp [h1]
        · simp [h2]
        · simp [h3]

open Greedy (pairAt pairAt_surj)

theorem tryAll {I : List Cl} (T : ∀ (s : State I) (a b : Nat), a < s.n → b < s.n → ∃ t : State I, s.le t ∧ ∃ z, t.R a b z)
    (s : State I) : ∀ k, ∃ t : State I, s.le t ∧ ∀ i, i ≤ k → (pairAt i).1 < s.n → (pairAt i).2 < s.n →
      ∃ z, t.R (pairAt i).1 (pairAt i).2 z := by
  have one : ∀ (u : State I), s.le u → ∀ i, ∃ t : State I, u.le t ∧ ((pairAt i).1 < s.n → (pairAt i).2 < s.n →
      ∃ z, t.R (pairAt i).1 (pairAt i).2 z) := by
    intro u hu i
    by_cases h : (pairAt i).1 < s.n ∧ (pairAt i).2 < s.n
    · obtain ⟨t, h1, h2⟩ := T u _ _ (Nat.lt_of_lt_of_le h.1 hu.1) (Nat.lt_of_lt_of_le h.2 hu.1)
      exact ⟨t, h1, fun _ _ => h2⟩
    · exact ⟨u, u.le_refl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨t, h1, h2⟩ := one s s.le_refl 0
    exact ⟨t, h1, fun i hi => by have : i = 0 := by omega
                                 subst this; exact h2⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨t, h1, h2⟩ := one u hu (k + 1)
    refine ⟨t, State.le_trans hu h1, fun i hi ha hb => ?_⟩
    by_cases hk : i ≤ k
    · obtain ⟨z, hz⟩ := h i hk ha hb; exact ⟨z, h1.2 _ _ _ hz⟩
    · have : i = k + 1 := by omega
      subst this; exact h2 ha hb

/-- the limit: an increasing chain in which every product of elements that ever appear is eventually defined -/
theorem exists_chain {I : List Cl} (T : ∀ (s : State I) (a b : Nat), a < s.n → b < s.n → ∃ t : State I, s.le t ∧ ∃ z, t.R a b z)
    (s0 : State I) : ∃ S : Nat → State I, S 0 = s0 ∧ (∀ i j, i ≤ j → (S i).le (S j)) ∧
      ∀ k a b, a < (S k).n → b < (S k).n → ∃ j z, (S j).R a b z := by
  let S : Nat → State I := fun k => Nat.rec s0 (fun k s => Classical.choose (tryAll T s k)) k
  have hS : ∀ k, (S k).le (S (k + 1)) ∧ ∀ i, i ≤ k → (pairAt i).1 < (S k).n → (pairAt i).2 < (S k).n →
      ∃ z, (S (k + 1)).R (pairAt i).1 (pairAt i).2 z := fun k => Classical.choose_spec (tryAll T (S k) k)
  have mono : ∀ i j, i ≤ j → (S i).le (S j) := by
    intro i j h
    induction h with
    | refl => exact State.le_refl _
    | step _ ih => exact State.le_trans ih (hS _).1
  refine ⟨S, rfl, mono, fun k a b ha hb => ?_⟩
  obtain ⟨i, hi⟩ := pairAt_surj a b
  have h := (hS (max i k)).2 i (Nat.le_max_left i k)
  rw [hi] at h
  have hk := (mono k (max i k) (Nat.le_max_right i k)).1
  obtain ⟨z, hz⟩ := h (Nat.lt_of_lt_of_le ha hk) (Nat.lt_of_lt_of_le hb hk)
  exact ⟨max i k + 1, z, hz⟩

end
end Check
