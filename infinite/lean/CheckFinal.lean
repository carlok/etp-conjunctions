import CheckSound
namespace Check
noncomputable section

/-! ### The finite starting table -/

def lk : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | p :: s, x => bif Nat.beq x p.1 then some p.2 else lk s x

def setv (σ : List (Nat × Nat)) (x p : Nat) : Option (List (Nat × Nat)) :=
  match lk σ x with
  | some q => bif Nat.beq q p then some σ else none
  | none => some ((x, p) :: σ)

def uni (σ : List (Nat × Nat)) (t w : At) : Option (List (Nat × Nat)) :=
  match setv σ t.1 w.1 with
  | none => none
  | some σ => match setv σ t.2.1 w.2.1 with
    | none => none
    | some σ => setv σ t.2.2 w.2.2

def oeq : Option Nat → Option Nat → Bool
  | some x, some y => Nat.beq x y
  | _, _ => false

def headOk (Tb : List At) (c : Cl) (σ : List (Nat × Nat)) : Bool :=
  bif c.eq then oeq (lk σ c.hd.1) (lk σ c.hd.2.1)
  else Tb.any fun w => oeq (lk σ c.hd.1) (some w.1) && (oeq (lk σ c.hd.2.1) (some w.2.1) &&
    oeq (lk σ c.hd.2.2) (some w.2.2))

def fin (Tb : List At) (m : Nat) (c : Cl) : List Nat → List (Nat × Nat) → Bool
  | [], σ => headOk Tb c σ
  | v :: vs, σ => (List.range m).all fun p => match setv σ v p with
    | none => true
    | some σ' => fin Tb m c vs σ'

def tab (Tb : List At) (m : Nat) (c : Cl) : List At → List (Nat × Nat) → Bool
  | [], σ => fin Tb m c c.free σ
  | t :: ts, σ => Tb.all fun w => match uni σ t w with
    | none => true
    | some σ' => tab Tb m c ts σ'

def TR (Tb : List At) : Rel := fun x y z => (x, y, z) ∈ Tb

def Agr (f : Nat → Nat) (σ : List (Nat × Nat)) : Prop := ∀ p ∈ σ, f p.1 = p.2

theorem lk_sound {f : Nat → Nat} : ∀ {σ x q}, Agr f σ → lk σ x = some q → f x = q
  | [], _, _, _, h => by simp [lk] at h
  | p :: σ, x, q, hA, h => by
    unfold lk at h
    cases hb : Nat.beq x p.1 with
    | true =>
      simp only [hb, Bool.cond_true, Option.some.injEq] at h
      rw [Nat.eq_of_beq_eq_true hb, ← h]; exact hA p (by simp)
    | false =>
      simp only [hb, Bool.cond_false] at h
      exact lk_sound (fun r hr => hA r (by simp [hr])) h

theorem setv_sound {f : Nat → Nat} {σ x p} (hA : Agr f σ) (h : f x = p) : ∃ σ', setv σ x p = some σ' ∧ Agr f σ' := by
  unfold setv
  cases hk : lk σ x with
  | none =>
    refine ⟨_, rfl, fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact h
    · exact hA r hr
  | some q =>
    have : q = p := (lk_sound hA hk).symm.trans h
    subst this
    exact ⟨σ, by simp, hA⟩

theorem uni_sound {f : Nat → Nat} {σ} {t w : At} (hA : Agr f σ) (h : (f t.1, f t.2.1, f t.2.2) = w) :
    ∃ σ', uni σ t w = some σ' ∧ Agr f σ' := by
  subst h
  obtain ⟨s1, h1, a1⟩ := setv_sound hA (rfl : f t.1 = f t.1)
  obtain ⟨s2, h2, a2⟩ := setv_sound a1 (rfl : f t.2.1 = f t.2.1)
  obtain ⟨s3, h3, a3⟩ := setv_sound a2 (rfl : f t.2.2 = f t.2.2)
  exact ⟨s3, by unfold uni; simp only [h1, h2, h3], a3⟩

theorem oeq_sound {f : Nat → Nat} {σ x y} (hA : Agr f σ) (h : oeq (lk σ x) (some y) = true) : f x = y := by
  cases hk : lk σ x with
  | none => simp [hk, oeq] at h
  | some q => simp only [hk, oeq] at h; rw [lk_sound hA hk]; exact Nat.eq_of_beq_eq_true h

theorem headOk_sound {Tb : List At} {c : Cl} {f σ} (hA : Agr f σ) (h : headOk Tb c σ = true) : c.concl (TR Tb) f := by
  unfold headOk at h
  unfold Cl.concl
  cases hq : c.eq with
  | true =>
    simp only [hq, Bool.cond_true] at h
    simp only [ite_true]
    cases h2 : lk σ c.hd.2.1 with
    | none => rw [h2] at h; cases h3 : lk σ c.hd.1 <;> simp [h3, oeq] at h
    | some y => rw [h2] at h; rw [oeq_sound hA h, lk_sound hA h2]
  | false =>
    simp only [hq, Bool.cond_false] at h
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨w, hw, he⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at he
    show (f c.hd.1, f c.hd.2.1, f c.hd.2.2) ∈ Tb
    rw [oeq_sound hA he.1, oeq_sound hA he.2.1, oeq_sound hA he.2.2]; exact hw

theorem fin_sound {Tb : List At} {m : Nat} {c : Cl} {f : Nat → Nat} : ∀ {vs σ}, (∀ v ∈ vs, f v < m) → Agr f σ →
    fin Tb m c vs σ = true → c.concl (TR Tb) f
  | [], σ, _, hA, h => headOk_sound hA h
  | v :: vs, σ, hv, hA, h => by
    unfold fin at h
    have h1 := List.all_eq_true.1 h (f v) (List.mem_range.2 (hv v (by simp)))
    obtain ⟨s, hs, a⟩ := setv_sound hA (rfl : f v = f v)
    simp only [hs] at h1
    exact fin_sound (fun u hu => hv u (by simp [hu])) a h1

theorem tab_sound {Tb : List At} {m : Nat} {c : Cl} {f : Nat → Nat} (hf : ∀ v ∈ c.hv, f v < m) : ∀ {ts σ}, Agr f σ →
    (∀ t ∈ ts, sat (TR Tb) f t) → tab Tb m c ts σ = true → c.concl (TR Tb) f
  | [], σ, hA, _, h => fin_sound (fun v hv => hf v (List.mem_filter.1 hv).1) hA h
  | t :: ts, σ, hA, ht, h => by
    unfold tab at h
    have h1 := List.all_eq_true.1 h _ (ht t (by simp))
    obtain ⟨s, hs, a⟩ := uni_sound (w := (f t.1, f t.2.1, f t.2.2)) hA rfl
    simp only [hs] at h1
    exact tab_sound hf a (fun u hu => ht u (by simp [hu])) h1

/-! ### Evaluating laws in tables -/

def find : List At → Nat → Nat → Option Nat
  | [], _, _ => none
  | w :: D, x, y => bif Nat.beq w.1 x && Nat.beq w.2.1 y then some w.2.2 else find D x y

def ev (D : List At) (f : Nat → Nat) : T → Option Nat
  | .v k => some (f k)
  | .m s t => match ev D f s with
    | none => none
    | some x => match ev D f t with
      | none => none
      | some y => find D x y

theorem find_mem : ∀ {D x y z}, find D x y = some z → (x, y, z) ∈ D
  | [], _, _, _, h => by simp [find] at h
  | w :: D, x, y, z, h => by
    unfold find at h
    cases hb : (Nat.beq w.1 x && Nat.beq w.2.1 y) with
    | true =>
      simp only [hb, Bool.cond_true, Option.some.injEq] at h
      simp only [Bool.and_eq_true] at hb
      rw [← Nat.eq_of_beq_eq_true hb.1, ← Nat.eq_of_beq_eq_true hb.2, ← h]; simp
    | false => simp only [hb, Bool.cond_false] at h; exact List.mem_cons_of_mem _ (find_mem h)

/-- if every row of `D`, read through `g`, is a true product, then `ev` computes `eval` -/
theorem ev_sound {M : Type} {op : M → M → M} {D : List At} {f : Nat → Nat} {F : Nat → M} {g : Nat → M}
    (hD : ∀ w ∈ D, op (g w.1) (g w.2.1) = g w.2.2) : ∀ {t p}, (∀ k, F k = g (f k)) → ev D f t = some p →
    eval op F t = g p
  | .v k, p, hF, h => by simp only [ev, Option.some.injEq] at h; subst h; exact hF k
  | .m s t, p, hF, h => by
    unfold ev at h
    cases h1 : ev D f s with
    | none => simp [h1] at h
    | some x =>
      cases h2 : ev D f t with
      | none => simp [h1, h2] at h
      | some y =>
        simp only [h1, h2] at h
        show op (eval op F s) (eval op F t) = _
        rw [ev_sound hD hF h1, ev_sound hD hF h2]
        exact hD _ (find_mem h)

/-- rows define new nodes `b, b+1, …` one after the other -/
def wfD : Nat → List At → Bool
  | _, [] => true
  | b, w :: D => Nat.blt w.1 b && (Nat.blt w.2.1 b && (Nat.beq w.2.2 b && wfD (b + 1) D))

theorem wfD_sound {M : Type} (op : M → M → M) : ∀ {D b} (g : Nat → M), wfD b D = true →
    ∃ g' : Nat → M, (∀ k, k < b → g' k = g k) ∧ ∀ w ∈ D, op (g' w.1) (g' w.2.1) = g' w.2.2
  | [], b, g, _ => ⟨g, fun _ _ => rfl, by simp⟩
  | w :: D, b, g, h => by
    unfold wfD at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h3 := Nat.eq_of_beq_eq_true h3
    obtain ⟨g', a, b'⟩ := wfD_sound op (fun k => if k = b then op (g w.1) (g w.2.1) else g k) h4
    refine ⟨g', fun k hk => ?_, fun u hu => ?_⟩
    · rw [a k (by omega)]; rw [ite_eq_right (by omega)]
    · rcases List.mem_cons.1 hu with rfl | hu
      · rw [a _ (by omega : u.1 < b + 1), a _ (by omega : u.2.1 < b + 1), a _ (by omega : u.2.2 < b + 1)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]
      · exact b' u hu

/-- variables of a term are below `b` -/
def T.lt (b : Nat) : T → Bool
  | .v k => Nat.blt k b
  | .m s t => s.lt b && t.lt b

theorem eval_congr {M : Type} {op : M → M → M} {F G : Nat → M} {b : Nat} (h : ∀ k, k < b → F k = G k) : ∀ {t : T},
    t.lt b = true → eval op F t = eval op G t
  | .v k, e => h k (by simpa [T.lt, Nat.blt_eq] using e)
  | .m s t, e => by
    simp only [T.lt, Bool.and_eq_true] at e
    show op _ _ = op _ _
    rw [eval_congr h e.1, eval_congr h e.2]

/-- certificate that a law follows from `I`: a table of its subterms and chase steps -/
structure LawCert where
  b : Nat
  D : List At
  q : List (Nat × List Nat)

def lawOk (I : List Cl) (l : Law) (c : LawCert) : Bool :=
  wfD c.b c.D && (l.1.lt c.b && (l.2.lt c.b &&
    match ev c.D (fun k => k) l.1, ev c.D (fun k => k) l.2, steps I ⟨[], c.D, []⟩ c.q with
    | some p, some q, some s => Nat.beq (s.r p) (s.r q)
    | _, _, _ => false))

/-! ### The certificate and its soundness -/

structure Cert where
  I : List Cl
  N : List En
  hints : List Hint
  m : Nat
  Tb : List At
  la : LawCert
  lb : LawCert
  /-- the assignment at which `C` fails, with values in the table -/
  gv : List Nat

def funCl : Cl := ⟨[(0, 1, 2), (0, 1, 3)], true, (2, 3, 0)⟩

def isFun : List Cl → Bool
  | ⟨[(0, 1, 2), (0, 1, 3)], true, (2, 3, 0)⟩ :: _ => true
  | _ => false

def goalBad (Tb : List At) (gv : List Nat) (l : Law) : Bool :=
  match ev Tb (nth gv) l.1, ev Tb (nth gv) l.2 with
  | some p, some q => !Nat.beq p q
  | _, _ => false

def check (A B C : Law) (c : Cert) : Bool :=
  isFun c.I && (c.I.all wfC && (c.N.all wfE && (isNew c.N && (Nat.blt 0 c.m && (c.Tb.all (atLt c.m) &&
    (c.gv.all (fun v => Nat.blt v c.m) && (goalBad c.Tb c.gv C && (lawOk c.I A c.la && (lawOk c.I B c.lb &&
      (c.I.all (fun d => tab c.Tb c.m d d.body []) && chkI c.I c.N c.I c.hints))))))))))

theorem isFun_mem {I : List Cl} (h : isFun I = true) : funCl ∈ I := by
  unfold isFun at h
  split at h
  · simp [funCl]
  · simp at h

theorem nth_lt {m : Nat} (hm : 0 < m) : ∀ {l : List Nat}, (∀ v ∈ l, v < m) → ∀ k, nth l k < m
  | [], _, k => by simpa [nth] using hm
  | x :: l, h, 0 => by simpa [nth] using h x (by simp)
  | x :: l, h, k + 1 => by simpa [nth] using nth_lt hm (fun v hv => h v (by simp [hv])) k

/-- **Soundness.** If the certificate checks, some magma satisfies `A` and `B` but not `C`. -/
theorem check_sound {A B C : Law} {c : Cert} (h : check A B C c = true) :
    ∃ (M : Type) (op : M → M → M), Models op A ∧ Models op B ∧ ¬ Models op C := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hF, wI, wN, hN, hm, hT, hg, hG, hA, hB, hTb, hK⟩ := h
  have hm : 0 < c.m := by simpa [Nat.blt_eq] using hm
  let s0 : State c.I := ⟨TR c.Tb, c.m, fun x y z hh => by
      have := atLt_iff.1 (List.all_eq_true.1 hT _ hh); exact this, fun d hd f hf hb =>
      tab_sound hf (by intro p hp; simp at hp) hb (List.all_eq_true.1 hTb d hd)⟩
  obtain ⟨S, hS0, mono, tot⟩ := exists_chain (try1 wN wI hN hK) s0
  -- the carrier: all elements that ever appear
  let M : Type := { x : Nat // ∃ k, x < (S k).n }
  have totM : ∀ x y : M, ∃ z : M, ∃ j, (S j).R x.1 y.1 z.1 := by
    rintro ⟨x, i, hi⟩ ⟨y, j, hj⟩
    obtain ⟨k, z, hz⟩ := tot (max i j) x y (Nat.lt_of_lt_of_le hi (mono _ _ (Nat.le_max_left i j)).1)
      (Nat.lt_of_lt_of_le hj (mono _ _ (Nat.le_max_right i j)).1)
    exact ⟨⟨z, k, ((S k).B _ _ _ hz).2.2⟩, k, hz⟩
  let op : M → M → M := fun x y => Classical.choose (totM x y)
  have hop : ∀ x y : M, ∃ j, (S j).R x.1 y.1 (op x y).1 := fun x y => Classical.choose_spec (totM x y)
  have uniq : ∀ {i j x y z w}, (S i).R x y z → (S j).R x y w → z = w := by
    intro i j x y z w h1 h2
    have h1 := (mono _ _ (Nat.le_max_left i j)).2 _ _ _ h1
    have h2 := (mono _ _ (Nat.le_max_right i j)).2 _ _ _ h2
    have hc := (S (max i j)).h _ (isFun_mem hF)
    have b1 := (S (max i j)).B _ _ _ h1
    have b2 := (S (max i j)).B _ _ _ h2
    have := hc (fun v => if v = 0 then x else if v = 1 then y else if v = 2 then z else w)
      (by intro v hv; simp only [funCl, Cl.hv, Bool.cond_true, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · simpa using b1.2.2
          · simpa using b2.2.2)
      (by intro t ht; simp only [funCl, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · simpa [sat] using h1
          · simpa [sat] using h2)
    simpa [Cl.concl, funCl] using this
  have opeq : ∀ {j} {x y z : M}, (S j).R x.1 y.1 z.1 → op x y = z := by
    intro j x y z hh
    obtain ⟨i, hi⟩ := hop x y
    exact Subtype.ext (uniq hi hh)
  have law : ∀ {l : Law} {lc : LawCert}, lawOk c.I l lc = true → Models op l := by
    intro l lc hl f
    unfold lawOk at hl
    simp only [Bool.and_eq_true] at hl
    obtain ⟨h1, h2, h3, h4⟩ := hl
    obtain ⟨g, hg1, hg2⟩ := wfD_sound op f h1
    cases e1 : ev lc.D (fun k => k) l.1 with
    | none => simp [e1] at h4
    | some p =>
      cases e2 : ev lc.D (fun k => k) l.2 with
      | none => simp [e1, e2] at h4
      | some q =>
        cases e3 : steps c.I ⟨[], lc.D, []⟩ lc.q with
        | none => simp [e1, e2, e3] at h4
        | some s =>
          simp only [e1, e2, e3] at h4
          rw [eval_congr (fun k hk => (hg1 k hk).symm) h2, eval_congr (fun k hk => (hg1 k hk).symm) h3,
            ev_sound hg2 (fun _ => rfl) e1, ev_sound hg2 (fun _ => rfl) e2]
          -- a stage at which all rows of `D` are present
          have stage : ∀ D : List At, (∀ w ∈ D, op (g w.1) (g w.2.1) = g w.2.2) →
              ∃ k, ∀ w ∈ D, (S k).R (g w.1).1 (g w.2.1).1 (g w.2.2).1 := by
            intro D
            induction D with
            | nil => intro _; exact ⟨0, by simp⟩
            | cons w D ih =>
              intro hD
              obtain ⟨k, hk⟩ := ih (fun u hu => hD u (by simp [hu]))
              obtain ⟨j, hj⟩ := hop (g w.1) (g w.2.1)
              rw [hD w (by simp)] at hj
              refine ⟨max k j, fun u hu => ?_⟩
              rcases List.mem_cons.1 hu with rfl | hu
              · exact (mono _ _ (Nat.le_max_right k j)).2 _ _ _ hj
              · exact (mono _ _ (Nat.le_max_left k j)).2 _ _ _ (hk u hu)
          obtain ⟨k, hk⟩ := stage lc.D hg2
          have h0 : Sem (S k).R (S k).n (fun v => (g v).1) ⟨[], lc.D, []⟩ := ⟨by simp, hk, by simp⟩
          exact Subtype.ext ((steps_sound (S k).B (S k).h h0 e3).beq h4)
  refine ⟨M, op, law hA, law hB, fun hC => ?_⟩
  unfold goalBad at hG
  have hgv : ∀ k, nth c.gv k < c.m := nth_lt hm (fun v hv => by simpa [Nat.blt_eq] using List.all_eq_true.1 hg v hv)
  have hn0 : (S 0).n = c.m := by rw [hS0]
  let emb : Nat → M := fun x => if hx : x < c.m then ⟨x, 0, by rw [hn0]; exact hx⟩ else ⟨0, 0, by rw [hn0]; exact hm⟩
  have emb1 : ∀ x, x < c.m → (emb x).1 = x := by intro x hx; simp [emb, hx]
  have rows : ∀ w ∈ c.Tb, op (emb w.1) (emb w.2.1) = emb w.2.2 := by
    intro w hw
    have b := atLt_iff.1 (List.all_eq_true.1 hT _ hw)
    apply opeq (j := 0)
    rw [emb1 _ b.1, emb1 _ b.2.1, emb1 _ b.2.2, hS0]; exact hw
  have hlt : ∀ {t p}, ev c.Tb (nth c.gv) t = some p → p < c.m := by
    intro t p hp
    cases t with
    | v k => simp only [ev, Option.some.injEq] at hp; rw [← hp]; exact hgv k
    | m s t =>
      unfold ev at hp
      cases h1 : ev c.Tb (nth c.gv) s with
      | none => simp [h1] at hp
      | some x =>
        cases h2 : ev c.Tb (nth c.gv) t with
        | none => simp [h1, h2] at hp
        | some y =>
          simp only [h1, h2] at hp
          exact (atLt_iff.1 (List.all_eq_true.1 hT _ (find_mem hp))).2.2
  cases e1 : ev c.Tb (nth c.gv) C.1 with
  | none => simp [e1] at hG
  | some p =>
    cases e2 : ev c.Tb (nth c.gv) C.2 with
    | none => simp [e1, e2] at hG
    | some q =>
      simp only [e1, e2, Bool.not_eq_true'] at hG
      have := hC (fun k => emb (nth c.gv k))
      rw [ev_sound rows (fun _ => rfl) e1, ev_sound rows (fun _ => rfl) e2] at this
      have h' := congrArg Subtype.val this
      rw [emb1 _ (hlt e1), emb1 _ (hlt e2)] at h'
      subst h'
      simp at hG

end
end Check
