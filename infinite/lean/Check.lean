/-
A verified checker for greedy certificates (no Mathlib, no native_decide).

A certificate for "A ∧ B does not imply C" consists of
* `I`  : Horn clauses over a partial operation (first one: functionality),
* `N`  : the entries added when an undefined product `a ◇ b` is set to a new element `c`,
* `T`  : a finite partial table on `{0,…,m-1}` satisfying `I` in which `C` fails,
* hints: for every way a clause body can match old and new entries, the chase steps that close the case.
`check_sound` : if `check` evaluates to `true`, then some magma satisfies A and B but not C.
-/
namespace Check
noncomputable section

/-! ### Terms and laws -/

inductive T where
  | v (n : Nat)
  | m (s t : T)

def eval {M : Type} (op : M → M → M) (f : Nat → M) : T → M
  | .v n => f n
  | .m s t => op (eval op f s) (eval op f t)

abbrev Law := T × T

def Models {M : Type} (op : M → M → M) (l : Law) : Prop := ∀ f : Nat → M, eval op f l.1 = eval op f l.2

/-! ### Certificates -/

abbrev At := Nat × Nat × Nat

structure Cl where
  body : List At
  eq : Bool
  hd : At

structure En where
  dg : Bool
  cfg : List At
  hd : At

abbrev Rel := Nat → Nat → Nat → Prop

def sat (R : Rel) (f : Nat → Nat) (t : At) : Prop := R (f t.1) (f t.2.1) (f t.2.2)

def Cl.concl (R : Rel) (f : Nat → Nat) (c : Cl) : Prop :=
  if c.eq = true then f c.hd.1 = f c.hd.2.1 else sat R f c.hd

/-- variables of the head (for an equation, the third slot is ignored) -/
def Cl.hv (c : Cl) : List Nat := bif c.eq then [c.hd.1, c.hd.2.1] else [c.hd.1, c.hd.2.1, c.hd.2.2]

/-- `R` lives on `{0,…,n-1}`. -/
def Bdd (R : Rel) (n : Nat) : Prop := ∀ x y z, R x y z → x < n ∧ y < n ∧ z < n

/-- `c` holds in the partial structure `R` on `{0,…,n-1}`. -/
def Cl.holds (R : Rel) (n : Nat) (c : Cl) : Prop :=
  ∀ f : Nat → Nat, (∀ v ∈ c.hv, f v < n) → (∀ t ∈ c.body, sat R f t) → c.concl R f

/-! ### Forcing evaluation

The kernel evaluates by name; these identity-like combinators make it compute a value before passing it on. -/

def fN {β : Type} (n : Nat) (k : Nat → β) : β := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

@[simp] theorem fN_eq {β : Type} (n : Nat) (k : Nat → β) : fN n k = k n := by cases n <;> rfl

def fL {α β : Type} (f : α → (α → β) → β) (l : List α) : (List α → β) → β :=
  List.rec (fun k => k []) (fun x _ ih k => f x fun x' => ih fun l' => k (x' :: l')) l

theorem fL_eq {α β : Type} {f : α → (α → β) → β} (hf : ∀ x k, f x k = k x) : ∀ (l : List α) (k : List α → β),
    fL f l k = k l
  | [], _ => rfl
  | x :: l, k => by
    show f x (fun x' => fL f l fun l' => k (x' :: l')) = _
    rw [hf, fL_eq hf l]

def fP {β : Type} (p : Nat × Nat) (k : Nat × Nat → β) : β := fN p.1 fun a => fN p.2 fun b => k (a, b)
def fA {β : Type} (p : At) (k : At → β) : β := fN p.1 fun a => fN p.2.1 fun b => fN p.2.2 fun c => k (a, b, c)

@[simp] theorem fP_eq {β : Type} (p : Nat × Nat) (k : Nat × Nat → β) : fP p k = k p := by simp [fP]
@[simp] theorem fA_eq {β : Type} (p : At) (k : At → β) : fA p k = k p := by simp [fA]

/-- `l.any f` and `l.all f` through the recursor, which the kernel unfolds faster -/
def anyL {α : Type} (f : α → Bool) (l : List α) : Bool := List.rec false (fun x _ ih => bif f x then true else ih) l
def allL {α : Type} (f : α → Bool) (l : List α) : Bool := List.rec true (fun x _ ih => bif f x then ih else false) l
def mapL {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun x _ ih => f x :: ih) l

@[simp] theorem anyL_eq {α : Type} (f : α → Bool) (l : List α) : anyL f l = l.any f := by
  induction l with
  | nil => rfl
  | cons x l ih => show (bif f x then true else anyL f l) = _; rw [ih]; cases h : f x <;> simp [h]
@[simp] theorem allL_eq {α : Type} (f : α → Bool) (l : List α) : allL f l = l.all f := by
  induction l with
  | nil => rfl
  | cons x l ih => show (bif f x then allL f l else false) = _; rw [ih]; cases h : f x <;> simp [h]
@[simp] theorem mapL_eq {α β : Type} (f : α → β) (l : List α) : mapL f l = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => show f x :: mapL f l = _; rw [ih]; rfl

/-! ### Symbolic states -/

structure St where
  s : List (Nat × Nat)
  F : List At
  O : List Nat

def look (s : List (Nat × Nat)) (x : Nat) : Nat :=
  List.rec x (fun p _ ih => bif Nat.beq x p.1 then p.2 else ih) s

def St.r (st : St) (x : Nat) : Nat := look st.s x

def fSt {β : Type} (st : St) (k : St → β) : β :=
  fL fP st.s fun s => fL fA st.F fun F => fL fN st.O fun O => k ⟨s, F, O⟩

@[simp] theorem fSt_eq {β : Type} (st : St) (k : St → β) : fSt st k = k st := by
  simp [fSt, fL_eq fP_eq, fL_eq fA_eq, fL_eq fN_eq]

/-- replace `y` by `x` -/
def rpl (x y z : Nat) : Nat := bif Nat.beq z y then x else z

/-- facts and old nodes are kept in terms of representatives -/
def St.merge (st : St) (x y : Nat) : St :=
  fN (st.r x) fun x' => fN (st.r y) fun y' =>
  bif Nat.beq x' y' then st
  else ⟨(y', x') :: mapL (fun p => (p.1, rpl x' y' p.2)) st.s,
    mapL (fun f => (rpl x' y' f.1, rpl x' y' f.2.1, rpl x' y' f.2.2)) st.F, mapL (rpl x' y') st.O⟩

def St.bad (st : St) : Bool :=
  fN (st.r 2) fun c => fN (st.r 0) fun a => fN (st.r 1) fun b =>
  bif anyL (fun o => Nat.beq o c) st.O then true else
    anyL (fun f => bif Nat.beq f.1 a then bif Nat.beq f.2.1 b then true else (bif Nat.beq f.1 c then true else
        bif Nat.beq f.2.1 c then true else Nat.beq f.2.2 c)
      else (bif Nat.beq f.1 c then true else bif Nat.beq f.2.1 c then true else Nat.beq f.2.2 c)) st.F

def St.has (st : St) (t : At) : Bool :=
  fN (st.r t.1) fun a => fN (st.r t.2.1) fun b => fN (st.r t.2.2) fun c =>
  anyL (fun f => bif Nat.beq f.1 a then bif Nat.beq f.2.1 b then Nat.beq f.2.2 c else false else false) st.F

def St.isOld (st : St) (x : Nat) : Bool :=
  fN (st.r x) fun x' =>
  bif anyL (fun o => Nat.beq o x') st.O then true else
    anyL (fun f => bif Nat.beq f.1 x' then true else bif Nat.beq f.2.1 x' then true else Nat.beq f.2.2 x') st.F

/-- the valuation `ν` is described by `st` -/
structure Sem (R : Rel) (n : Nat) (ν : Nat → Nat) (st : St) : Prop where
  s : ∀ p ∈ st.s, ν p.1 = ν p.2
  F : ∀ f ∈ st.F, sat R ν f
  O : ∀ o ∈ st.O, ν o < n

theorem look_sem {ν : Nat → Nat} : ∀ {s : List (Nat × Nat)}, (∀ p ∈ s, ν p.1 = ν p.2) → ∀ x, ν (look s x) = ν x
  | [], _, _ => rfl
  | p :: s, h, x => by
    show ν (bif Nat.beq x p.1 then p.2 else look s x) = ν x
    cases hb : Nat.beq x p.1 with
    | true =>
      have : x = p.1 := Nat.eq_of_beq_eq_true hb
      simp only [Bool.cond_true]; rw [this]; exact (h p (by simp)).symm
    | false => simp only [Bool.cond_false]; exact look_sem (fun q hq => h q (by simp [hq])) x

variable {R : Rel} {n : Nat} {ν : Nat → Nat} {st : St}

theorem Sem.r (h : Sem R n ν st) (x : Nat) : ν (st.r x) = ν x := look_sem h.s x

theorem Sem.beq (h : Sem R n ν st) {x y : Nat} (e : Nat.beq (st.r x) (st.r y) = true) : ν x = ν y := by
  rw [← h.r x, ← h.r y, Nat.eq_of_beq_eq_true e]

theorem Sem.beq1 (h : Sem R n ν st) {x y : Nat} (e : Nat.beq x (st.r y) = true) : ν x = ν y := by
  rw [← h.r y, Nat.eq_of_beq_eq_true e]

theorem rpl_sem {ν : Nat → Nat} {x y : Nat} (e : ν x = ν y) (z : Nat) : ν (rpl x y z) = ν z := by
  unfold rpl
  cases hc : Nat.beq z y with
  | true => simp only [Bool.cond_true]; rw [e, Nat.eq_of_beq_eq_true hc]
  | false => rfl

theorem Sem.merge (h : Sem R n ν st) {x y : Nat} (e : ν x = ν y) : Sem R n ν (st.merge x y) := by
  unfold St.merge
  simp only [fN_eq, mapL_eq]
  have e' : ν (st.r x) = ν (st.r y) := by rw [h.r, h.r, e]
  cases hb : Nat.beq (st.r x) (st.r y) with
  | true => simpa using h
  | false =>
    simp only [Bool.cond_false]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact e'.symm
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact (h.s q hq).trans (rpl_sem e' _).symm
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      have := h.F g hg
      unfold sat at *
      simp only [rpl_sem e']; exact this
    · intro o ho
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ho
      rw [rpl_sem e']; exact h.O g hg

theorem Sem.has (h : Sem R n ν st) {t : At} (e : st.has t = true) : sat R ν t := by
  unfold St.has at e
  simp only [fN_eq, anyL_eq] at e
  obtain ⟨f, hf, he⟩ := List.any_eq_true.1 e
  have hF := h.F f hf
  unfold sat at *
  cases h1 : Nat.beq f.1 (st.r t.1) <;> cases h2 : Nat.beq f.2.1 (st.r t.2.1) <;>
    cases h3 : Nat.beq f.2.2 (st.r t.2.2) <;> simp [h1, h2, h3] at he
  rw [← h.beq1 h1, ← h.beq1 h2, ← h.beq1 h3]; exact hF

theorem Sem.isOld (B : Bdd R n) (h : Sem R n ν st) {x : Nat} (e : st.isOld x = true) : ν x < n := by
  unfold St.isOld at e
  simp only [fN_eq, anyL_eq] at e
  cases hO : st.O.any (fun o => Nat.beq o (st.r x)) with
  | true =>
    obtain ⟨o, ho, he⟩ := List.any_eq_true.1 hO
    rw [← h.beq1 he]; exact h.O o ho
  | false =>
    rw [hO] at e
    obtain ⟨f, hf, he⟩ := List.any_eq_true.1 e
    have hb := B _ _ _ (h.F f hf)
    cases h1 : Nat.beq f.1 (st.r x) with
    | true => rw [← h.beq1 h1]; exact hb.1
    | false =>
      cases h2 : Nat.beq f.2.1 (st.r x) with
      | true => rw [← h.beq1 h2]; exact hb.2.1
      | false => simp [h1, h2] at he; rw [← h.beq1 (Nat.beq_eq ▸ he)]; exact hb.2.2

theorem Sem.bad (B : Bdd R n) (h : Sem R n ν st) (h2 : ν 2 = n) (und : ∀ z, ¬ R (ν 0) (ν 1) z) :
    st.bad = false := by
  cases hb : st.bad with
  | false => rfl
  | true =>
    exfalso
    unfold St.bad at hb
    simp only [fN_eq, anyL_eq] at hb
    cases hO : st.O.any (fun o => Nat.beq o (st.r 2)) with
    | true =>
      obtain ⟨o, ho, he⟩ := List.any_eq_true.1 hO
      have := h.O o ho; have := h.beq1 he; omega
    | false =>
      rw [hO] at hb
      obtain ⟨f, hf, he⟩ := List.any_eq_true.1 hb
      have hf' := h.F f hf
      have hb' := B _ _ _ hf'
      cases h3 : Nat.beq f.1 (st.r 2) with
      | true => have := h.beq1 h3; omega
      | false =>
        cases h4 : Nat.beq f.2.1 (st.r 2) with
        | true => have := h.beq1 h4; omega
        | false =>
          cases h5 : Nat.beq f.2.2 (st.r 2) with
          | true => have := h.beq1 h5; omega
          | false =>
            cases h6 : Nat.beq f.1 (st.r 0) <;> cases h7 : Nat.beq f.2.1 (st.r 1) <;>
              simp [h3, h4, h5, h6, h7] at he
            unfold sat at hf'
            rw [h.beq1 h6, h.beq1 h7] at hf'
            exact und _ hf'

/-! ### Chase steps -/

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, k + 1 => nth l k

def mapAt (f : Nat → Nat) (t : At) : At := (f t.1, f t.2.1, f t.2.2)

def getCl : List Cl → Nat → Cl
  | [], _ => ⟨[], true, (0, 0, 0)⟩
  | c :: _, 0 => c
  | _ :: l, k + 1 => getCl l k

def step (I : List Cl) (st : St) (q : Nat × List Nat) : Option St :=
  let c := getCl I q.1
  let f := nth q.2
  bif allL (fun t => st.has (mapAt f t)) c.body && allL (fun v => st.isOld (f v)) c.hv then
    some (bif c.eq then st.merge (f c.hd.1) (f c.hd.2.1) else ⟨st.s, (st.r (f c.hd.1), st.r (f c.hd.2.1), st.r (f c.hd.2.2)) :: st.F, st.O⟩)
  else none

def steps (I : List Cl) : St → List (Nat × List Nat) → Option St
  | st, [] => some st
  | st, q :: qs => match step I st q with
    | none => none
    | some st' => fSt st' fun st' => steps I st' qs

theorem getCl_holds {I : List Cl} (hI : ∀ c ∈ I, c.holds R n) : ∀ k, (getCl I k).holds R n := by
  induction I with
  | nil => intro k f _ _; simp [getCl, Cl.concl]
  | cons c I ih =>
    intro k
    cases k with
    | zero => exact hI c (by simp)
    | succ k => exact ih (fun d hd => hI d (by simp [hd])) k

theorem step_sound {I : List Cl} (B : Bdd R n) (hI : ∀ c ∈ I, c.holds R n) (h : Sem R n ν st) {q st'}
    (e : step I st q = some st') : Sem R n ν st' := by
  unfold step at e
  revert e
  generalize hc : getCl I q.1 = c
  have hh : c.holds R n := hc ▸ getCl_holds hI q.1
  simp only [allL_eq]
  cases hb : (c.body.all (fun t => st.has (mapAt (nth q.2) t)) && c.hv.all (fun v => st.isOld (nth q.2 v))) with
  | false => intro e; simp at e
  | true =>
    intro e
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    have hcl := hh (fun v => ν (nth q.2 v)) (fun v hv => h.isOld B (hb.2 v hv)) (fun t ht => h.has (hb.1 t ht))
    simp only [Bool.cond_true, Option.some.injEq] at e
    subst e
    unfold Cl.concl at hcl
    cases hq : c.eq with
    | true => simp only [hq, ite_true] at hcl; simp only [Bool.cond_true]; exact h.merge hcl
    | false =>
      simp only [hq] at hcl; simp only [Bool.cond_false]
      refine ⟨h.s, ?_, h.O⟩
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · unfold sat at *; simp only [h.r]; exact hcl
      · exact h.F f hf

theorem steps_sound {I : List Cl} (B : Bdd R n) (hI : ∀ c ∈ I, c.holds R n) : ∀ {qs st st'}, Sem R n ν st →
    steps I st qs = some st' → Sem R n ν st'
  | [], st, st', h, e => by simp [steps] at e; exact e ▸ h
  | q :: qs, st, st', h, e => by
    unfold steps at e
    cases hs : step I st q with
    | none => simp [hs] at e
    | some s1 => simp only [hs, fSt_eq] at e; exact steps_sound B hI (step_sound B hI h hs) e

/-! ### The extension by one product -/

/-- `e` puts the triple `(x,y,z)` into the extension -/
def En.ok (R : Rel) (n a b : Nat) (e : En) (x y z : Nat) : Prop :=
  ∃ g : Nat → Nat, g 0 = a ∧ g 1 = b ∧ g 2 = n ∧ (e.dg = true → a = b) ∧ (∀ t ∈ e.cfg, sat R g t) ∧
    (∀ v ∈ [e.hd.1, e.hd.2.1, e.hd.2.2], v ≠ 2 → g v < n) ∧ x = g e.hd.1 ∧ y = g e.hd.2.1 ∧ z = g e.hd.2.2

def Plus (R : Rel) (n a b : Nat) (N : List En) : Rel :=
  fun x y z => R x y z ∨ ∃ e ∈ N, e.ok R n a b x y z

/-- node of variable `v` of the entry used for the `i`-th body atom -/
def nd (i v : Nat) : Nat := bif Nat.blt v 3 then v else 64 * (i + 1) + v

def optO (v h : Nat) (O : List Nat) : List Nat := bif Nat.beq v 2 then O else h :: O

/-- node standing for entry variable `v`: `a`,`b`,`c` themselves, a node already bound by the head, or a new node -/
def ge (i : Nat) : List (Nat × Nat) → Nat → Nat
  | [], v => nd i v
  | p :: env, v => bif Nat.beq v p.1 then p.2 else ge i env v

def isB : List (Nat × Nat) → Nat → Bool
  | [], v => Nat.blt v 3
  | p :: env, v => bif Nat.beq v p.1 then true else isB env v

/-- match one head position of an entry with a node: either bind the variable or merge -/
def bind1 {β : Type} (i : Nat) (st : St) (env : List (Nat × Nat)) (v x : Nat) (k : St → List (Nat × Nat) → β) : β :=
  bif isB env v then fSt (st.merge x (ge i env v)) fun st => k st env else k st ((v, x) :: env)

def optE (st : St) (t : At) (i : Nat) (e : En) : St :=
  bind1 i st [] e.hd.1 t.1 fun st env => bind1 i st env e.hd.2.1 t.2.1 fun st env =>
  bind1 i st env e.hd.2.2 t.2.2 fun st env =>
  fSt (bif e.dg then st.merge 0 1 else st) fun s2 =>
    ⟨s2.s, mapL (fun u => mapAt (fun v => s2.r (ge i env v)) u) e.cfg ++ s2.F,
      optO e.hd.1 (s2.r (ge i env e.hd.1)) (optO e.hd.2.1 (s2.r (ge i env e.hd.2.1))
        (optO e.hd.2.2 (s2.r (ge i env e.hd.2.2)) s2.O))⟩

def old1 (t : At) (st : St) : St := ⟨st.s, mapAt st.r t :: st.F, st.O⟩

/-- 1: known old, 2: is `c`, 0: undetermined -/
def tag (st : St) (x : Nat) : Nat := bif Nat.beq (st.r x) (st.r 2) then 2 else bif st.isOld x then 1 else 0

/-- can entry variable `v` stand for a node with this tag? -/
def cmp (g v : Nat) : Bool := bif Nat.beq v 2 then (bif Nat.beq g 1 then false else true) else (bif Nat.beq g 2 then false else true)

def filterMapL {α β : Type} (p : α → Bool) (f : α → β) (l : List α) : List β :=
  List.rec [] (fun x _ ih => bif p x then f x :: ih else ih) l

theorem mem_filterMapL {α β : Type} {p : α → Bool} {f : α → β} : ∀ {l : List α} {x : α}, x ∈ l → p x = true →
    f x ∈ filterMapL p f l
  | y :: l, x, h, hp => by
    show f x ∈ (bif p y then f y :: filterMapL p f l else filterMapL p f l)
    rcases List.mem_cons.1 h with rfl | h
    · simp [hp]
    · have := mem_filterMapL (f := f) h hp
      cases p y <;> simp [this]

def opts (N : List En) (i : Nat) (t : At) (st : St) : List St :=
  fN (tag st t.1) fun g1 => fN (tag st t.2.1) fun g2 => fN (tag st t.2.2) fun g3 =>
  old1 t st :: filterMapL (fun e => bif cmp g1 e.hd.1 then bif cmp g2 e.hd.2.1 then cmp g3 e.hd.2.2 else false else false)
    (optE st t i) N

/-- atom `t` (in nodes) holds in the extension, the entry instance being read off `ν` at block `i` -/
def AtOk (R : Rel) (n : Nat) (ν : Nat → Nat) (N : List En) (i : Nat) (t : At) : Prop :=
  sat R ν t ∨ ∃ e ∈ N, (e.dg = true → ν 0 = ν 1) ∧ (∀ u ∈ e.cfg, sat R (fun v => ν (nd i v)) u) ∧
    (∀ v ∈ [e.hd.1, e.hd.2.1, e.hd.2.2], v ≠ 2 → ν (nd i v) < n) ∧
    ν t.1 = ν (nd i e.hd.1) ∧ ν t.2.1 = ν (nd i e.hd.2.1) ∧ ν t.2.2 = ν (nd i e.hd.2.2)

theorem optO_sem {v h : Nat} {O : List Nat} (hO : ∀ o ∈ O, ν o < n) (hh : v ≠ 2 → ν h < n) :
    ∀ o ∈ optO v h O, ν o < n := by
  unfold optO
  cases hv : Nat.beq v 2 with
  | true => simpa using hO
  | false =>
    have : v ≠ 2 := fun e => by subst e; simp at hv
    intro o ho
    simp only [Bool.cond_false, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact hh this
    · exact hO o ho

theorem old1_sem (h : Sem R n ν st) {t : At} (ok : sat R ν t) : Sem R n ν (old1 t st) :=
  ⟨h.s, by
    intro f hf; rcases List.mem_cons.1 hf with rfl | hf
    · unfold sat mapAt at *; simp only [h.r]; exact ok
    · exact h.F f hf, h.O⟩

/-- the bindings agree with the instance recorded at block `i` -/
def EnvOk (ν : Nat → Nat) (i : Nat) (env : List (Nat × Nat)) : Prop := ∀ p ∈ env, ν (nd i p.1) = ν p.2

theorem ge_sem {i : Nat} : ∀ {env : List (Nat × Nat)}, EnvOk ν i env → ∀ v, ν (ge i env v) = ν (nd i v)
  | [], _, _ => rfl
  | p :: env, h, v => by
    unfold ge
    cases hb : Nat.beq v p.1 with
    | true => simp only [Bool.cond_true]; rw [Nat.eq_of_beq_eq_true hb]; exact (h p (by simp)).symm
    | false => simp only [Bool.cond_false]; exact ge_sem (fun q hq => h q (by simp [hq])) v

theorem bind1_sound {β : Type} {i : Nat} {env : List (Nat × Nat)} {v x : Nat} {k : St → List (Nat × Nat) → β}
    {Q : β → Prop} (h : Sem R n ν st) (he : EnvOk ν i env) (hx : ν x = ν (nd i v))
    (H : ∀ st' env', Sem R n ν st' → EnvOk ν i env' → Q (k st' env')) : Q (bind1 i st env v x k) := by
  unfold bind1
  cases isB env v with
  | true => simp only [Bool.cond_true, fSt_eq]; exact H _ _ (h.merge (by rw [ge_sem he, hx])) he
  | false =>
    simp only [Bool.cond_false]
    refine H _ _ h fun p hp => ?_
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hx.symm
    · exact he p hp

theorem tag_cmp (B : Bdd R n) (h2 : ν 2 = n) (h : Sem R n ν st) {i v x : Nat} (hx : ν x = ν (nd i v))
    (hv : v ≠ 2 → ν (nd i v) < n) : cmp (tag st x) v = true := by
  unfold cmp
  cases hb : Nat.beq v 2 with
  | true =>
    have : v = 2 := Nat.eq_of_beq_eq_true hb
    subst this
    have hx : ν x = n := by rw [hx]; exact h2
    unfold tag
    cases Nat.beq (st.r x) (st.r 2) with
    | true => rfl
    | false =>
      cases ho : st.isOld x with
      | true => have := h.isOld B ho; omega
      | false => rfl
  | false =>
    have hv' : v ≠ 2 := fun e => by subst e; simp at hb
    have := hv hv'
    unfold tag
    cases hc : Nat.beq (st.r x) (st.r 2) with
    | true => have := h.beq hc; omega
    | false => cases st.isOld x <;> rfl

theorem opts_sound (B : Bdd R n) (h2 : ν 2 = n) {N : List En} {i : Nat} {t : At}
    (h : Sem R n ν st) (ok : AtOk R n ν N i t) : ∃ st' ∈ opts N i t st, Sem R n ν st' := by
  unfold opts
  simp only [fN_eq]
  rcases ok with ok | ⟨e, he, hd, hc, ho, h1, h2', h3⟩
  · exact ⟨_, by simp, old1_sem h ok⟩
  · have c1 := tag_cmp B h2 h h1 (fun hv => ho _ (by simp) hv)
    have c2 := tag_cmp B h2 h h2' (fun hv => ho _ (by simp) hv)
    have c3 := tag_cmp B h2 h h3 (fun hv => ho _ (by simp) hv)
    refine ⟨_, List.mem_cons_of_mem _ (mem_filterMapL he (by simp only [c1, c2, c3, Bool.cond_true])), ?_⟩
    unfold optE
    refine bind1_sound h (by intro p hp; simp at hp) h1 fun s1 e1 a1 b1 => ?_
    refine bind1_sound a1 b1 h2' fun s1 e1 a1 b1 => ?_
    refine bind1_sound a1 b1 h3 fun s1 env a1 b1 => ?_
    simp only [fSt_eq, mapL_eq]
    have s2 : Sem R n ν (bif e.dg then s1.merge 0 1 else s1) := by
      cases hdg : e.dg with
      | true => exact a1.merge (hd hdg)
      | false => exact a1
    have g := ge_sem b1
    refine ⟨s2.s, ?_, ?_⟩
    · intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hf
        have := hc u hu
        unfold sat mapAt at *
        simp only [s2.r, g]; exact this
      · exact s2.F f hf
    · have key : ∀ v ∈ [e.hd.1, e.hd.2.1, e.hd.2.2], v ≠ 2 →
          ν ((bif e.dg then s1.merge 0 1 else s1).r (ge i env v)) < n := by
        intro v hv hv2; rw [s2.r, g]; exact ho v hv hv2
      exact optO_sem (optO_sem (optO_sem s2.O (key _ (by simp))) (key _ (by simp))) (key _ (by simp))

/-! ### Closing a case -/

/-- hint for one case: chase steps, then (for atom heads) an entry index `e-1` with its variables -/
structure Hint where
  q : List (Nat × List Nat)
  e : Nat
  g : List Nat

def getEn : List En → Nat → Option En
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: l, k + 1 => getEn l k

def eg (g : List Nat) (v : Nat) : Nat := bif Nat.blt v 3 then v else nth g (v - 3)

def oldOr (st : St) (v x : Nat) : Bool := Nat.beq v 2 || st.isOld x

def viaEn (N : List En) (st : St) (t : At) (h : Hint) : Bool :=
  match h.e with
  | 0 => false
  | k + 1 => match getEn N k with
    | none => false
    | some e =>
      let u := mapAt (eg h.g) e.hd
      (!e.dg || Nat.beq (st.r 0) (st.r 1)) && (allL (fun w => st.has (mapAt (eg h.g) w)) e.cfg &&
        ((oldOr st e.hd.1 u.1 && (oldOr st e.hd.2.1 u.2.1 && oldOr st e.hd.2.2 u.2.2)) &&
        (Nat.beq (st.r t.1) (st.r u.1) && (Nat.beq (st.r t.2.1) (st.r u.2.1) && Nat.beq (st.r t.2.2) (st.r u.2.2)))))

def leaf (I : List Cl) (N : List En) (eq : Bool) (t : At) (st : St) (h : Hint) : Bool :=
  match steps I st h.q with
  | none => false
  | some s => bif eq then Nat.beq (s.r t.1) (s.r t.2.1) || s.bad else s.has t || (viaEn N s t h || s.bad)

def Goal (R : Rel) (n : Nat) (ν : Nat → Nat) (N : List En) (eq : Bool) (t : At) : Prop :=
  if eq = true then ν t.1 = ν t.2.1 else sat (Plus R n (ν 0) (ν 1) N) ν t

theorem getEn_mem {N : List En} : ∀ {k e}, getEn N k = some e → e ∈ N := by
  induction N with
  | nil => intro k e h; simp [getEn] at h
  | cons c N ih =>
    intro k e h
    cases k with
    | zero => simp [getEn] at h; simp [h]
    | succ k => exact List.mem_cons_of_mem _ (ih h)

theorem oldOr_sem (B : Bdd R n) (h : Sem R n ν st) {v x : Nat} (e : oldOr st v x = true) (hv : v ≠ 2) : ν x < n := by
  unfold oldOr at e
  rcases (Bool.or_eq_true _ _).mp e with e | e
  · exact absurd (Nat.eq_of_beq_eq_true e) hv
  · exact h.isOld B e

theorem leaf_sound {I : List Cl} (B : Bdd R n) (hI : ∀ c ∈ I, c.holds R n) (h2 : ν 2 = n)
    (und : ∀ z, ¬ R (ν 0) (ν 1) z) {N : List En} {eq : Bool} {t : At} (h : Sem R n ν st) {hh : Hint}
    (e : leaf I N eq t st hh = true) : Goal R n ν N eq t := by
  unfold leaf at e
  cases hs : steps I st hh.q with
  | none => simp [hs] at e
  | some s =>
    have hS := steps_sound B hI h hs
    simp only [hs, hS.bad B h2 und, Bool.or_false] at e
    unfold Goal
    cases eq with
    | true => simp only [Bool.cond_true] at e; simp only [ite_true]; exact hS.beq e
    | false =>
      simp only [Bool.cond_false] at e
      simp only [Bool.false_eq_true, ite_false]
      rcases (Bool.or_eq_true _ _).mp e with e | e
      · exact Or.inl (hS.has e)
      · unfold viaEn at e
        cases hk : hh.e with
        | zero => simp [hk] at e
        | succ k =>
          simp only [hk] at e
          cases hg : getEn N k with
          | none => simp [hg] at e
          | some en =>
            simp only [hg, allL_eq, Bool.and_eq_true, List.all_eq_true] at e
            obtain ⟨e1, e2, ⟨e3, e4, e5⟩, e6, e7, e8⟩ := e
            refine Or.inr ⟨en, getEn_mem hg, fun v => ν (eg hh.g v), rfl, rfl, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro hd
              simp only [hd, Bool.not_true, Bool.false_or] at e1
              exact hS.beq e1
            · intro w hw; exact hS.has (e2 w hw)
            · intro v hv hv2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact oldOr_sem B hS e3 hv2
              · exact oldOr_sem B hS e4 hv2
              · exact oldOr_sem B hS e5 hv2
            · exact hS.beq e6
            · exact hS.beq e7
            · exact hS.beq e8

/-! ### Running through all cases -/

/-- run `k` on every state that is not contradictory, threading the hints -/
def foldO (k : St → List Hint → Option (List Hint)) : List St → List Hint → Option (List Hint)
  | [], hs => some hs
  | s :: l, hs => fSt s fun s => bif s.bad then foldO k l hs else
    match k s hs with
    | none => none
    | some hs' => foldO k l hs'

theorem foldO_sound {k : St → List Hint → Option (List Hint)} : ∀ {l hs hs'}, foldO k l hs = some hs' →
    ∀ s ∈ l, s.bad = false → ∃ h1 h2, k s h1 = some h2
  | [], _, _, _, s, hs, _ => by simp at hs
  | s :: l, hs, hs', e, s', hm, hb => by
    unfold foldO at e
    simp only [fSt_eq] at e
    cases hc : s.bad with
    | true =>
      simp only [hc, Bool.cond_true] at e
      rcases List.mem_cons.1 hm with rfl | hm
      · rw [hc] at hb; cases hb
      · exact foldO_sound e s' hm hb
    | false =>
      simp only [hc, Bool.cond_false] at e
      cases hk : k s hs with
      | none => simp [hk] at e
      | some h1 =>
        simp only [hk] at e
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨_, _, hk⟩
        · exact foldO_sound e s' hm hb

def go (I : List Cl) (N : List En) (eq : Bool) (t : At) : List At → Nat → St → List Hint → Option (List Hint)
  | [], _, st, hs => match hs with
    | [] => none
    | h :: hs => bif leaf I N eq t st h then some hs else none
  | u :: us, i, st, hs => foldO (go I N eq t us (i + 1)) (opts N i u st) hs

def AllOk (R : Rel) (n : Nat) (ν : Nat → Nat) (N : List En) : Nat → List At → Prop
  | _, [] => True
  | i, t :: ts => AtOk R n ν N i t ∧ AllOk R n ν N (i + 1) ts

theorem go_sound {I : List Cl} (B : Bdd R n) (hI : ∀ c ∈ I, c.holds R n) (h2 : ν 2 = n)
    (und : ∀ z, ¬ R (ν 0) (ν 1) z) {N : List En} {eq : Bool} {t : At} : ∀ {us i st hs hs'}, Sem R n ν st →
    AllOk R n ν N i us → go I N eq t us i st hs = some hs' → Goal R n ν N eq t
  | [], i, st, [], hs', h, _, e => by simp [go] at e
  | [], i, st, h1 :: hs, hs', h, _, e => by
    unfold go at e
    cases hl : leaf I N eq t st h1 with
    | false => simp [hl] at e
    | true => exact leaf_sound B hI h2 und h hl
  | u :: us, i, st, hs, hs', h, ok, e => by
    unfold go at e
    obtain ⟨st', hm, h'⟩ := opts_sound B h2 h ok.1
    obtain ⟨a, b, hk⟩ := foldO_sound e st' hm (h'.bad B h2 und)
    exact go_sound B hI h2 und h' ok.2 hk

end
end Check
