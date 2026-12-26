/-
Greedy construction of magmas on ℕ from partial operations (no Mathlib).
A partial operation is a relation `R x y z`, read `x ◇ y = z`.
-/
namespace Greedy

abbrev Rel := Nat → Nat → Nat → Prop

/-- `R` is functional. -/
def Fun (R : Rel) : Prop := ∀ x y z w, R x y z → R x y w → z = w

/-- `R` only touches elements below `n`. -/
def Supp (R : Rel) (n : Nat) : Prop := ∀ x y z, R x y z → x < n ∧ y < n ∧ z < n

/-- `R` only touches elements below `n`, except for diagonal triples `(x,x,x)` (used when all elements are
idempotent from the start). -/
def SuppD (R : Rel) (n : Nat) : Prop :=
  ∀ x y z, R x y z → (x = y ∧ y = z) ∨ (x < n ∧ y < n ∧ z < n)

/-- Any `R` with the invariant `P` (which may mention a bound `n`) can be extended, keeping `P`, so that a given
undefined product `a ◇ b` becomes defined. -/
def Ext (P : Rel → Nat → Prop) : Prop :=
  ∀ R n a b, P R n → (∀ z, ¬ R a b z) →
    ∃ R' n', P R' n' ∧ (∀ x y z, R x y z → R' x y z) ∧ ∃ z, R' a b z

/-- An enumeration of pairs. -/
def pairAt : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => match pairAt k with
    | (0, b) => (b + 1, 0)
    | (a + 1, b) => (a, b + 1)

theorem pairAt_surj_aux : ∀ s b, b ≤ s → ∃ k, pairAt k = (s - b, b) := by
  intro s
  induction s with
  | zero => intro b hb; exact ⟨0, by have : b = 0 := by omega
                                     subst this; rfl⟩
  | succ s ihs =>
    intro b
    induction b with
    | zero =>
      intro _
      obtain ⟨k, hk⟩ := ihs s (Nat.le_refl s)
      refine ⟨k + 1, ?_⟩
      have h0 : s - s = 0 := Nat.sub_self s
      simp [pairAt, hk, h0]
    | succ b ihb =>
      intro hb
      obtain ⟨k, hk⟩ := ihb (by omega)
      refine ⟨k + 1, ?_⟩
      have h1 : s + 1 - b = (s - b) + 1 := by omega
      rw [h1] at hk
      have h2 : s + 1 - (b + 1) = s - b := by omega
      simp [pairAt, hk]

theorem pairAt_surj (a b : Nat) : ∃ k, pairAt k = (a, b) := by
  obtain ⟨k, hk⟩ := pairAt_surj_aux (a + b) b (by omega)
  exact ⟨k, by rw [hk]; simp⟩

/-- A state: a relation with its invariant. -/
structure State (P : Rel → Nat → Prop) where
  R : Rel
  n : Nat
  inv : P R n

theorem step {P : Rel → Nat → Prop} (ext : Ext P) (s : State P) (a b : Nat) :
    ∃ t : State P, (∀ x y z, s.R x y z → t.R x y z) ∧ ∃ z, t.R a b z := by
  by_cases h : ∃ z, s.R a b z
  · exact ⟨s, fun _ _ _ h => h, h⟩
  · obtain ⟨R', n', h1, h3, h4⟩ := ext s.R s.n a b s.inv (fun z hz => h ⟨z, hz⟩)
    exact ⟨⟨R', n', h1⟩, h3, h4⟩

noncomputable def chain {P : Rel → Nat → Prop} (ext : Ext P) (s0 : State P) : Nat → State P
  | 0 => s0
  | k + 1 => Classical.choose (step ext (chain ext s0 k) (pairAt k).1 (pairAt k).2)

theorem chain_succ {P : Rel → Nat → Prop} (ext : Ext P) (s0 : State P) (k : Nat) :
    (∀ x y z, (chain ext s0 k).R x y z → (chain ext s0 (k + 1)).R x y z) ∧
      ∃ z, (chain ext s0 (k + 1)).R (pairAt k).1 (pairAt k).2 z :=
  Classical.choose_spec (step ext (chain ext s0 k) (pairAt k).1 (pairAt k).2)

theorem chain_mono {P : Rel → Nat → Prop} (ext : Ext P) (s0 : State P) {i j : Nat} (h : i ≤ j) :
    ∀ x y z, (chain ext s0 i).R x y z → (chain ext s0 j).R x y z := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | step _ ih => exact fun x y z h => (chain_succ ext s0 _).1 x y z (ih x y z h)

/-- **Limit theorem.** If `P` implies functionality, holds of `R0`, and is preserved by some extension defining any
given undefined product, there are a total operation on `ℕ` and an increasing chain of relations satisfying `P` whose
union is its graph. -/
theorem limit {P : Rel → Nat → Prop} (fn : ∀ R n, P R n → Fun R) (ext : Ext P) (R0 : Rel) (n0 : Nat)
    (h0 : P R0 n0) :
    ∃ (op : Nat → Nat → Nat) (Rs : Nat → Rel),
      (∀ k, ∃ n, P (Rs k) n) ∧ (∀ i j, i ≤ j → ∀ x y z, Rs i x y z → Rs j x y z) ∧
      (∀ x y z, R0 x y z → Rs 0 x y z) ∧
      (∀ k x y z, Rs k x y z → op x y = z) ∧ (∀ x y, ∃ k, Rs k x y (op x y)) := by
  let st : State P := ⟨R0, n0, h0⟩
  have tot : ∀ x y, ∃ z, ∃ k, (chain ext st k).R x y z := by
    intro x y
    obtain ⟨k, hk⟩ := pairAt_surj x y
    obtain ⟨z, hz⟩ := (chain_succ ext st k).2
    rw [hk] at hz
    exact ⟨z, k + 1, hz⟩
  refine ⟨fun x y => Classical.choose (tot x y), fun k => (chain ext st k).R,
    fun k => ⟨_, (chain ext st k).inv⟩, fun i j h => chain_mono ext st h, fun _ _ _ h => h, ?_, ?_⟩
  · intro k x y z h
    obtain ⟨k', h'⟩ := Classical.choose_spec (tot x y)
    exact fn _ _ (chain ext st (max k k')).inv x y _ _
      (chain_mono ext st (Nat.le_max_right k k') _ _ _ h')
      (chain_mono ext st (Nat.le_max_left k k') _ _ _ h)
  · intro x y
    exact Classical.choose_spec (tot x y)

/-- Reading a rule with two premises off the limit. -/
theorem two {Rs : Nat → Rel} (mono : ∀ i j, i ≤ j → ∀ x y z, Rs i x y z → Rs j x y z)
    {x y z x' y' z' : Nat} (h : ∃ k, Rs k x y z) (h' : ∃ k, Rs k x' y' z') :
    ∃ k, Rs k x y z ∧ Rs k x' y' z' := by
  obtain ⟨i, hi⟩ := h; obtain ⟨j, hj⟩ := h'
  exact ⟨max i j, mono _ _ (Nat.le_max_left i j) _ _ _ hi, mono _ _ (Nat.le_max_right i j) _ _ _ hj⟩

end Greedy
