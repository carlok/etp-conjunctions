import Greedy
/-!
Laws E1519 `x = (y ◇ y) ◇ (x ◇ (y ◇ y))` and E3918 `x ◇ y = (x ◇ (x ◇ y)) ◇ y`:
together they have a nontrivial (infinite) model. The entries forced by a new product form an infinite but
regular family, described by the inductive predicate `Q`.
-/
open Greedy
namespace E1519_E3918

structure Inv (R : Rel) : Prop where
  fn : ∀ x y z w, R x y z → R x y w → z = w
  l1519 : ∀ x y s u, R y y s → R x s u → R s u x
  l3918 : ∀ x y z w, R x y z → R x z w → R w y z
  sq : ∀ y s x u, R y y s → R x s u → R x u x
  sqi : ∀ y s, R y y s → R s s s

/-- Elements `e` forced to satisfy `e ◇ c = a` once `a ◇ b = c` and `b` is a square. -/
inductive Q (R : Rel) (a b : Nat) : Nat → Prop
  | a : Q R a b a
  | b : Q R a b b
  | step {e f : Nat} : Q R a b e → R e a f → Q R a b f

theorem ext : Ext (fun R n => Inv R ∧ Supp R n) := by
  intro R n a b ⟨I, S⟩ und
  let c := n + a + b + 1
  have ca : c ≠ a := by omega
  have cb : c ≠ b := by omega
  have cl : ∀ y z, ¬ R c y z := by intro y z h; have := S _ _ _ h; omega
  have cm : ∀ x z, ¬ R x c z := by intro x z h; have := S _ _ _ h; omega
  have cr : ∀ x y, ¬ R x y c := by intro x y h; have := S _ _ _ h; omega
  have hc : c = n + a + b + 1 := rfl
  clear_value c
  obtain ⟨fn, l1, l2, sq, sqi⟩ := I
  have Qlt : ∀ e, Q R a b e → e < c := by
    intro e h; cases h with
    | a => omega
    | b => omega
    | step _ h => have := S _ _ _ h; omega
  have Qc : ∀ e, Q R a b e → e ≠ c := fun e h => Nat.ne_of_lt (Qlt e h)
  have qa : Q R a b a := .a
  have qb : Q R a b b := .b
  have qs : ∀ e f, Q R a b e → R e a f → Q R a b f := fun _ _ h h' => .step h h'
  let R' : Rel := fun x y z => R x y z ∨ (x = a ∧ y = b ∧ z = c) ∨ (x = c ∧ z = b ∧ R a y b) ∨
    (y = c ∧ z = a ∧ Q R a b x ∧ ∃ t, R t t b) ∨ (a = b ∧ x = c ∧ y = c ∧ z = c)
  refine ⟨R', c + 1, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, fun _ _ _ h => Or.inl h, c, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · rintro x y z w (h1 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, t, ht⟩ | ⟨e, rfl, rfl, rfl⟩)
      (h2 | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, t', ht'⟩ | ⟨g1, g2, g3, g4⟩) <;> grind
  · rintro x y s u (h1 | ⟨rfl, h1', rfl⟩ | ⟨rfl, h1', h1⟩ | ⟨rfl, h1', h1, t, ht⟩ | ⟨e, rfl, h1', rfl⟩)
      (h2 | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, t', ht'⟩ | ⟨g1, g2, g3, g4⟩) <;> simp only [R'] <;> grind
  · rintro x y z w (h1 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, t, ht⟩ | ⟨e, rfl, rfl, rfl⟩)
      (h2 | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, t', ht'⟩ | ⟨g1, g2, g3, g4⟩) <;> simp only [R'] <;> grind
  · rintro y s x u (h1 | ⟨rfl, h1', rfl⟩ | ⟨rfl, h1', h1⟩ | ⟨rfl, h1', h1, t, ht⟩ | ⟨e, rfl, h1', rfl⟩)
      (h2 | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3, t', ht'⟩ | ⟨g1, g2, g3, g4⟩) <;> simp only [R'] <;> grind
  · rintro y s (h1 | ⟨rfl, h1', rfl⟩ | ⟨rfl, h1', h1⟩ | ⟨rfl, h1', h1, t, ht⟩ | ⟨e, rfl, h1', rfl⟩) <;>
      simp only [R'] <;> grind
  · rintro x y z (h | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, _⟩ | ⟨_, rfl, rfl, rfl⟩)
    · have := S _ _ _ h; omega
    · omega
    · have := S _ _ _ h; omega
    · have := Qlt _ h; omega
    · omega

/-- E1519 and E3918 hold together in a magma structure on ℕ. -/
theorem infinite_model : ∃ op : Nat → Nat → Nat,
    (∀ x y, x = op (op y y) (op x (op y y))) ∧ (∀ x y, op x y = op (op x (op x y)) y) := by
  have h0 : Inv (fun _ _ _ => False) := ⟨by grind, by grind, by grind, by grind, by grind⟩
  obtain ⟨op, Rs, inv, mono, -, val, tot⟩ :=
    limit (fun R n h => h.1.fn) ext _ 0 ⟨h0, fun x y z h => h.elim⟩
  refine ⟨op, fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨k, h1, h2⟩ := two mono (tot y y) (tot x (op y y))
    obtain ⟨n, I, _⟩ := inv k
    exact (val _ _ _ _ (I.l1519 x y _ _ h1 h2)).symm
  · obtain ⟨k, h1, h2⟩ := two mono (tot x y) (tot x (op x y))
    obtain ⟨n, I, _⟩ := inv k
    exact (val _ _ _ _ (I.l3918 x y _ _ h1 h2)).symm

end E1519_E3918
