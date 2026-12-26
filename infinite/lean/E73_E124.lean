import Greedy
/-!
Laws E73 `x = y ◇ (y ◇ (x ◇ y))` and E124 `x = y ◇ ((y ◇ x) ◇ x)` of the Equational Theories Project:
together they have a nontrivial (infinite) model.
-/
open Greedy
namespace E73_E124

structure Inv (R : Rel) : Prop where
  fn : ∀ x y z w, R x y z → R x y w → z = w
  inj : ∀ x x' y z, R x y z → R x' y z → x = x'
  idem : ∀ x, R x x x
  l73 : ∀ x y z w, R x y z → R y z w → R y w x
  l124 : ∀ x y z w, R y x z → R z x w → R y w x

theorem ext : Ext (fun R n => Inv R ∧ SuppD R n) := by
  intro R n a b ⟨I, S⟩ und
  have hab : a ≠ b := fun h => und a (h ▸ I.idem a)
  let c := n + a + b + 1
  have ca : c ≠ a := by omega
  have cb : c ≠ b := by omega
  have cl : ∀ y z, R c y z → y = c ∧ z = c := by intro y z h; have := S _ _ _ h; omega
  have cm : ∀ x z, R x c z → x = c ∧ z = c := by intro x z h; have := S _ _ _ h; omega
  have cr : ∀ x y, R x y c → x = c ∧ y = c := by intro x y h; have := S _ _ _ h; omega
  have hc : c = n + a + b + 1 := rfl
  clear_value c
  obtain ⟨fn, inj, idem, l73, l124⟩ := I
  have noL : ∀ x y, R x y x → x = y := fun x y h =>
    (fn _ _ _ _ (l124 y x x x h h) (idem x)).symm
  let R' : Rel := fun x y z => R x y z ∨ (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ R z a b) ∨ (y = c ∧ z = b ∧ R x b a)
  refine ⟨R', c + 1, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, fun _ _ _ h => Or.inl h, c, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · rintro x y z w (h1 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩)
      (h2 | ⟨h2, h2', rfl⟩ | ⟨h2, h2', h2''⟩ | ⟨h2, rfl, h2''⟩) <;> grind
  · rintro x x' y z (h1 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩)
      (h2 | ⟨h2, h2', h2''⟩ | ⟨rfl, h2', h2''⟩ | ⟨h2', h2, h2''⟩) <;> grind
  · intro x; exact Or.inl (idem x)
  · rintro x y z w (h1 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩)
      (h2 | ⟨h2, h2', h2''⟩ | ⟨h2, h2', h2''⟩ | ⟨h2', h2, h2''⟩) <;> simp only [R'] <;> grind
  · rintro x y z w (h1 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩)
      (h2 | ⟨h2, h2', h2''⟩ | ⟨h2, h2', h2''⟩ | ⟨h2', h2, h2''⟩) <;> simp only [R'] <;> grind
  · rintro x y z (h | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · have := S _ _ _ h; omega
    · omega
    · have := S _ _ _ h; omega
    · have := S _ _ _ h; omega

/-- E73 and E124 hold together in a magma structure on ℕ. -/
theorem infinite_model : ∃ op : Nat → Nat → Nat,
    (∀ x y, x = op y (op y (op x y))) ∧ (∀ x y, x = op y (op (op y x) x)) := by
  have h0 : Inv (fun x y z => x = y ∧ y = z) :=
    ⟨by grind, by grind, by grind, by grind, by grind⟩
  obtain ⟨op, Rs, inv, mono, -, val, tot⟩ :=
    limit (fun R n h => h.1.fn) ext _ 0 ⟨h0, fun x y z h => Or.inl h⟩
  refine ⟨op, fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨k, h1, h2⟩ := two mono (tot x y) (tot y (op x y))
    obtain ⟨n, I, _⟩ := inv k
    exact (val _ _ _ _ (I.l73 x y _ _ h1 h2)).symm
  · obtain ⟨k, h1, h2⟩ := two mono (tot y x) (tot (op y x) x)
    obtain ⟨n, I, _⟩ := inv k
    exact (val _ _ _ _ (I.l124 x y _ _ h1 h2)).symm

end E73_E124
