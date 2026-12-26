/-! The finite half: on a finite carrier, E73 and E124 force `x = y`. -/
namespace E73_E124

/-- If every right translation is surjective, E73 and E124 force a single element. -/
theorem trivial_of_right_surjective {α : Type _} (op : α → α → α)
    (h73 : ∀ x y, x = op y (op y (op x y))) (h124 : ∀ x y, x = op y (op (op y x) x))
    (sur : ∀ y z, ∃ x, op x y = z) : ∀ x y : α, x = y := by
  -- s x y := x ◇ (x ◇ y) is the inverse of right translation by x
  have k : ∀ x y, op (op x (op x y)) x = y := by
    intro x y; obtain ⟨u, hu⟩ := sur x y; rw [← hu, ← h73]
  have a18 : ∀ x y, op (op y (op y x)) (op x y) = y := by
    intro x y
    have h := h124 y (op y (op y x)); rw [k] at h; exact h.symm
  have a71 : ∀ x y, op (op y (op y (op y (op y x)))) x = y := by
    intro x y; have := a18 (op y (op y x)) y; rw [k] at this; exact this
  have a146 : ∀ x y, op y (op y x) = op x (op x (op x (op x y))) := by
    intro x y
    have h := h73 (op y (op y (op y (op y x)))) x; rw [a71] at h
    have h2 := a71 y x; have h3 := h73 (op x (op x (op x (op x y)))) y; rw [h2] at h3; exact h3.symm
  have a79 : ∀ x y, op x (op x y) = op (op y x) (op (op y x) x) := by
    intro x y; have h := h73 (op x (op x y)) (op y x); rw [a18] at h; exact h
  have a84 : ∀ x y, op (op x (op x y)) (op (op x (op x y)) (op y x)) = y := by
    intro x y
    have h := a18 y x; have h2 := k x y; have e := h73 (op x (op x y)) (op y x)
    grind
  have a245 : ∀ x y, op (op y x) (op (op y x) (op x (op x y))) = y := by
    intro x y
    have h := a79 (op y x) (op x (op x y)); rw [a18] at h; rw [h, ← h73]
  have a268 : ∀ x y, op (op y (op y x)) (op (op y (op y x)) x) = x := by
    intro x y
    have h := a146 (op x y) (op y (op y x))
    grind
  have a282 : ∀ x y, op x (op x y) = y := by
    intro x y
    have h := a268 x (op y (op x y)); have h1 := h73 (op y (op x y)) x
    grind
  intro x y
  have h1 := h73 x y; rw [a282] at h1
  have h2 := h73 y x; rw [a282] at h2
  have h3 := h124 x y; have h4 := h124 y x
  grind
theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n) (inj : ∀ x y, f x = f y → x = y) : ∀ z, ∃ x, f x = z := by
  intro z
  apply Classical.byContradiction
  intro h
  have nd : ((List.finRange n).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange n).imp (fun hne he => hne (inj _ _ he))
  have nd' : (z :: (List.finRange n).map f).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hm => by obtain ⟨x, _, hx⟩ := List.mem_map.1 hm; exact h ⟨x, hx⟩, nd⟩
  have := nd'.length_le_of_subset (fun x _ => List.mem_finRange x)
  simp at this
  omega

/-- On a finite carrier, E73 and E124 force `x = y`. -/
theorem finite_trivial {n : Nat} (op : Fin n → Fin n → Fin n)
    (h73 : ∀ x y, x = op y (op y (op x y))) (h124 : ∀ x y, x = op y (op (op y x) x)) : ∀ x y : Fin n, x = y :=
  trivial_of_right_surjective op h73 h124 fun y =>
    fin_surj_of_inj (fun x => op x y) fun x x' h => by
      have h1 := h73 x y; have h2 := h73 x' y
      rw [h1, h, ← h2]
end E73_E124
