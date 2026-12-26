import Laws
import E73_E124
import E73_E124_Finite
import E1519_E3918
namespace ETP
open Check

/-- the headline pairs restated for the ETP law definitions -/
theorem n_1519_3918_2 : Refutes E1519 E3918 E2 := by
  obtain ⟨op, h1, h2⟩ := E1519_E3918.infinite_model
  exact ⟨Nat, op, fun f => h1 (f 0) (f 1), fun f => h2 (f 0) (f 1), fun h => absurd (show (0 : Nat) = 1 from h fun n => n) (by decide)⟩

/-- E2128 and E3512 are the opposite laws of E1519 and E3918 -/
theorem n_2128_3512_2 : Refutes E2128 E3512 E2 := by
  obtain ⟨op, h1, h2⟩ := E1519_E3918.infinite_model
  exact ⟨Nat, fun x y => op y x, fun f => h1 (f 0) (f 1), fun f => h2 (f 1) (f 0), fun h => absurd (show (0 : Nat) = 1 from h fun n => n) (by decide)⟩

/-- E73 and E124: a model on ℕ … -/
theorem n_73_124_2 : Refutes E73 E124 E2 := by
  obtain ⟨op, h1, h2⟩ := E73_E124.infinite_model
  exact ⟨Nat, op, fun f => h1 (f 0) (f 1), fun f => h2 (f 0) (f 1), fun h => absurd (show (0 : Nat) = 1 from h fun n => n) (by decide)⟩

/-- … but none on a finite set with two or more elements. -/
theorem finite_73_124_2 {n : Nat} (op : Fin n → Fin n → Fin n) (h1 : Models op E73) (h2 : Models op E124) : Models op E2 :=
  fun f => E73_E124.finite_trivial op (fun x y => h1 fun k => if k = 0 then x else y)
    (fun x y => h2 fun k => if k = 0 then x else y) (f 0) (f 1)

/-- E206 and E274 are the opposite laws of E124 and E73. -/
theorem n_206_274_2 : Refutes E206 E274 E2 := by
  obtain ⟨op, h1, h2⟩ := E73_E124.infinite_model
  exact ⟨Nat, fun x y => op y x, fun f => h2 (f 0) (f 1), fun f => h1 (f 0) (f 1), fun h => absurd (show (0 : Nat) = 1 from h fun n => n) (by decide)⟩

/-- E3 and E73 do not imply E125 (question of B. Le Floch, Lean Zulip, #Equational > Infinite counterexamples, 2025-09-29). -/
theorem n_3_73_125 : Refutes E3 E73 E125 :=
  check_sound (c := .mk [.mk [(0,1,2),(0,1,3)] true (2,3,0),.mk [] false (0,0,0),.mk [(0,1,2),(1,2,3)] false (1,3,0),.mk [(0,1,2),(3,1,2)] true (0,3,0)] [.mk false [] (0,1,2),.mk false [] (2,2,2),.mk false [(3,0,1)] (0,2,3)]
  [.mk [(0,[3,4,5,6])] 0 [],.mk [] 0 [],.mk [] 0 [],.mk [(3,[5,3,1,6])] 0 [],.mk [(1,[3])] 0 [],.mk [] 2 [],.mk [(2,[3,4,5,6])] 0 [],.mk [] 3 [3],.mk [(1,[4])] 0 [],.mk [] 2 [],.mk [(3,[3,4,5,6])] 0 [],.mk [] 0 [],.mk [] 0 [],.mk [] 0 []]
  5 [(0,0,0),(1,0,2),(1,1,1),(1,3,4),(1,4,2),(2,1,3),(2,2,2),(3,3,3),(4,4,4)] (.mk 1 [(0,0,1)] [(1,[0]),(0,[0,0,0,1])]) (.mk 2 [(0,1,2),(1,2,3),(1,3,4)] [(2,[0,1,2,3]),(0,[1,3,0,4])]) [0,1]) (by decide +kernel)
end ETP
