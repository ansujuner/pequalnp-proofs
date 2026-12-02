import PEqualNP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_gct_140 :
    ∀ (F : Type) [Field F],
      PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  intro F _
  let leftEnd : Fin 6 → Fin 3 := ![0, 1, 2, 0, 0, 1]
  let rightEnd : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 2]
  let otherEnd (i : Fin 6) (b : Fin 3) := if b = leftEnd i then rightEnd i else leftEnd i
  let weight (i : Fin 6) (b : Fin 3) : F :=
    if leftEnd i = rightEnd i then (if b = leftEnd i then 1 else -1)
    else if b = leftEnd i ∨ b = rightEnd i then 1 else 0
  let A (i : Fin 6) (a : Fin 3) : F := if a = leftEnd i ∨ a = rightEnd i then 1 else 0
  let C (i : Fin 6) (b c : Fin 3) : F := if c = otherEnd i b then weight i b else 0
  let D (i : Fin 6) (b d : Fin 3) : F := if d = otherEnd i b then 1 else 0
  refine ⟨fun i a b c d => A i a * C i b c * D i b d,
    fun i => ⟨A i, C i, D i, fun _ _ _ _ => rfl⟩, fun a b c d => ?_⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_succ, A, C, D, weight, otherEnd, leftEnd, rightEnd,
      PEqualNP.RiffleRank.pairId]
