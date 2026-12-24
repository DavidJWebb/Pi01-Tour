import Pi01Tour.Lowness
import ClassicalComputabilityTheory.Theorems.YatesCompleteMaximal
import TauCeti.Computability.Jump.Low

/-! # Oracles whose maximal sets are all c.e. (Tour §11) -/

open scoped Computability
open Papers.arxiv_2609_13297

namespace Pi01Tour

def AllMaximalCE (A : Set ℕ) : Prop :=
  ∀ M : Set ℕ, M.IsMaximalIn A → REPred (· ∈ M)

/-- Definition 11.4. Representatives M and N witness branching. -/
def BranchingCE (A : Set ℕ) : Prop :=
  (TuringDegree.ofSet A).IsCE ∧
    ∃ M N : Set ℕ, REPred (· ∈ M) ∧ REPred (· ∈ N) ∧
      ¬ M.oracle ≤ᵀ N.oracle ∧ ¬ N.oracle ≤ᵀ M.oracle ∧
      PaperLib.Set.IsSetDegreeGLB M N A

/-- The instance of Yates's relativized theorem needed for the low part of 11.5. -/
def HasCompleteMaximal (A : Set ℕ) : Prop :=
  ∃ M : Set ℕ, M.IsMaximalIn A ∧ (M.join A).oracle ≡ᵀ A.jump.oracle

/-- Yates's Complete Maximal Set Theorem over the base oracle A. -/
theorem has_complete_maximal (A : Set ℕ) : HasCompleteMaximal A :=
  Set.exists_complete_maximalIn A

/-- Splicing the complete witness into the prefix set of A gives an
A-maximal set whose own degree is the jump of A. -/
theorem exists_maximalIn_of_jump_degree (A : Set ℕ) :
    ∃ N : Set ℕ, N.IsMaximalIn A ∧ N.oracle ≡ᵀ A.jump.oracle := by
  obtain ⟨M, hm, he⟩ := has_complete_maximal A
  obtain ⟨N, hn, he'⟩ := exists_isMaximalIn_turingEquivalent_join hm
  exact ⟨N, hn, he'.1.trans he.1, he.2.trans he'.2⟩

variable {A : Set ℕ}

/-- The c.e. degree and branching conclusions are independent of Yates's theorem. -/
theorem AllMaximalCE.branching (h : AllMaximalCE A) : BranchingCE A := by
  obtain ⟨M, N, hm, hn, hm', hn', hg⟩ := exists_isMaximalIn_isSetDegreeGLB A
  exact ⟨isCE_degree_of_forall_isMaximalIn_rePred h, M, N, h M hm, h N hn,
    fun hmn ↦ hm' (hg.greatest TuringReducible.rfl hmn),
    fun hnm ↦ hn' (hg.greatest hnm TuringReducible.rfl), hg⟩

/-- Under the collapse hypothesis, the jump has a c.e. representative. -/
theorem AllMaximalCE.low (h : AllMaximalCE A) : A.Low := by
  obtain ⟨N, hn, he⟩ := exists_maximalIn_of_jump_degree A
  exact Set.low_iff_jump_turingReducible.mpr
    (he.2.trans (Set.turingReducible_jump_of_rePred ∅ (h N hn)))

/-- Theorem 11.5. If every A-maximal set is c.e., then A has low
branching c.e. degree. -/
theorem low_branching_ce (h : AllMaximalCE A) : A.Low ∧ BranchingCE A :=
  ⟨h.low, h.branching⟩

end Pi01Tour
