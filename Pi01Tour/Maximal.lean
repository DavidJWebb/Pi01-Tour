import Pi01Tour.Lowness
import TauCeti.Computability.Jump.Low

/-! # Oracles whose maximal sets are all c.e. (Tour §11) -/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.Computability PaperLib.ArithmeticalHierarchy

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

variable {A : Set ℕ}

/-- The c.e. degree and branching conclusions are independent of Yates's theorem. -/
theorem AllMaximalCE.branching (h : AllMaximalCE A) : BranchingCE A := by
  obtain ⟨M, N, hm, hn, hm', hn', hg⟩ := exists_isMaximalIn_isSetDegreeGLB A
  exact ⟨isCE_degree_of_forall_isMaximalIn_rePred h, M, N, h M hm, h N hn,
    fun hmn ↦ hm' (hg.greatest TuringReducible.rfl hmn),
    fun hnm ↦ hn' (hg.greatest hnm TuringReducible.rfl), hg⟩

/-- Splicing the complete witness into the prefix set produces an A-maximal
set of degree A'. By the hypothesis this representative is c.e. -/
theorem AllMaximalCE.low (h : AllMaximalCE A) (yates : HasCompleteMaximal A) : A.Low := by
  obtain ⟨M, hm, he⟩ := yates
  obtain ⟨N, hn, he'⟩ := exists_isMaximalIn_turingEquivalent_join hm
  have hn' : IsSigma ∅ 1 (· ∈ N) := isSigma_one_empty_iff_rePred.mpr (h N hn)
  have hnK : N.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
    (isSigma_one_iff_manyOneReducible_jump.mp hn').turingReducible_oracle
  exact Set.low_iff_jump_turingReducible.mpr (he.2.trans (he'.2.trans hnK))

/-- Theorem 11.5. Yates's theorem is a local hypothesis, never an axiom. -/
theorem low_branching_ce (yates : HasCompleteMaximal A) (h : AllMaximalCE A) :
    A.Low ∧ BranchingCE A :=
  ⟨h.low yates, h.branching⟩

end Pi01Tour
