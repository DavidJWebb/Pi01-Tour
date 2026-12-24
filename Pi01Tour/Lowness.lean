import Pi01Tour.Basic
import Papers.arxiv_2609_13297.LownessCharacterization
import PaperLib.Computability.TuringDegree.DeltaTwo

/-! # Two lowness classes (Tour §10) -/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.Computability PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

/-- Definition 10.1. -/
def LowForPi01 (A : Set ℕ) : Prop := ∀ X, Pi01Immune X → ImmuneIn A X

/-- Definition 10.2. The conclusion is ordinary immunity relative to A. -/
def LowForMixed (A : Set ℕ) : Prop := ∀ X, Pi01Immune X → IsImmuneIn A X

def CoenumeratesImmune (A : Set ℕ) : Prop :=
  ∃ X : Set ℕ, IsPi A 1 (· ∈ X) ∧ Pi01Immune X

variable {A X : Set ℕ}

/-- The note uses c.e. subsets in its formulation of ordinary immunity.
Here is the equivalence with the Tour's Definition 1.1. -/
theorem ordinary_immune_iff :
    IsImmuneIn A X ↔ X.Infinite ∧
      ∀ Y : Set ℕ, Y.oracle ≤ᵀ A.oracle → Y.Infinite → ¬ Y ⊆ X := by
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun Y hy ↦ h Y ?_⟩
    exact (computablePredIn_singleton_iff_turingReducible_oracle.mpr hy).rePredIn
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun W hw hw' hsub ↦ ?_⟩
    have hs : IsSigma A 1 (· ∈ W) :=
      isSigma_one_iff_exists_recursiveIn_domain.mpr
        (rePredIn_iff_exists_recursiveIn_domain.mp hw)
    obtain ⟨Y, hYW, hY, hd⟩ := Set.exists_isDelta_one_subset_of_isSigma_one hw' hs
    exact h Y (isDelta_one_mem_iff_turingReducible.mp hd) hY (hYW.trans hsub)

/-- Theorem 10.3(1). -/
theorem lowForMixed_iff : LowForMixed A ↔ ¬ ComputesImmune A := by
  constructor
  · rintro h ⟨X, hx, hi⟩
    exact (ordinary_immune_iff.mp (h X hi)).2 X hx hi.1 Set.Subset.rfl
  · intro h X hi
    exact ordinary_immune_iff.mpr
      ⟨hi.1, fun Y hy hy' hs ↦ h ⟨Y, hy, hi.of_subset hs hy'⟩⟩

theorem lowForPi01_iff_note : LowForPi01 A ↔ IsLowForPi01Immunity A := by
  rw [isLowForPi01Immunity_iff_forall_infinite]
  exact ⟨fun h X hi hx ↦ (h X ⟨hi, hx⟩).2, fun h X hx ↦ ⟨hx.1, h X hx.1 hx.2⟩⟩

/-- Theorem 10.3(2). -/
theorem lowForPi01_iff : LowForPi01 A ↔ ¬ CoenumeratesImmune A :=
  lowForPi01_iff_note.trans mem_lowPi01IM_iff_mem_pi01BNPi01IM

/-- Theorem 10.4 (Lachlan's minimal pair of maximal sets). -/
theorem maximal_minimal_pair :
    ∃ M N : Set ℕ, M.IsCEMaximal ∧ N.IsCEMaximal ∧
      ∀ B : Set ℕ, B.oracle ≤ᵀ M.oracle → B.oracle ≤ᵀ N.oracle → ComputablePred (· ∈ B) :=
  exists_isCEMaximal_forall_computablePred

/-- Theorem 10.5, using the self-modulus proof in the note's addendum. -/
theorem lowForPi01_iff_delta_one : LowForPi01 A ↔ IsDelta ∅ 1 (· ∈ A) :=
  lowForPi01_iff_note.trans isLowForPi01Immunity_iff_isDelta_one_addendum

/-- Conjecture 1.6. -/
theorem coenumerates_iff_noncomputable :
    CoenumeratesImmune A ↔ ¬ ComputablePred (· ∈ A) := by
  rw [← not_iff_not, ← lowForPi01_iff, not_not, lowForPi01_iff_note,
    isLowForPi01Immunity_iff_computablePred]

end Pi01Tour
