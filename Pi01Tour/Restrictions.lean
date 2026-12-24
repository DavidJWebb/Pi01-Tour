import Pi01Tour.DegreeDominance
import Pi01Tour.DNC
import Pi01Tour.Randomness
import Pi01Tour.Lowness

/-!
# Oracles computing no Π⁰₁-immune set (Tour §11)

Apply the results of §§1, 4 and 5 to the mixed lowness class.
For the negative version of 11.2 we keep both inequalities on the
same infinite set of inputs.
-/

open scoped Computability
open Computability Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

variable {A B : Set ℕ}

theorem LowForMixed.downward (ha : LowForMixed A) (hb : B.oracle ≤ᵀ A.oracle) :
    LowForMixed B :=
  lowForMixed_iff.mpr fun h ↦ lowForMixed_iff.mp ha (h.mono hb)

theorem LowForMixed.delta_two (ha : LowForMixed A) : IsDelta ∅ 2 (· ∈ A) := by
  by_contra h
  exact lowForMixed_iff.mp ha (immuneDegree_of_not_delta_two h).computes

theorem LowForMixed.not_ed (ha : LowForMixed A) : ¬ ComputesED A :=
  fun h ↦ lowForMixed_iff.mp ha (computesImmune_of_ed h)

theorem LowForMixed.not_high (ha : LowForMixed A) : ¬ HighAt 1 A :=
  fun h ↦ ha.not_ed (computesED_iff.mpr (Or.inl h))

theorem LowForMixed.not_dnc (ha : LowForMixed A) : ¬ ComputesDNC A :=
  fun h ↦ ha.not_ed (computesED_iff.mpr (Or.inr h))

theorem LowForMixed.not_schnorr (ha : LowForMixed A) (hb : B.oracle ≤ᵀ A.oracle) :
    ¬ IsSchnorrRandom B.memBool :=
  fun h ↦ lowForMixed_iff.mp (ha.downward hb) (immuneDegree_of_schnorr h).computes

theorem LowForMixed.not_robinson (ha : LowForMixed A) (hb : B.oracle ≤ᵀ A.oracle) :
    ¬ RobinsonDominant B :=
  fun h ↦ lowForMixed_iff.mp (ha.downward hb)
    ⟨prefixSet B, (turingEquivalent_prefixSet B).1, h.immune_prefixSet⟩

/-- Negative form of 11.2. The approximation may depend on the choice
of subsequence, and the deadline is computable without A. -/
theorem lowForMixed_iff_fast_subsequences :
    LowForMixed A ↔ ∀ h : ℕ → ℕ, ComputableIn {A.oracle} h → StrictMono h →
      ∃ (a : Approx A) (g : ℕ → ℕ), Computable g ∧
        {n | a.modulus (h n) ≤ h n ∧ h n ≤ g n}.Infinite := by
  rw [lowForMixed_iff]
  exact ⟨fun hn _ ↦ fast_subsequence_of_not_computesImmune hn,
    fun hf hi ↦ (degreeDominant_of_computesImmune hi).not_fast_subsequences hf⟩

end Pi01Tour
