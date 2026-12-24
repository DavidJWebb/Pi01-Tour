import Pi01Tour.Randomness
import Pi01Tour.Domination
import ClassicalComputabilityTheory.Theorems.DowneyMillerJumpInversion
import ClassicalComputabilityTheory.Theorems.JockuschShoreHierarchy
import ClassicalComputabilityTheory.Theorems.JockuschShoreIntermediate
import TauCeti.Computability.Jump.Iterate

/-! # Transferring jumps to immune representatives (Tour §§6.1–6.4) -/

open scoped Computability
open Computability Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

/-- The random jump inversion input in Theorem 6.3. -/
def RandomJumpInversion : Prop :=
  ∀ A : Set ℕ, IsDelta ∅ 2 (· ∈ A) →
    ∃ R : Set ℕ, IsMartinLofRandom R.memBool ∧ IsDelta ∅ 2 (· ∈ R) ∧
      R.jump.oracle ≡ᵀ A.jump.oracle

/-- Downey–Miller in the form used by the Tour. -/
theorem random_jump_inversion : RandomJumpInversion :=
  fun _ ha ↦ exists_random_same_jump ha

private theorem transfer_random_jump {S : Set ℕ}
    (h : ∃ R : Set ℕ, IsMartinLofRandom R.memBool ∧ IsDelta ∅ 2 (· ∈ R) ∧
      R.jump.oracle ≡ᵀ S.oracle) :
    ∃ B : Set ℕ, Pi01Immune B ∧ IsDelta ∅ 2 (· ∈ B) ∧ B.jump.oracle ≡ᵀ S.oracle := by
  obtain ⟨R, hr, hd, hj⟩ := h
  have he := turingEquivalent_prefixSet R
  have hd' := he.1.trans (isDelta_two_mem_iff_turingReducible_jump.mp hd)
  have hj' := Set.turingEquivalent_jump_jump he
  exact ⟨prefixSet R, immune_prefixSet_of_schnorr hr.isSchnorrRandom,
    isDelta_two_mem_iff_turingReducible_jump.mpr hd',
    ⟨hj'.1.trans hj.1, hj.2.trans hj'.2⟩⟩

/-- The full jump-inversion statement also holds for Π⁰₁-immune sets. -/
theorem immune_jump_inversion {S : Set ℕ} (hs : IsSigma ∅ 2 (· ∈ S))
    (hle : (∅ : Set ℕ).jump.oracle ≤ᵀ S.oracle) :
    ∃ B : Set ℕ, Pi01Immune B ∧ IsDelta ∅ 2 (· ∈ B) ∧ B.jump.oracle ≡ᵀ S.oracle :=
  transfer_random_jump (exists_random_jump_inversion hs hle)

/-- Theorem 6.3. The immune set is the prefix set of a random real. -/
theorem immune_same_jump {A : Set ℕ} (ha : IsDelta ∅ 2 (· ∈ A)) :
    ∃ B : Set ℕ, Pi01Immune B ∧ IsDelta ∅ 2 (· ∈ B) ∧ B.jump.oracle ≡ᵀ A.jump.oracle :=
  transfer_random_jump (random_jump_inversion A ha)

/-- Proper levels above each positive index, and the intermediate case. -/
def Populates (P : Set ℕ → Prop) : Prop :=
  (∀ n : ℕ, ∃ A, P A ∧ HighAt (n + 2) A ∧ ¬ HighAt (n + 1) A) ∧
  (∀ n : ℕ, ∃ A, P A ∧ LowAt (n + 2) A ∧ ¬ LowAt (n + 1) A) ∧
  ∃ A, P A ∧ ∀ n : ℕ, ¬ HighAt (n + 1) A ∧ ¬ LowAt (n + 1) A

theorem same_levels {A B : Set ℕ} (h : B.jump.oracle ≡ᵀ A.jump.oracle) (n : ℕ) :
    (HighAt (n + 1) B ↔ HighAt (n + 1) A) ∧
    (LowAt (n + 1) B ↔ LowAt (n + 1) A) := by
  have he : (Set.jump^[n + 1] B).oracle ≡ᵀ (Set.jump^[n + 1] A).oracle :=
    Set.turingEquivalent_iterate_jump_iterate_jump h n
  exact ⟨⟨fun hb ↦ hb.trans he.1, fun ha ↦ ha.trans he.2⟩,
    ⟨fun hb ↦ he.2.trans hb, fun ha ↦ he.1.trans ha⟩⟩

theorem delta_two_of_ce {A : Set ℕ} (ha : REPred (· ∈ A)) : IsDelta ∅ 2 (· ∈ A) := by
  apply isDelta_two_mem_iff_turingReducible_jump.mpr
  exact (isSigma_one_iff_manyOneReducible_jump.mp
    (isSigma_one_empty_iff_rePred.mpr ha)).turingReducible_oracle

/-- Jockusch–Shore, Corollaries 3.3 and 3.4, restricted to the levels
that transfer along equivalence of first jumps. -/
theorem populate_ce : Populates (fun A ↦ REPred (· ∈ A)) := by
  obtain ⟨A, ha, hm⟩ := exists_ce_intermediate_jump_levels
  exact ⟨fun n ↦ (exists_ce_proper_jump_levels (n+1)).1,
    fun n ↦ (exists_ce_proper_jump_levels (n+1)).2, A, ha, fun n ↦ hm (n+1)⟩

/-- Corollary 6.4 above level zero, including the intermediate degree. -/
theorem populate_immune :
    Populates (fun B ↦ Pi01Immune B ∧ IsDelta ∅ 2 (· ∈ B)) := by
  obtain ⟨hhigh, hlow, A, ha, hmid⟩ := populate_ce
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · obtain ⟨X, hx, h, hn⟩ := hhigh n
    obtain ⟨Y, hy, hd, he⟩ := immune_same_jump (delta_two_of_ce hx)
    exact ⟨Y, ⟨hy, hd⟩, (same_levels he (n + 1)).1.mpr h, (same_levels he n).1.mp.mt hn⟩
  · obtain ⟨X, hx, h, hn⟩ := hlow n
    obtain ⟨Y, hy, hd, he⟩ := immune_same_jump (delta_two_of_ce hx)
    exact ⟨Y, ⟨hy, hd⟩, (same_levels he (n + 1)).2.mpr h, (same_levels he n).2.mp.mt hn⟩
  · obtain ⟨B, hb, hd, he⟩ := immune_same_jump (delta_two_of_ce ha)
    exact ⟨B, ⟨hb, hd⟩, fun n ↦ ⟨(same_levels he n).1.mp.mt (hmid n).1,
      (same_levels he n).2.mp.mt (hmid n).2⟩⟩

end Pi01Tour
