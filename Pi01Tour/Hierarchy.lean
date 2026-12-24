import Pi01Tour.Randomness
import TauCeti.Computability.Jump.Iterate

/-! # Transferring jumps to immune representatives (Tour §§6.1–6.4) -/

open scoped Computability
open Computability Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

/-- Definitions 6.1 and 6.2 impose only the indicated jump inequalities. -/
def LowAt (n : ℕ) (A : Set ℕ) : Prop :=
  (Set.jump^[n] A).oracle ≤ᵀ (Set.jump^[n] (∅ : Set ℕ)).oracle

def HighAt (n : ℕ) (A : Set ℕ) : Prop :=
  (Set.jump^[n + 1] (∅ : Set ℕ)).oracle ≤ᵀ (Set.jump^[n] A).oracle

/-- The random jump inversion input in Theorem 6.3. -/
def RandomJumpInversion : Prop :=
  ∀ A : Set ℕ, IsDelta ∅ 2 (· ∈ A) →
    ∃ R : Set ℕ, IsMartinLofRandom R.memBool ∧ IsDelta ∅ 2 (· ∈ R) ∧
      R.jump.oracle ≡ᵀ A.jump.oracle

/-- Theorem 6.3, conditional on Downey–Miller. The immune set is S(R). -/
theorem immune_same_jump (dm : RandomJumpInversion) {A : Set ℕ}
    (ha : IsDelta ∅ 2 (· ∈ A)) :
    ∃ B : Set ℕ, Pi01Immune B ∧ IsDelta ∅ 2 (· ∈ B) ∧ B.jump.oracle ≡ᵀ A.jump.oracle := by
  obtain ⟨R, hr, hd, hj⟩ := dm A ha
  have he := turingEquivalent_prefixSet R
  have hd' := he.1.trans (isDelta_two_mem_iff_turingReducible_jump.mp hd)
  have hj' := Set.turingEquivalent_jump_jump he
  exact ⟨prefixSet R, immune_prefixSet_of_schnorr hr.isSchnorrRandom,
    isDelta_two_mem_iff_turingReducible_jump.mpr hd',
    ⟨hj'.1.trans hj.1, hj.2.trans hj'.2⟩⟩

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

/-- Corollary 6.4. The second argument is the Jockusch–Shore population
theorem in the c.e. degrees, expressed using c.e. representatives. -/
theorem populate_immune (dm : RandomJumpInversion)
    (js : Populates (fun A ↦ REPred (· ∈ A))) :
    Populates (fun B ↦ Pi01Immune B ∧ IsDelta ∅ 2 (· ∈ B)) := by
  obtain ⟨hhigh, hlow, A, ha, hmid⟩ := js
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · obtain ⟨X, hx, h, hn⟩ := hhigh n
    obtain ⟨Y, hy, hd, he⟩ := immune_same_jump dm (delta_two_of_ce hx)
    exact ⟨Y, ⟨hy, hd⟩, (same_levels he (n + 1)).1.mpr h, (same_levels he n).1.mp.mt hn⟩
  · obtain ⟨X, hx, h, hn⟩ := hlow n
    obtain ⟨Y, hy, hd, he⟩ := immune_same_jump dm (delta_two_of_ce hx)
    exact ⟨Y, ⟨hy, hd⟩, (same_levels he (n + 1)).2.mpr h, (same_levels he n).2.mp.mt hn⟩
  · obtain ⟨B, hb, hd, he⟩ := immune_same_jump dm (delta_two_of_ce ha)
    exact ⟨B, ⟨hb, hd⟩, fun n ↦ ⟨(same_levels he n).1.mp.mt (hmid n).1,
      (same_levels he n).2.mp.mt (hmid n).2⟩⟩

end Pi01Tour
