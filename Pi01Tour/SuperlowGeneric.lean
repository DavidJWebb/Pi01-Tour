import Pi01Tour.StageBounds
import Pi01Tour.OmegaCE
import Pi01Tour.FiniteDegrees
import Pi01Tour.Superlow

/-!
# Superlow generic immune sets (Tour §9)

The bound is on revisions of the jump approximation. By Theorem 9.3
this suffices for superlowness. We also record the proper ω-c.e.
conclusion both for this generic real and for the prefix set of a
superlow random real.
-/

open scoped Computability
open Computability PaperLib.Approximation Papers.arxiv_2609_13297

namespace Pi01Tour

variable {A B : Set ℕ}

def ProperOmegaCE (A : Set ℕ) : Prop := IsOmegaCE A ∧ ∀ n, ¬ IsNCE n A

theorem Superlow.low (h : Superlow A) : A.Low :=
  Set.low_iff_jump_turingReducible.mpr (TruthTableReducible.turingReducible_oracle h)

theorem Superlow.downward (h : Superlow B) (hle : A.oracle ≤ᵀ B.oracle) : Superlow A :=
  (OneOneReducible.truthTableReducible (Set.oneOneReducible_jump_jump hle)).trans h

theorem Superlow.omegaCE (h : Superlow A) : IsOmegaCE A :=
  omegaCE_iff_tt_jump.mpr
    ((OneOneReducible.truthTableReducible (Set.oneOneReducible_jump A)).trans h)

theorem Superlow.proper (h : Superlow A) (hi : Pi01Immune A) : ProperOmegaCE A := by
  refine ⟨h.omegaCE, fun _ hn ↦ ?_⟩
  exact (∅ : Set ℕ).jump.not_jump_turingReducible
    ((high_of_nce_immune hn hi).trans h.low.1)

open Extension

/-- Uniform version of Theorem 9.5. -/
theorem superlow_generic_family {D : ℕ → Set ℕ} (hd : UniformPiOne D) :
    ∃ A : Set ℕ, Superlow A ∧ OneGeneric A ∧ FamilyImmune D A := by
  obtain ⟨w, p, hw, hm, ht, hp⟩ := increasing_approx hd
  obtain ⟨A, j, hg, hi, hj, hl⟩ := realization ht hp
  have hb : Computable (fun e ↦ stageBound (j e + 1)) :=
    primrec_stageBound.to_comp.comp (Computable.succ.comp hj)
  have ha : IsOmegaCE A.jump :=
    omegaCE_of_bits (computable_jumpGuess hw hj) hb hl (hm.jump_bound j)
  exact ⟨A, tt_of_omegaCE ha, hg, hi⟩

/-- Theorem 9.5. No basis theorem is needed. -/
theorem superlow_generic_immune :
    ∃ A : Set ℕ, Superlow A ∧ OneGeneric A ∧ Pi01Immune A := by
  obtain ⟨A, hl, hg, hi⟩ := superlow_generic_family uniform_coceFamily
  exact ⟨A, hl, hg, pi01Immune_of_family hi⟩

theorem superlow_generic_proper :
    ∃ A : Set ℕ, Superlow A ∧ OneGeneric A ∧ Pi01Immune A ∧ ProperOmegaCE A := by
  obtain ⟨A, hl, hg, hi⟩ := superlow_generic_immune
  exact ⟨A, hl, hg, hi, hl.proper hi⟩

/-- In Theorem 9.6 the prefix set itself is properly ω-c.e. -/
theorem superlow_random_prefix (basis : SuperlowBasis) :
    ∃ R : Set ℕ, Superlow R ∧ IsMartinLofRandom R.memBool ∧
      Superlow (prefixSet R) ∧ Pi01Immune (prefixSet R) ∧ ProperOmegaCE (prefixSet R) := by
  obtain ⟨R, hl, hr, _⟩ := superlow_random_immune basis
  have hs := hl.downward (turingEquivalent_prefixSet R).1
  have hi := immune_prefixSet_of_schnorr hr.isSchnorrRandom
  exact ⟨R, hl, hr, hs, hi, hs.proper hi⟩

end Pi01Tour
