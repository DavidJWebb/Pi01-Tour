import Pi01Tour.Hierarchy
import Pi01Tour.LowGeneric
import Pi01Tour.Separation
import Pi01Tour.FiniteDegrees

/-!
# The first proper high and low levels (Tour 6.4)

An equivalence of jumps cannot in general transfer an inequality at
level zero. We construct the two witnesses at this boundary directly.
Neither construction needs jump inversion or hierarchy population.
-/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy PaperLib.Approximation

namespace Pi01Tour

/-- The low generic is noncomputable by immunity. -/
theorem proper_low_immune :
    ∃ A : Set ℕ, (Pi01Immune A ∧ IsDelta ∅ 2 (· ∈ A)) ∧ LowAt 1 A ∧ ¬ LowAt 0 A := by
  obtain ⟨A, hl, _, hi⟩ := low_generic_immune
  have hd := isDelta_two_mem_iff_turingReducible_jump.mpr (A.turingReducible_jump.trans hl.1)
  refine ⟨A, ⟨hi, hd⟩, hl.1, fun h ↦ hi.not_pi_one ?_⟩
  exact isPi_one_empty_mem_iff_rePred_notMem.mpr
    ((Set.turingReducible_empty_iff A).mp h).not.to_re

/-- An incomplete maximal degree has a 2-c.e. immune representative. -/
theorem proper_high_immune_two_ce :
    ∃ A : Set ℕ, (Pi01Immune A ∧ IsDelta ∅ 2 (· ∈ A)) ∧ HighAt 1 A ∧
      ¬ HighAt 0 A ∧ IsNCE 2 A := by
  obtain ⟨M, hm, hn⟩ := exists_maximal_avoiding (∅ : Set ℕ).not_computablePred_mem_jump
  obtain ⟨B, hb, he, hi⟩ := exists_immune_ce_rep hm.rePred (maximal_high hm)
  have hp := turingEquivalent_prefixSet B
  have hd := isDelta_two_mem_iff_turingReducible_jump.mpr
    (hp.1.trans (ce_le_jump (isSigma_one_empty_iff_rePred.mpr hb)))
  have ht := two_ce_prefixSet hb
  refine ⟨prefixSet B, ⟨hi, hd⟩, high_of_nce_immune ht hi, ?_, ht⟩
  intro h
  exact hn (h.trans (hp.1.trans he.1))

/-- Consecutive levels starting at zero, together with the intermediate case. -/
def PopulatesAll (P : Set ℕ → Prop) : Prop :=
  (∀ n : ℕ, ∃ A, P A ∧ HighAt (n + 1) A ∧ ¬ HighAt n A) ∧
  (∀ n : ℕ, ∃ A, P A ∧ LowAt (n + 1) A ∧ ¬ LowAt n A) ∧
  ∃ A, P A ∧ ∀ n : ℕ, ¬ HighAt n A ∧ ¬ LowAt n A

/-- Corollary 6.4, including the differences with H₀ and L₀. -/
theorem populate_all_immune :
    PopulatesAll (fun A ↦ Pi01Immune A ∧ IsDelta ∅ 2 (· ∈ A)) := by
  obtain ⟨hh, hl, B, hb, hm⟩ := populate_immune
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, B, hb, fun n ↦ ?_⟩
  · cases n with
    | zero =>
      obtain ⟨A, ha, h, hn, _⟩ := proper_high_immune_two_ce
      exact ⟨A, ha, h, hn⟩
    | succ n => exact hh n
  · cases n with
    | zero => exact proper_low_immune
    | succ n => exact hl n
  · cases n with
    | zero =>
      exact ⟨fun h ↦ (hm 0).1 (Set.turingReducible_jump_jump h),
        fun h ↦ (hm 0).2 (Set.turingReducible_jump_jump h)⟩
    | succ n => exact hm n

/-- The argument after Corollary 7.2 works for every high₂ nonhigh c.e. set. -/
theorem separation_high_two {B : Set ℕ} (hb : REPred (· ∈ B))
    (hh : HighAt 2 B) (hn : ¬ HighAt 1 B) :
    ∃ A : Set ℕ, A.Low ∧ OneGeneric A ∧ Pi01Immune A ∧ ¬ A.oracle ≤ᵀ B.oracle ∧
      ∀ S : Set ℕ, IsPi A 1 (· ∈ S) → ¬ ImmuneIn B S := by
  obtain ⟨A, hl, hg, hi⟩ := low_generic_immune
  have hnl : ¬ LowAt 2 B :=
    fun h ↦ (∅ : Set ℕ).jump.jump.not_jump_turingReducible (hh.trans h)
  exact ⟨A, hl, hg, hi, fun h ↦ hn ((computesImmune_iff_high_of_ce hb).mp ⟨A, h, hi⟩),
    fun _ hs ↦ low_vs_not_low_two hl (delta_two_of_ce hb) hnl hs⟩

/-- The counterexample to Conjecture 1.7 with the manuscript's witnesses.
See also `relativized_counterexample` for two c.e. witnesses. -/
theorem exists_separation_high_two :
    ∃ B : Set ℕ, REPred (· ∈ B) ∧ HighAt 2 B ∧ ¬ HighAt 1 B ∧
      ∃ A : Set ℕ, A.Low ∧ OneGeneric A ∧ Pi01Immune A ∧ ¬ A.oracle ≤ᵀ B.oracle ∧
        ∀ S : Set ℕ, IsPi A 1 (· ∈ S) → ¬ ImmuneIn B S := by
  obtain ⟨B, hb, hh, hn⟩ := populate_ce.1 0
  exact ⟨B, hb, hh, hn, separation_high_two hb hh hn⟩

end Pi01Tour
