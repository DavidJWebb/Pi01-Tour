import Pi01Tour.CEDegrees
import Pi01Tour.Lowness
import TauCeti.Computability.Simple.Lowness

/-!
# Failure of the relativized conjecture (Tour §§1 and 7)

The argument works for every noncomputable low A. Of the two maximal
sets in a minimal pair, one must fail to compute A. Both are high.
This supplies witnesses without a hierarchy population assumption.
-/

open scoped Computability
open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy
open Papers.arxiv_2609_13297

namespace Pi01Tour

variable {A B : Set ℕ}

/-- Mixed lowness on c.e. degrees, combining Theorems 7.1 and 10.3. -/
theorem lowForMixed_iff_not_high (ha : (TuringDegree.ofSet A).IsCE) :
    LowForMixed A ↔ ¬ HighAt 1 A :=
  lowForMixed_iff.trans (not_congr (computes_iff_contains.trans (ce_degree_iff_high ha)))

/-- The known implication in Question 11.1. -/
theorem lowForMixed_of_nonhigh_ce_bound (hb : (TuringDegree.ofSet B).IsCE)
    (hn : ¬ HighAt 1 B) (hab : A.oracle ≤ᵀ B.oracle) : LowForMixed A :=
  lowForMixed_iff.mpr fun h ↦ hn ((ce_degree_iff_high hb).mp (computes_iff_contains.mp
    (h.mono hab)))

theorem maximal_high (hb : B.IsCEMaximal) : HighAt 1 B :=
  high_iff_dominant.mpr ⟨Nat.nth (· ∈ Bᶜ),
    computableIn_nth_of_turingReducible hb.infinite_compl B.turingReducible_compl,
    (Set.isDenseSimple_iff_eventually_lt.mp hb.isDenseSimple).2.2⟩

theorem high_not_low_two (hb : HighAt 1 B) : ¬ LowAt 2 B :=
  fun h ↦ (∅ : Set ℕ).jump.jump.not_jump_turingReducible
    ((Set.turingReducible_jump_jump (A := (∅ : Set ℕ).jump.jump)
      (B := B.jump) hb).trans h)

/-- Any noncomputable oracle lies outside at least one of the two lower cones. -/
theorem exists_maximal_avoiding (hn : ¬ ComputablePred (· ∈ A)) :
    ∃ B : Set ℕ, B.IsCEMaximal ∧ ¬ A.oracle ≤ᵀ B.oracle := by
  obtain ⟨M, N, hm, hn', hpair⟩ := maximal_minimal_pair
  by_cases h : A.oracle ≤ᵀ M.oracle
  · exact ⟨N, hn', fun h' ↦ hn (hpair A h h')⟩
  · exact ⟨M, hm, h⟩

/-- A stronger choice of witnesses for the negation of Conjecture 1.7.
A may be prescribed in advance, provided it is low and noncomputable. -/
theorem separation_for_low (ha : A.Low) (hn : ¬ ComputablePred (· ∈ A)) :
    ∃ B : Set ℕ, B.IsCEMaximal ∧ ¬ A.oracle ≤ᵀ B.oracle ∧
      ∀ S : Set ℕ, IsPi A 1 (· ∈ S) → ¬ ImmuneIn B S := by
  obtain ⟨B, hb, hn'⟩ := exists_maximal_avoiding hn
  have hd := isDelta_two_mem_iff_turingReducible_jump.mpr
    (ce_le_jump (isSigma_one_empty_iff_rePred.mpr hb.rePred))
  exact ⟨B, hb, hn', fun _ hs ↦ low_vs_not_low_two ha hd (high_not_low_two (maximal_high hb)) hs⟩

/-- Conjecture 1.7 fails, even with two c.e. oracles. -/
theorem relativized_counterexample :
    ∃ A B : Set ℕ, REPred (· ∈ A) ∧ A.Low ∧ B.IsCEMaximal ∧ ¬ A.oracle ≤ᵀ B.oracle ∧
      ¬ ∃ S : Set ℕ, IsPi A 1 (· ∈ S) ∧ ImmuneIn B S := by
  obtain ⟨B, hb, hn, hs⟩ := separation_for_low TauCeti.low_lowSimpleSet
    TauCeti.simple_lowSimpleSet.not_computablePred
  exact ⟨TauCeti.lowSimpleSet, B, TauCeti.rePred_mem_lowSimpleSet,
    TauCeti.low_lowSimpleSet, hb, hn, fun ⟨S, hp, hi⟩ ↦ hs S hp hi⟩

end Pi01Tour
