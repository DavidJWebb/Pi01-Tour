import Pi01Tour.EventuallyDifferent
import Pi01Tour.UseDominance
import PaperLib.Computability.TuringDegree.CEDegree

/-!
# The c.e. degrees (Tour §7)

For a c.e. oracle, both a prefix settling bound and a use bound
for the principal function are computable in the oracle. Their
composition is dominant by the relative use lemma.
-/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

variable {Z C A B X : Set ℕ}

theorem high_of_relative_ce (hzc : Z.oracle ≤ᵀ C.oracle) (hc : IsSigma Z 1 (· ∈ C))
    (h : ComputesImmuneIn Z C) : Z.jump.jump.oracle ≤ᵀ C.jump.oracle := by
  obtain ⟨X, hx, hi⟩ := h
  obtain ⟨h, hh, hu⟩ := exists_useBound (computableIn_nth_of_turingReducible hi.1 hx)
  obtain ⟨a, m, ha, hlim, hm, hs⟩ := relative_prefix_modulus hzc hc
  exact high_of_dominantIn hzc (hm.comp hh) (piimdom_relative hi hu ha hlim hs)

/-- Theorem 7.1, relativized. Here C is c.e. in Z and computes Z. -/
theorem relative_ce_iff (hzc : Z.oracle ≤ᵀ C.oracle) (hc : IsSigma Z 1 (· ∈ C)) :
    ComputesImmuneIn Z C ↔ C.jump.oracle ≡ᵀ Z.jump.jump.oracle :=
  ⟨fun h ↦ ⟨Set.turingReducible_jump_jump (ce_le_jump hc),
    high_of_relative_ce hzc hc h⟩, fun h ↦ (immuneDegreeIn_of_high hzc h.2).computes⟩

theorem computesImmune_iff_high_of_ce (hc : REPred (· ∈ C)) :
    ComputesImmune C ↔ HighAt 1 C :=
  ⟨high_of_relative_ce (Set.empty_turingReducible C.oracle)
    (isSigma_one_empty_iff_rePred.mpr hc), fun h ↦ (immuneDegree_of_high h).computes⟩

/-- Theorem 7.1 for an arbitrary representative of a c.e. degree. -/
theorem ce_degree_iff_high (ha : (TuringDegree.ofSet A).IsCE) :
    ImmuneDegree A ↔ HighAt 1 A := by
  obtain ⟨C, hc, he⟩ := ha
  have heq := TuringDegree.ofSet_eq_ofSet_iff.mp he
  refine ⟨fun h ↦ ?_, immuneDegree_of_high⟩
  have hh := (computesImmune_iff_high_of_ce hc).mp (h.computes.mono heq.2)
  exact hh.trans (Set.turingReducible_jump_jump heq.1)

/-- Theorem 1.5 (Turetsky), now a consequence of Theorem 7.1. -/
theorem low_ce_cannot_compute (ha : (TuringDegree.ofSet A).IsCE) (hl : A.Low) :
    ¬ ComputesImmune A := by
  intro h
  have hh := (ce_degree_iff_high ha).mp (computes_iff_contains.mp h)
  exact (∅ : Set ℕ).jump.not_jump_turingReducible (hh.trans hl.1)

/-- The special case C = 0' in the proof of Corollary 7.2. -/
theorem jump_computes_iff_low_two (hb : IsDelta ∅ 2 (· ∈ B)) :
    ComputesImmuneIn B (∅ : Set ℕ).jump ↔ LowAt 2 B := by
  have hk : IsSigma B 1 (· ∈ (∅ : Set ℕ).jump) :=
    lift_enumeration (Set.empty_turingReducible B.oracle) isSigma_one_jump
  have hle := isDelta_two_mem_iff_turingReducible_jump.mp hb
  exact ⟨high_of_relative_ce hle hk, fun h ↦ (immuneDegreeIn_of_high hle h).computes⟩

/-- Corollary 7.2. The conclusion also covers finite X by definition. -/
theorem low_vs_not_low_two (ha : A.Low) (hb : IsDelta ∅ 2 (· ∈ B))
    (hn : ¬ LowAt 2 B) (hx : IsPi A 1 (· ∈ X)) : ¬ ImmuneIn B X :=
  fun hi ↦ hn ((jump_computes_iff_low_two hb).mp
    ⟨X, (coce_le_jump hx).trans ha.1, hi⟩)

end Pi01Tour
