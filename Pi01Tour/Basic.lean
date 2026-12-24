import Papers.arxiv_2609_13297.Pi01Immunity
import PaperLib.Computability.Simple.Cohesive
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Immunity and degrees (Tour §§1–2)

The September note separates infinitude from immunity. Throughout the Tour the
two conditions travel together. The first argument of each relative predicate
is the oracle against which immunity is measured.
-/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

/-- Definition 1.3, relative to Z. -/
def ImmuneIn (Z X : Set ℕ) : Prop := X.Infinite ∧ IsPi01ImmuneIn Z X

abbrev Pi01Immune (X : Set ℕ) : Prop := ImmuneIn ∅ X

/-- A computes some Π⁰₁(Z)-immune set, possibly of lower degree. -/
def ComputesImmuneIn (Z A : Set ℕ) : Prop :=
  ∃ X : Set ℕ, X.oracle ≤ᵀ A.oracle ∧ ImmuneIn Z X

/-- The degree of A contains a Π⁰₁(Z)-immune set. -/
def ImmuneDegreeIn (Z A : Set ℕ) : Prop :=
  ∃ X : Set ℕ, X.oracle ≡ᵀ A.oracle ∧ ImmuneIn Z X

abbrev ComputesImmune (A : Set ℕ) : Prop := ComputesImmuneIn ∅ A
abbrev ImmuneDegree (A : Set ℕ) : Prop := ImmuneDegreeIn ∅ A

variable {Z A B X Y : Set ℕ}

theorem ImmuneIn.of_subset (hX : ImmuneIn Z X) (h : Y ⊆ X) (hi : Y.Infinite) :
    ImmuneIn Z Y :=
  ⟨hi, fun S hS hSi hSY ↦ hX.2 S hS hSi (hSY.trans h)⟩

theorem ImmuneIn.not_pi_one (hX : ImmuneIn Z X) : ¬ IsPi Z 1 (· ∈ X) :=
  fun h ↦ hX.2 X h hX.1 Set.Subset.rfl

theorem ImmuneIn.anti_oracle (hX : ImmuneIn Z X) (h : B.oracle ≤ᵀ Z.oracle) :
    ImmuneIn B X :=
  ⟨hX.1, hX.2.anti_oracle h⟩

theorem ComputesImmuneIn.mono (h : ComputesImmuneIn Z A) (hAB : A.oracle ≤ᵀ B.oracle) :
    ComputesImmuneIn Z B := by
  obtain ⟨X, hx, hi⟩ := h
  exact ⟨X, hx.trans hAB, hi⟩

theorem ImmuneDegreeIn.computes (h : ImmuneDegreeIn Z A) : ComputesImmuneIn Z A := by
  obtain ⟨X, hx, hi⟩ := h
  exact ⟨X, hx.1, hi⟩

/-- Lemma 1.2. The prefix set witnesses ordinary immunity in the degree. -/
theorem exists_immune_equiv (hA : ¬ ComputablePred (· ∈ A)) :
    ∃ X : Set ℕ, X.oracle ≡ᵀ A.oracle ∧ X.Immune :=
  ⟨prefixSet A, turingEquivalent_prefixSet A, immune_prefixSet_of_not_computablePred hA⟩

/-- Lemma 1.4. An infinite co-c.e. set of prefixes would put A below 0'. -/
theorem immune_prefixSet_of_not_delta_two (hA : ¬ IsDelta ∅ 2 (· ∈ A)) :
    Pi01Immune (prefixSet A) :=
  ⟨infinite_prefixSet A, fun _ hp hi hs ↦ hA (isDelta_two_of_isPi_one_subset_prefixSet hp hs hi)⟩

theorem immuneDegree_of_not_delta_two (hA : ¬ IsDelta ∅ 2 (· ∈ A)) : ImmuneDegree A :=
  ⟨prefixSet A, turingEquivalent_prefixSet A, immune_prefixSet_of_not_delta_two hA⟩

/-- Lemma 2.3, including its relativization. -/
theorem cohesive_immune_iff (h : Set.IsCohesiveIn Z X) :
    ImmuneIn Z X ↔ ¬ IsPi Z 1 (· ∈ X) :=
  ⟨ImmuneIn.not_pi_one, fun hn ↦
    ⟨h.1, fun P hp hi ↦ (h.classImmune_pi_one hn).2 P ⟨hi, hp⟩ hi⟩⟩

end Pi01Tour
