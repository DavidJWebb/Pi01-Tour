import Pi01Tour.Randomness
import ClassicalComputabilityTheory.Theorems.SuperlowBasis

/-! # A superlow random immune degree (Tour §9) -/

open Computability

namespace Pi01Tour

/-- Definition 9.4, using the finite query-list presentation of tt reducibility. -/
def Superlow (A : Set ℕ) : Prop := TruthTableReducible A.jump (∅ : Set ℕ).jump

/-- The Superlow Basis Theorem in the form used here. The complement of
each component of a uniformly c.e. open sequence is effectively closed. -/
def SuperlowBasis : Prop :=
  ∀ V : ℕ → Set (ℕ → Bool), IsUniformCEOpenSeq V → ∀ n, (V n)ᶜ.Nonempty →
    ∃ R : Set ℕ, R.memBool ∉ V n ∧ Superlow R

/-- Specialize the class form of the basis theorem to the presentation
by complements of components of a uniformly c.e. open sequence. -/
theorem superlow_basis : SuperlowBasis := by
  intro V hv n hn
  exact (isEffectivePi01Class_compl_iff.mpr (hv.isREOpen n)).exists_superlow hn

/-- The complement of the component of measure at most 1/2 is a nonempty
effectively closed class of Martin-Löf random reals. -/
theorem universal_component_nonempty : (universalMLTest 1)ᶜ.Nonempty := by
  by_contra h
  have he : universalMLTest 1 = Set.univ := by
    exact Set.eq_univ_of_forall fun x ↦ Classical.byContradiction fun hx ↦ h ⟨x, hx⟩
  have hle := isMartinLofTest_universalMLTest.2 1
  rw [he, fairCoinMeasure_univ, pow_one] at hle
  norm_num at hle

/-- Theorem 9.6. The random witness R and its immune representative
S(R) belong to the same degree. -/
theorem superlow_random_immune :
    ∃ R : Set ℕ, Superlow R ∧ IsMartinLofRandom R.memBool ∧ ImmuneDegree R := by
  obtain ⟨R, hr, hs⟩ := superlow_basis universalMLTest isMartinLofTest_universalMLTest.1
    1 universal_component_nonempty
  have hm : IsMartinLofRandom R.memBool :=
    isMartinLofRandom_iff_not_mem_universalMLTest.mpr fun h ↦ hr (Set.mem_iInter.mp h 1)
  exact ⟨R, hs, hm, immuneDegree_of_schnorr hm.isSchnorrRandom⟩

end Pi01Tour
