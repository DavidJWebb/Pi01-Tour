import Pi01Tour.CEDegrees
import Pi01Tour.ComputableSeparation
import Pi01Tour.Ershov
import Pi01Tour.Representatives

/-!
# Highness at finite Ershov levels (Tour §8)

The infinite subset in Lemma 8.6 inherits immunity. The c.e. degree
provided by that lemma must therefore be high, by Theorem 7.1.
-/

open scoped Computability
open PaperLib.Approximation
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

variable {A X : Set ℕ} {n : ℕ}

def BoundsHighCE (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, REPred (· ∈ B) ∧ B.oracle ≤ᵀ A.oracle ∧ HighAt 1 B

def ComputesNCEImmune (n : ℕ) (A : Set ℕ) : Prop :=
  ∃ X : Set ℕ, X.oracle ≤ᵀ A.oracle ∧ IsNCE n X ∧ Pi01Immune X

theorem bounds_high_ce_of_nce (hx : IsNCE n X) (hi : Pi01Immune X) : BoundsHighCE X := by
  obtain ⟨B, D, hb, hbx, hdb, hdi, hs⟩ := nce_bounds_ce hx hi.1
  exact ⟨B, hb, hbx, (computesImmune_iff_high_of_ce hb).mp ⟨D, hdb, hi.of_subset hs hdi⟩⟩

/-- Theorem 8.4. -/
theorem high_of_nce_immune (hx : IsNCE n X) (hi : Pi01Immune X) : HighAt 1 X := by
  obtain ⟨B, _, hbx, hh⟩ := bounds_high_ce_of_nce hx hi
  exact hh.trans (Set.turingReducible_jump_jump hbx)

/-- Observation after Theorem 8.4. The co-c.e. subset can be cut
out of X by a computable set. Interpolate between a co-c.e. subset
of D and the c.e. layer A that contains D. -/
theorem computable_cut_of_nonhigh_nce (hx : IsNCE n X) (hi : X.Infinite)
    (hn : ¬ HighAt 1 X) :
    ∃ R : Set ℕ, ComputablePred (· ∈ R) ∧ (X ∩ R).Infinite ∧ IsPi ∅ 1 (· ∈ X ∩ R) := by
  obtain ⟨A, B, D, ha, had, hb, hbx, hdb, hdi, hd⟩ := nce_bounds_ce_layer hx hi
  have hn' : ¬ Pi01Immune D := fun h ↦ hn
    (((computesImmune_iff_high_of_ce hb).mp ⟨D, hdb, h⟩).trans
      (Set.turingReducible_jump_jump hbx))
  obtain ⟨P, hp, hpi, hs⟩ := exists_coce_subset_of_not_immune hdi hn'
  obtain ⟨R, hr, hpr, hra⟩ := computable_between hp (isSigma_one_empty_iff_rePred.mpr ha)
    (hs.trans (hd.trans Set.inter_subset_left))
  refine ⟨R, hr, hpi.mono (fun _ h ↦ ⟨(hd (hs h)).2, hpr h⟩), ?_⟩
  have he : X ∩ R = (A \ X)ᶜ ∩ R := by grind
  rw [he]
  exact (isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr had)).and
    (isPi_one_empty_mem_iff_rePred_notMem.mpr hr.not.to_re)

/-- Theorem 8.8, (3) → (1). -/
theorem bounds_high_ce_of_computes_nce (h : ∃ n, ComputesNCEImmune n A) :
    BoundsHighCE A := by
  obtain ⟨_, X, hxa, hx, hi⟩ := h
  obtain ⟨B, hb, hbx, hh⟩ := bounds_high_ce_of_nce hx hi
  exact ⟨B, hb, hbx.trans hxa, hh⟩

/-- Theorem 8.8, (2) → (3). -/
theorem computes_nce_of_two (h : ComputesNCEImmune 2 A) :
    ∃ n, ComputesNCEImmune n A := ⟨2, h⟩

/-- First enumerate a string when all its ones have been confirmed.
Remove it if a zero is ever contradicted. -/
theorem two_ce_prefixSet (hx : REPred (· ∈ X)) : IsNCE 2 (prefixSet X) := by
  let U := {k | ∀ i < codeLen k, codeBit k i = false ∨ i ∈ X}
  let V := {k | ∃ i < codeLen k, codeBit k i = false ∧ i ∈ X}
  have hzero : IsSigma ∅ 1 (fun q : ℕ × ℕ ↦ codeBit q.1 q.2 = false) :=
    (sigma_zero_eq primrec_codeBit.to_comp (Computable.const false)).one_of_zero
  have hmem : IsSigma ∅ 1 (fun q : ℕ × ℕ ↦ q.2 ∈ X) :=
    (isSigma_one_empty_iff_rePred.mpr hx).preimage ComputableIn.snd
  have hu : IsSigma ∅ 1 (· ∈ U) := (hzero.or hmem).forall_lt primrec_codeLen.computableIn
  have hv : IsSigma ∅ 1 (· ∈ V) := (hzero.and hmem).exists_lt primrec_codeLen.computableIn
  refine isNCE_two_iff.mpr ⟨U, V, isSigma_one_empty_iff_rePred.mp hu,
    isSigma_one_empty_iff_rePred.mp hv, ?_⟩
  ext k
  rw [mem_prefix_iff]
  constructor
  · intro he
    constructor
    · intro i hi
      rw [← he i hi]
      exact or_iff_not_imp_left.mpr fun h ↦ Set.memBool_eq_true_iff.mp
        (Bool.eq_true_of_not_eq_false h)
    · rintro ⟨i, hi, h0, hm⟩
      exact Bool.noConfusion ((Set.memBool_eq_true_iff.mpr hm).symm.trans
        ((he i hi).trans h0))
  · rintro ⟨hu', hv'⟩ i hi
    apply Bool.eq_iff_iff.mpr
    rw [Set.memBool_eq_true_iff]
    exact ⟨fun hm ↦ Bool.eq_true_of_not_eq_false fun h0 ↦ hv' ⟨i, hi, h0, hm⟩,
      fun h1 ↦ (hu' i hi).resolve_left (by simp [h1])⟩

/-- Theorem 8.8, (1) → (2). -/
theorem BoundsHighCE.computes_two (h : BoundsHighCE A) : ComputesNCEImmune 2 A := by
  obtain ⟨C, hc, hca, hh⟩ := h
  obtain ⟨B, hb, he, hi⟩ := exists_immune_ce_rep hc hh
  exact ⟨prefixSet B, (turingEquivalent_prefixSet B).1.trans (he.1.trans hca),
    two_ce_prefixSet hb, hi⟩

/-- Theorem 8.8. The same lower cone contains a high c.e. degree,
a 2-c.e. immune set, or a finite-level immune set, equivalently. -/
theorem finite_ershov_equivalences (A : Set ℕ) :
    (BoundsHighCE A ↔ ComputesNCEImmune 2 A) ∧
    (ComputesNCEImmune 2 A ↔ ∃ n, ComputesNCEImmune n A) :=
  ⟨⟨BoundsHighCE.computes_two, fun h ↦ bounds_high_ce_of_computes_nce (computes_nce_of_two h)⟩,
    ⟨computes_nce_of_two, fun h ↦ (bounds_high_ce_of_computes_nce h).computes_two⟩⟩

end Pi01Tour
