import Pi01Tour.Basic
import ClassicalComputabilityTheory.Theorems.LachlanMajorSubset

/-! # Major subsets (Tour §3 and Theorem 8.2) -/

open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

/-- Definition 3.3. The first argument is the smaller set. -/
abbrev MajorSubset (B A : Set ℕ) : Prop := B.IsMajorSubset A

/-- The statement of Lemma 3.4 in the notation of the Tour. -/
def MajorSubsetTheorem : Prop :=
  ∀ A : Set ℕ, REPred (· ∈ A) → ¬ ComputablePred (· ∈ A) → ∃ B, MajorSubset B A

/-- Lemma 3.4 (Lachlan). -/
theorem major_subset : MajorSubsetTheorem := fun _ ↦ Set.exists_majorSubset

variable {A B P : Set ℕ}

theorem MajorSubset.immune (h : MajorSubset B A) : Pi01Immune (A \ B) := by
  refine ⟨h.infinite, fun P hp hi hs ↦ ?_⟩
  have hf : (Aᶜ \ Pᶜ).Finite := by
    apply Set.finite_empty.subset
    intro x hx
    exact (hx.2 fun hxp ↦ hx.1 (hs hxp).1).elim
  have hc := h.cover Pᶜ (isPi_one_empty_mem_iff_rePred_notMem.mp hp) hf
  exact hi (hc.subset fun _ hx ↦ ⟨(hs hx).2, fun hn ↦ hn hx⟩)

/-- Theorem 8.2. The covering condition is equivalent to immunity of the
difference. No existence theorem for major subsets is needed here. -/
theorem difference_immune_iff_major (ha : REPred (· ∈ A)) (hb : REPred (· ∈ B))
    (hs : B ⊆ A) : Pi01Immune (A \ B) ↔ MajorSubset B A := by
  refine ⟨fun h ↦ ⟨hb, ha, hs, h.1, ?_⟩, MajorSubset.immune⟩
  intro W hw hf
  by_contra hi
  have hp : IsPi ∅ 1 (· ∈ Bᶜ \ W) :=
    (isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr hb)).and
      (isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr hw))
  apply h.2 _ (hp.diff_finite hf) (Set.Infinite.sdiff hi hf)
  intro x hx
  exact ⟨Classical.byContradiction fun hn ↦ hx.2 ⟨hn, hx.1.2⟩, hx.1.1⟩

/-- The interface for finite unions permits finite pieces, which have no
infinite co-c.e. subsets but do not meet Definition 1.3. -/
theorem difference_iff_finite_or_major (ha : REPred (· ∈ A)) (hb : REPred (· ∈ B))
    (hs : B ⊆ A) : IsPi01Immune (A \ B) ↔ (A \ B).Finite ∨ MajorSubset B A := by
  constructor
  · intro h
    by_cases hf : (A \ B).Finite
    · exact Or.inl hf
    · exact Or.inr ((difference_immune_iff_major ha hb hs).mp ⟨hf, h⟩)
  · exact fun h ↦ h.elim IsPi01Immune.of_finite (fun hm ↦ hm.immune.2)

/-- Split a co-c.e. candidate at the boundary B. If the part outside B
is finite, removing that finite part leaves a co-c.e. candidate inside Y. -/
theorem split_difference {Y : Set ℕ} (hb : REPred (· ∈ B)) (hy : Y ⊆ B) :
    IsPi01Immune ((A \ B) ∪ Y) ↔ IsPi01Immune (A \ B) ∧ IsPi01Immune Y := by
  refine ⟨fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩, ?_⟩
  rintro ⟨hleft, hright⟩ P hp hi hs
  have hl : IsPi ∅ 1 (· ∈ P \ B) :=
    hp.and (isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr hb))
  have hf : (P \ B).Finite := by
    by_contra hinf
    apply hleft _ hl hinf
    exact fun _ hx ↦ (hs hx.1).resolve_right (fun h ↦ hx.2 (hy h))
  apply hright _ (hp.diff_finite hf) (hi.sdiff hf)
  exact fun _ hx ↦ (hs hx.1).resolve_left (fun h ↦ hx.2 ⟨hx.1, h.2⟩)

end Pi01Tour
