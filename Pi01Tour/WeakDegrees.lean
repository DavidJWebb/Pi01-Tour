import Pi01Tour.WeakCohesion
import Pi01Tour.ComputableSeparation
import Pi01Tour.Dekker

/-!
# The degree observations in Section 3

The even and odd elements of an r-cohesive set cannot both contain
infinite co-c.e. subsets. A computable separator would split the set.
Induction on a finite cover then handles q-cohesiveness.
-/

open scoped Computability
open TauCeti.ArithmeticalHierarchy PaperLib.Computability

namespace Pi01Tour

variable {C D : Set ℕ}

/-- At least one of the two parts of any infinite coinfinite split
of an r-cohesive set is Π⁰₁-immune. -/
theorem RCohesive.immune_split (hc : RCohesive C) (hs : D ⊆ C) (hi : D.Infinite)
    (hd : (C \ D).Infinite) : Pi01Immune D ∨ Pi01Immune (C \ D) := by
  by_contra! h
  obtain ⟨P, hp, hpi, hps⟩ := exists_coce_subset_of_not_immune hi h.1
  obtain ⟨Q, hq, hqi, hqs⟩ := exists_coce_subset_of_not_immune hd h.2
  have hpq : P ⊆ Qᶜ := fun _ hx hy ↦ (hqs hy).2 (hps hx)
  obtain ⟨R, hr, hpr, hrq⟩ := computable_between hp (isSigma_not_iff.mpr hq) hpq
  rcases hc.2 R hr with h | h
  · exact hpi (h.subset (fun _ hx ↦ ⟨hpr hx, hs (hps hx)⟩))
  · exact hqi (h.subset (fun _ hx ↦ ⟨fun hy ↦ hrq hy hx, (hqs hx).1⟩))

theorem immuneDegree_of_rCohesive (hc : RCohesive C) : ImmuneDegree C := by
  have hm := evens_strictMono hc.1
  have he := range_le_oracle hm (evens_computable hc.1)
  obtain ⟨hs, hi⟩ := evens_split hc.1
  apply computes_iff_contains.mp
  rcases hc.immune_split hs (Set.infinite_range_of_injective hm.injective) hi with h | h
  · exact ⟨_, he, h⟩
  · refine ⟨_, ?_, h⟩
    exact computablePredIn_singleton_iff_turingReducible_oracle.mp
      ((computablePredIn_singleton_iff_turingReducible_oracle.mpr TuringReducible.rfl).and
        (computablePredIn_singleton_iff_turingReducible_oracle.mpr he).not)

/-- The claim holds for every infinite subset of a finite union of
r-cohesive sets, even when the covering sets cannot be recovered. -/
theorem immuneDegree_of_finite_cover {F : Set (Set ℕ)} (hf : F.Finite)
    (hr : ∀ D ∈ F, RCohesive D) (hi : C.Infinite) (hs : C ⊆ ⋃₀ F) :
    ImmuneDegree C := by
  induction F, hf using Set.Finite.induction_on generalizing C with
  | empty => exact (hi (Set.finite_empty.subset (by simpa using hs))).elim
  | @insert D F _ _ ih =>
    rw [Set.sUnion_insert] at hs
    by_cases hc : RCohesive C
    · exact immuneDegree_of_rCohesive hc
    have split : ∃ R : Set ℕ, ComputablePred (· ∈ R) ∧
        (R ∩ C).Infinite ∧ (Rᶜ ∩ C).Infinite := by
      by_contra h
      apply hc
      refine ⟨hi, fun R hR ↦ ?_⟩
      by_contra! hn
      exact h ⟨R, hR, hn⟩
    obtain ⟨R, hR, hleft, hright⟩ := split
    have step (W : Set ℕ) (hw : ComputablePred (· ∈ W)) (hinf : (W ∩ C).Infinite)
        (hfin : (W ∩ D).Finite) : ImmuneDegree C := by
      have hsub : (W ∩ C) \ (W ∩ D) ⊆ ⋃₀ F :=
        fun _ hx ↦ (hs hx.1.2).resolve_left fun hd ↦ hx.2 ⟨hx.1.1, hd⟩
      have hdeg := ih (fun E he ↦ hr E (Set.mem_insert_of_mem _ he))
        (hinf.sdiff hfin) hsub
      apply hdeg.mono
      exact computablePredIn_singleton_iff_turingReducible_oracle.mp
        ((hw.computablePredIn.and (computablePredIn_singleton_iff_turingReducible_oracle.mpr
          TuringReducible.rfl)).and hfin.computablePred_mem.not.computablePredIn)
    rcases (hr D (Set.mem_insert _ _)).2 R hR with h | h
    · exact step R hR hleft h
    · exact step Rᶜ hR.not hright h

theorem immuneDegree_of_qCohesive (hc : QCohesive C) : ImmuneDegree C := by
  obtain ⟨F, hf, ⟨D, hd⟩, he, rfl⟩ := hc
  exact immuneDegree_of_finite_cover hf (fun E hE ↦ ⟨(he E hE).1, fun W hw ↦
    (he E hE).2 W (isSigma_one_empty_iff_rePred.mpr hw.to_re)⟩)
    ((he D hd).1.mono (Set.subset_sUnion_of_mem hd)) Set.Subset.rfl

end Pi01Tour
