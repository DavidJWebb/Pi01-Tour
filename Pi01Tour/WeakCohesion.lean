import Pi01Tour.Cohesive
import Pi01Tour.Major
import Pi01Tour.Lowness

/-! # The r- and q-cohesive counterexamples (Tour §3) -/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

def RCohesive (C : Set ℕ) : Prop :=
  C.Infinite ∧ ∀ W : Set ℕ, ComputablePred (· ∈ W) →
    (W ∩ C).Finite ∨ (Wᶜ ∩ C).Finite

def QCohesive (C : Set ℕ) : Prop :=
  ∃ F : Set (Set ℕ), F.Finite ∧ F.Nonempty ∧
    (∀ D ∈ F, Set.IsCohesiveIn ∅ D) ∧ C = ⋃₀ F

variable {M B C D : Set ℕ}

theorem cohesive_compl_maximal (hm : M.IsCEMaximal) : Set.IsCohesiveIn ∅ Mᶜ := by
  refine ⟨hm.infinite_compl, fun W hw ↦ ?_⟩
  have hu : REPred (· ∈ M ∪ W) := isSigma_one_empty_iff_rePred.mp
    ((isSigma_one_empty_iff_rePred.mpr hm.rePred).or hw)
  rcases hm.finite_sdiff_or_finite_compl hu Set.subset_union_left with hf | hf
  · exact Or.inl (hf.subset fun _ hx ↦ ⟨Or.inr hx.1, hx.2⟩)
  · exact Or.inr (hf.subset fun _ hx h ↦ h.elim hx.2 hx.1)

/-- All infinite sets between these complements inherit r-cohesiveness. -/
theorem rCohesive_between (hm : M.IsCEMaximal) (hb : MajorSubset B M)
    (hlo : Mᶜ ⊆ C) (hhi : C ⊆ Bᶜ) : RCohesive C := by
  refine ⟨hm.infinite_compl.mono hlo, fun W hw ↦ ?_⟩
  rcases (cohesive_compl_maximal hm).2 W (isSigma_one_empty_iff_rePred.mpr hw.to_re)
    with h | h
  · have hfin : (Mᶜ \ Wᶜ).Finite := h.subset (by grind)
    exact Or.inl ((hb.cover Wᶜ hw.not.to_re hfin).subset (by grind))
  · have hfin : (Mᶜ \ W).Finite := h.subset (by grind)
    exact Or.inr ((hb.cover W hw.to_re hfin).subset (by grind))

/-- A c.e. predicate is decidable in the jump, also for paired inputs. -/
private theorem decidable_in_jump {α : Type} [Primcodable α] {p : α → Prop}
    (hp : REPred p) : IsSigma (∅ : Set ℕ).jump 0 p := by
  have h := isSigma_one_empty_iff_rePred.mpr hp
  apply isDelta_two_iff_isSigma_zero_jump.mp
  exact isDelta_iff.mpr ⟨h.of_le (by decide), isPi_succ_iff.mpr
    ⟨_, h.preimage ComputableIn.fst, fun _ ↦ ⟨fun hx _ ↦ hx, fun hh ↦ hh 0⟩⟩⟩

private theorem compl_decidable_in_jump (h : REPred (· ∈ M)) :
    IsSigma (∅ : Set ℕ).jump 0 (· ∈ Mᶜ) :=
  isPi_zero_iff.mp (isPi_not_iff.mpr (decidable_in_jump h))

/-- Add the e-th element of the gap just when it lies in Wₑ. -/
private def diagonal (M : Set ℕ) (f : ℕ → ℕ) : Set ℕ :=
  {x | x ∉ M ∨ ∃ e < x + 1, f e = x ∧ x ∈ ceSet e}

private theorem delta_two_diagonal {f : ℕ → ℕ} (hm : REPred (· ∈ M))
    (hf : ComputableIn {(∅ : Set ℕ).jump.oracle} f) :
    IsDelta ∅ 2 (· ∈ diagonal M f) := by
  have hW : REPred (fun q : ℕ × ℕ ↦ q.1 ∈ ceSet q.2) :=
    (Nat.Partrec.Code.eval_part.comp
      ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp Computable.snd) Computable.fst).dom_re
  have he : IsSigma (∅ : Set ℕ).jump 0 (fun q : ℕ × ℕ ↦ f q.2 = q.1) :=
    isSigma_zero_iff.mpr ⟨fun q ↦ decide (f q.2 = q.1),
      Primrec.eq.decide.computableIn.comp ((hf.comp ComputableIn.snd).pair ComputableIn.fst),
      fun _ ↦ by simp⟩
  exact isDelta_two_iff_isSigma_zero_jump.mpr ((compl_decidable_in_jump hm).or
    ((he.and (decidable_in_jump hW)).exists_lt Primrec.succ.computableIn))

private theorem diagonal_not_pi {f : ℕ → ℕ} (hf : StrictMono f) (hs : ∀ i, f i ∈ M) :
    ¬ IsPi ∅ 1 (· ∈ diagonal M f) := by
  intro hp
  have hc : REPred (· ∈ (diagonal M f)ᶜ) := isPi_one_empty_mem_iff_rePred_notMem.mp hp
  obtain ⟨e, he⟩ := rePred_iff_exists_ceSet.mp hc
  have hiff : f e ∈ diagonal M f ↔ f e ∈ ceSet e := by
    constructor
    · rintro (hn | ⟨j, _, heq, hj⟩)
      · exact (hn (hs e)).elim
      · rwa [hf.injective heq] at hj
    · exact fun h ↦ Or.inr ⟨e, Nat.lt_succ_of_le (hf.id_le e), rfl, h⟩
  rw [← he, Set.mem_compl_iff] at hiff
  exact iff_not_self hiff

/-- Theorem 3.5. Lachlan's major subset theorem is the only external hypothesis. -/
theorem exists_rCohesive (lachlan : MajorSubsetTheorem) :
    ∃ R : Set ℕ, IsDelta ∅ 2 (· ∈ R) ∧ RCohesive R ∧ ¬ IsPi ∅ 1 (· ∈ R) ∧ ¬ Pi01Immune R := by
  obtain ⟨M, _, hm, _, _⟩ := maximal_minimal_pair
  obtain ⟨B, hb⟩ := lachlan M hm.rePred hm.not_computablePred
  let f := Nat.nth (· ∈ M \ B)
  have hf : StrictMono f := Nat.nth_strictMono (p := (· ∈ M \ B)) hb.infinite
  have hs (i : ℕ) : f i ∈ M \ B := Nat.nth_mem_of_infinite (p := (· ∈ M \ B)) hb.infinite i
  have hg : (M \ B).oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
    isSigma_zero_mem_iff_turingReducible.mp
      ((decidable_in_jump hm.rePred).and (compl_decidable_in_jump hb.ceSmall))
  have hlo : Mᶜ ⊆ diagonal M f := fun _ hx ↦ Or.inl hx
  have hhi : diagonal M f ⊆ Bᶜ := by
    rintro x (hn | ⟨i, _, rfl, _⟩)
    · exact fun hx ↦ hn (hb.sub hx)
    · exact (hs i).2
  exact ⟨_, delta_two_diagonal hm.rePred (computableIn_nth_of_turingReducible hb.infinite hg),
    rCohesive_between hm hb hlo hhi, diagonal_not_pi hf (fun i ↦ (hs i).1),
    fun hi ↦ hi.2 Mᶜ (isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr hm.rePred))
      hm.infinite_compl hlo⟩

theorem cohesive_image (hc : Set.IsCohesiveIn ∅ C) {f : ℕ → ℕ}
    (hf : Computable f) (hi : Function.Injective f) : Set.IsCohesiveIn ∅ (f '' C) := by
  refine ⟨hc.1.image hi.injOn, fun W hw ↦ ?_⟩
  rcases hc.2 (f ⁻¹' W) (hw.preimage hf.computableIn) with h | h
  · left
    rw [← Set.image_preimage_inter]
    exact h.image f
  · right
    rw [← Set.image_preimage_inter]
    exact h.image f

private theorem qCohesive_join (hc : Set.IsCohesiveIn ∅ C) (hd : Set.IsCohesiveIn ∅ D) :
    QCohesive (C.join D) := by
  let X := (fun x ↦ 2 * x) '' C
  let Y := (fun x ↦ 2 * x + 1) '' D
  have hx : Set.IsCohesiveIn ∅ X := cohesive_image hc Primrec.nat_double.to_comp
    (fun _ _ h ↦ by omega)
  have hy : Set.IsCohesiveIn ∅ Y :=
    cohesive_image hd (Primrec.succ.comp Primrec.nat_double).to_comp (fun _ _ h ↦ by omega)
  refine ⟨{X, Y}, Set.finite_singleton Y |>.insert X, ⟨X, by simp⟩, ?_, ?_⟩
  · intro U hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hx
    · rw [Set.mem_singleton_iff.mp hu]
      exact hy
  · simp [Set.join, X, Y]

/-- Theorem 3.6. No major subset is needed for the q-cohesive example. -/
theorem exists_qCohesive :
    ∃ Q : Set ℕ, IsDelta ∅ 2 (· ∈ Q) ∧ QCohesive Q ∧ ¬ IsPi ∅ 1 (· ∈ Q) ∧ ¬ Pi01Immune Q := by
  obtain ⟨M, _, hm, _, _⟩ := maximal_minimal_pair
  have hc := cohesive_compl_maximal hm
  obtain ⟨D, hs, he, hd⟩ := cohesive_subset hc
  have hdc : Set.IsCohesiveIn ∅ D := by
    refine ⟨hd.1, fun W hw ↦ ?_⟩
    exact (hc.2 W hw).imp (fun h ↦ h.subset (Set.inter_subset_inter Set.Subset.rfl hs))
      (fun h ↦ h.subset (Set.inter_subset_inter Set.Subset.rfl hs))
  have hmk := isSigma_zero_mem_iff_turingReducible.mp (compl_decidable_in_jump hm.rePred)
  refine ⟨Mᶜ.join D, isDelta_two_mem_iff_turingReducible_jump.mpr
    (Set.join_turingReducible hmk (he.1.trans hmk)), qCohesive_join hc hdc, ?_, ?_⟩
  · intro hp
    apply hd.not_pi_one
    exact (hp.preimage (Primrec.succ.comp Primrec.nat_double).computableIn).of_eq
      fun _ ↦ Set.two_mul_add_one_mem_join
  · intro hi
    have hp : IsPi ∅ 1 (· ∈ Mᶜ) :=
      isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr hm.rePred)
    have hf : Function.Injective (fun x : ℕ ↦ 2 * x) := by
      intro x y h
      change 2 * x = 2 * y at h
      omega
    exact hi.2 _ (hp.image_of_computable_bound Primrec.nat_double.computableIn
      Primrec.succ.computableIn (fun m ↦ by omega)) (hc.1.image hf.injOn) Set.subset_union_left

end Pi01Tour
