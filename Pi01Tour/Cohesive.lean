import Pi01Tour.Search
import PaperLib.Computability.Simple.Hypersimple

/-! # Thinning a cohesive set without changing its degree (Tour §§2.4–2.5) -/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

variable {Z C D : Set ℕ}

/-- Omitting infinitely many elements of a cohesive set precludes any
infinite co-c.e. subset of what remains. -/
theorem immune_of_cohesive_split (hc : Set.IsCohesiveIn Z C) (hs : D ⊆ C)
    (hi : D.Infinite) (hd : (C \ D).Infinite) : ImmuneIn Z D := by
  refine ⟨hi, fun P hp hpi hpd ↦ ?_⟩
  have hpc : IsSigma Z 1 (· ∈ Pᶜ) := isSigma_not_iff.mpr hp
  rcases hc.2 Pᶜ hpc with h | h
  · exact hd (h.subset fun _ hx ↦ ⟨fun hxp ↦ hx.2 (hpd hxp), hx.1⟩)
  · rw [compl_compl] at h
    exact hpi (h.subset fun _ hx ↦ ⟨hx, hs (hpd hx)⟩)

/-- The inverse search for an index in an increasing range is bounded by
the element being queried. -/
theorem range_le_oracle {f : ℕ → ℕ} (hm : StrictMono f)
    (hf : ComputableIn {Z.oracle} f) : (Set.range f).oracle ≤ᵀ Z.oracle := by
  have he : IsSigma Z 0 (fun q : ℕ × ℕ ↦ f q.2 = q.1) :=
    isSigma_zero_iff.mpr ⟨fun q ↦ decide (f q.2 = q.1),
      Primrec.eq.decide.computableIn.comp ((hf.comp ComputableIn.snd).pair ComputableIn.fst),
      fun _ ↦ by simp⟩
  apply isSigma_zero_mem_iff_turingReducible.mp
  refine (he.exists_lt Primrec.succ.computableIn).of_eq fun x ↦ ?_
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Nat.lt_succ_of_le (hm.id_le k), rfl⟩

/-- Keep the even-numbered elements of C, starting with its least element. -/
noncomputable def evens (C : Set ℕ) (n : ℕ) := Nat.nth (· ∈ C) (2 * n)

theorem evens_strictMono (hi : C.Infinite) : StrictMono (evens C) :=
  fun _ _ h ↦ Nat.nth_strictMono (p := (· ∈ C)) hi (by omega)

theorem evens_computable (hi : C.Infinite) : ComputableIn {C.oracle} (evens C) :=
  (computableIn_nth_of_turingReducible hi TuringReducible.rfl).comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).computableIn

theorem evens_split (hi : C.Infinite) :
    Set.range (evens C) ⊆ C ∧ (C \ Set.range (evens C)).Infinite := by
  have hm := Nat.nth_strictMono (p := (· ∈ C)) hi
  let odd (n : ℕ) := Nat.nth (· ∈ C) (2 * n + 1)
  have ho : StrictMono odd := fun _ _ h ↦ hm (by omega)
  constructor
  · rintro _ ⟨k, rfl⟩
    exact Nat.nth_mem_of_infinite (p := (· ∈ C)) hi _
  · apply (Set.infinite_range_of_injective ho.injective).mono
    rintro _ ⟨k, rfl⟩
    refine ⟨Nat.nth_mem_of_infinite (p := (· ∈ C)) hi _, ?_⟩
    rintro ⟨j, hj⟩
    have : 2 * j = 2 * k + 1 := hm.injective hj
    omega

/-- There is exactly one element of C strictly between consecutive retained
elements. Its competitors can be eliminated using the enumeration of Cᶜ. -/
private theorem odd_iff (hi : C.Infinite) (n x : ℕ) :
    Nat.nth (· ∈ C) (2 * n + 1) = x ↔
      ∀ y < evens C (n + 1), y ≤ evens C n ∨ y ∉ C ∨ y = x := by
  have hm := Nat.nth_strictMono (p := (· ∈ C)) hi
  unfold evens
  constructor
  · rintro rfl y hy
    by_cases h : y ∈ C
    · obtain ⟨j, rfl⟩ := Nat.subset_range_nth (p := (· ∈ C)) h
      by_cases hj : j ≤ 2 * n
      · exact Or.inl (hm.monotone hj)
      · have := hm.lt_iff_lt.mp hy
        have he : j = 2 * n + 1 := by omega
        exact Or.inr (Or.inr (congrArg _ he))
    · exact Or.inr (Or.inl h)
  · intro h
    exact ((h _ (hm (show 2 * n + 1 < 2 * (n + 1) by omega))).resolve_left
      (not_le.mpr (hm (Nat.lt_succ_self _)))).resolve_left
        (not_not.mpr (Nat.nth_mem_of_infinite (p := (· ∈ C)) hi _))

theorem recover_from_evens (hi : C.Infinite) (hp : IsPi ∅ 1 (· ∈ C)) :
    C.oracle ≤ᵀ (Set.range (evens C)).oracle := by
  let D := Set.range (evens C)
  have hm := evens_strictMono hi
  have hd : D.Infinite := Set.infinite_range_of_injective hm.injective
  have he : ComputableIn {D.oracle} (evens C) := by
    have h := computableIn_nth_of_turingReducible hd TuringReducible.rfl
    rwa [show Nat.nth (· ∈ D) = evens C from hm.nth_mem_range] at h
  have hc : IsSigma D 1 (· ∉ C) := by
    obtain ⟨b, hb, h⟩ := isSigma_one_iff.mp (isSigma_not_iff.mpr hp)
    exact isSigma_one_iff.mpr ⟨b, (computable_of_empty hb).computableIn, h⟩
  have hle : IsSigma D 0 (fun q : (ℕ × ℕ) × ℕ ↦ q.2 ≤ evens C q.1.2) :=
    isSigma_zero_iff.mpr ⟨fun q ↦ decide (q.2 ≤ evens C q.1.2),
      Primrec.nat_le.decide.computableIn.comp (ComputableIn.snd.pair
        (he.comp (ComputableIn.snd.comp ComputableIn.fst))), fun _ ↦ by simp⟩
  have heq : IsSigma D 0 (fun q : (ℕ × ℕ) × ℕ ↦ q.2 = q.1.1) :=
    isSigma_zero_iff.mpr ⟨fun q ↦ decide (q.2 = q.1.1),
      Primrec.eq.decide.computableIn.comp (ComputableIn.snd.pair
        (ComputableIn.fst.comp ComputableIn.fst)), fun _ ↦ by simp⟩
  have ho : IsSigma D 1 (fun q : ℕ × ℕ ↦ Nat.nth (· ∈ C) (2 * q.2 + 1) = q.1) :=
    ((hle.one_of_zero.or ((hc.preimage ComputableIn.snd).or heq.one_of_zero)).forall_lt
      (he.comp (Primrec.succ.computableIn.comp ComputableIn.snd))).of_eq
      fun q ↦ (odd_iff hi q.2 q.1).symm
  have hd' : IsSigma D 1 (· ∈ D) :=
    (isSigma_zero_mem_iff_turingReducible.mpr TuringReducible.rfl).one_of_zero
  apply isDelta_one_mem_iff_turingReducible.mp
  refine isDelta_iff.mpr ⟨(hd'.or ho.exists_nat).of_eq fun x ↦ ?_, isSigma_not_iff.mp hc⟩
  constructor
  · rintro (hx | ⟨j, hj⟩)
    · exact (evens_split hi).1 hx
    · change Nat.nth (· ∈ C) (2 * j + 1) = x at hj
      rw [← hj]
      exact Nat.nth_mem_of_infinite (p := (· ∈ C)) hi _
  · intro hx
    obtain ⟨j, rfl⟩ := Nat.subset_range_nth (p := (· ∈ C)) hx
    rcases (show j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 by omega) with hj | hj
    · exact Or.inl ⟨j / 2, congrArg _ hj.symm⟩
    · exact Or.inr ⟨j / 2, congrArg _ hj.symm⟩

/-- Theorem 2.4. -/
theorem cohesive_subset (hc : Set.IsCohesiveIn ∅ C) :
    ∃ D : Set ℕ, D ⊆ C ∧ D.oracle ≡ᵀ C.oracle ∧ Pi01Immune D := by
  by_cases hp : IsPi ∅ 1 (· ∈ C)
  · obtain ⟨hs, hd⟩ := evens_split hc.1
    have hm := evens_strictMono hc.1
    exact ⟨_, hs, ⟨range_le_oracle hm (evens_computable hc.1), recover_from_evens hc.1 hp⟩,
      immune_of_cohesive_split hc hs (Set.infinite_range_of_injective hm.injective) hd⟩
  · exact ⟨C, Set.Subset.rfl, TuringEquivalent.refl _, (cohesive_immune_iff hc).mpr hp⟩

/-- Corollary 2.5. -/
theorem immuneDegree_of_cohesive (hc : Set.IsCohesiveIn ∅ C) : ImmuneDegree C := by
  obtain ⟨D, _, he, hi⟩ := cohesive_subset hc
  exact ⟨D, he, hi⟩

end Pi01Tour
