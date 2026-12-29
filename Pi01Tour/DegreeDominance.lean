import Pi01Tour.EventuallyDifferent
import Pi01Tour.UseDominance
import Pi01Tour.ComputableSeparation
import Pi01Tour.Robinson

/-!
# The degree characterization by moduli (Tour Theorem 11.2)

One A-computable function must work for every approximation. The forward
direction uses the bound from a single computation of the principal
function. In the converse we can enlarge any witness to a strictly
increasing one, since every prefix modulus is nondecreasing.
-/

open scoped Computability
open Filter Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy PaperLib.Approximation

namespace Pi01Tour

variable {A : Set ℕ} {h g : ℕ → ℕ}

/-- The quantifier over approximations is vacuous outside Δ⁰₂. -/
def DegreeDominant (A : Set ℕ) : Prop :=
  ∃ h : ℕ → ℕ, ComputableIn {A.oracle} h ∧ ∀ a : Approx A, Dominant (a.modulus ∘ h)

theorem degreeDominant_of_computesImmune (ha : ComputesImmune A) : DegreeDominant A := by
  obtain ⟨X, hx, hi⟩ := ha
  obtain ⟨h, hc, hu⟩ := exists_useBound (computableIn_nth_of_turingReducible hi.1 hx)
  exact ⟨h, hc, piimdom hi hu⟩

/-- The original formulation of 11.2 with a strictly increasing witness
is equivalent. The same majorant works simultaneously for every a. -/
theorem degreeDominant_iff_strictMono :
    DegreeDominant A ↔ ∃ h : ℕ → ℕ, ComputableIn {A.oracle} h ∧ StrictMono h ∧
      ∀ a : Approx A, Dominant (a.modulus ∘ h) := by
  constructor
  · rintro ⟨r, hr, hd⟩
    obtain ⟨h, hc, hs, he⟩ := increasing_bound hr
    refine ⟨h, hc, hs, fun a g hg ↦ ?_⟩
    filter_upwards [hd a g hg] with n hn
    exact hn.trans_le (a.modulus_mono (he n))
  · rintro ⟨h, hc, _, hd⟩
    exact ⟨h, hc, hd⟩

/-- The set of lengths selected by a computable function escaping h.
A bounded search up to the length suffices to recover the index. -/
private theorem lengths_le (hc : ComputableIn {A.oracle} h) (hs : StrictMono h)
    (hg : Computable g) : (h '' {n | h n ≤ g n}).oracle ≤ᵀ A.oracle := by
  have hp : IsSigma A 0 (fun q : ℕ × ℕ ↦ h q.2 ≤ g q.2 ∧ h q.2 = q.1) :=
    (relative_le (hc.comp ComputableIn.snd) (hg.computableIn.comp ComputableIn.snd)).and
      (relative_eq (hc.comp ComputableIn.snd) ComputableIn.fst)
  apply isSigma_zero_mem_iff_turingReducible.mp
  refine (hp.exists_lt Primrec.succ.computableIn).of_eq fun x ↦ ?_
  constructor
  · rintro ⟨n, _, hn, he⟩
    exact ⟨n, hn, he⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, Nat.lt_succ_of_le (hs.id_le n), hn, rfl⟩

/-- With no immune set below A, an arbitrary infinite A-computable set
of lengths admits one approximation fast on infinitely many of those lengths. -/
theorem exists_fast_approx_on (hn : ¬ ComputesImmune A) {B : Set ℕ}
    (hb : B.oracle ≤ᵀ A.oracle) (hi : B.Infinite) :
    ∃ a : Approx A, {m ∈ B | a.modulus m ≤ m}.Infinite := by
  have hni : ¬ Pi01Immune (selectedPrefixes A B) :=
    fun h ↦ hn ⟨_, (selectedPrefixes_equiv hb hi).1, h⟩
  obtain ⟨P, hp, hpi, hsub⟩ :=
    exists_coce_subset_of_not_immune (infinite_selectedPrefixes A hi) hni
  have hsp := hsub.trans (selectedPrefixes_subset A B)
  obtain ⟨a, ha⟩ := exists_fast_approx hp hsp hpi
  refine ⟨a, (infinite_lengths hsp hpi).mono fun m hm ↦ ⟨?_, ha m hm⟩⟩
  exact lengths_selectedPrefixes A B ▸ Set.image_mono hsub hm

/-- Preserve the intermediate bound h(n) in the reverse proof of 11.2.
Both the approximation and the computable deadline may depend on h. -/
theorem fast_subsequence_of_not_computesImmune (hn : ¬ ComputesImmune A)
    (hc : ComputableIn {A.oracle} h) (hs : StrictMono h) :
    ∃ (a : Approx A) (g : ℕ → ℕ), Computable g ∧
      {n | a.modulus (h n) ≤ h n ∧ h n ≤ g n}.Infinite := by
  have hnd : ¬ Dominant h := fun hd ↦ hn
    (immuneDegree_of_high (high_iff_dominant.mpr ⟨h, hc, hd⟩)).computes
  obtain ⟨g, hg', hi⟩ := escapes_of_not_dominantIn (dominantIn_empty_iff.mp.mt hnd)
  have hg := computable_of_empty hg'
  obtain ⟨a, ha⟩ := exists_fast_approx_on hn (lengths_le hc hs hg) (hi.image hs.injective.injOn)
  refine ⟨a, g, hg, Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  obtain ⟨m, ⟨⟨n, hn', rfl⟩, hm⟩, hlt⟩ := ha.exists_gt (h N)
  exact ⟨n, ⟨hm, hn'⟩, hs.lt_iff_lt.mp hlt⟩

theorem DegreeDominant.not_fast_subsequences (ha : DegreeDominant A) :
    ¬ ∀ h : ℕ → ℕ, ComputableIn {A.oracle} h → StrictMono h →
      ∃ (a : Approx A) (g : ℕ → ℕ), Computable g ∧
        {n | a.modulus (h n) ≤ h n ∧ h n ≤ g n}.Infinite := by
  intro hf
  obtain ⟨h, hc, hs, hdom⟩ := degreeDominant_iff_strictMono.mp ha
  obtain ⟨a, g, hg, hi⟩ := hf h hc hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdom a g hg)
  obtain ⟨n, ⟨hm, hn'⟩, hlt⟩ := hi.exists_gt N
  exact (hN n hlt.le).not_ge (hm.trans hn')

theorem DegreeDominant.computesImmune (ha : DegreeDominant A) : ComputesImmune A := by
  by_contra hn
  exact ha.not_fast_subsequences fun _ ↦ fast_subsequence_of_not_computesImmune hn

/-- Theorem 11.2. This also holds for arbitrary reals by Lemma 1.4. -/
theorem computesImmune_iff_degreeDominant : ComputesImmune A ↔ DegreeDominant A :=
  ⟨degreeDominant_of_computesImmune, DegreeDominant.computesImmune⟩

/-! ## Retaining the intermediate bound for arbitrary functions -/

/-- For unbounded h, enumerate the inputs at which h sets a new record.
Both the indices and the values then increase strictly. -/
private theorem record_indices {h : ℕ → ℕ} (hc : ComputableIn {A.oracle} h)
    (hu : ¬ ∃ k, ∀ n, h n ≤ k) :
    ∃ p : ℕ → ℕ, ComputableIn {A.oracle} p ∧ StrictMono p ∧ StrictMono (h ∘ p) := by
  let R := {n | ∀ i < n, h i < h n}
  have hr : R.oracle ≤ᵀ A.oracle :=
    isSigma_zero_mem_iff_turingReducible.mp
      ((relative_lt (hc.comp ComputableIn.snd) (hc.comp ComputableIn.fst)).forall_lt
        ComputableIn.id)
  have hi : R.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    have hex : ∃ n, partialSups h N < h n := by
      by_contra hn
      exact hu ⟨_, fun n ↦ le_of_not_gt fun hlt ↦ hn ⟨n, hlt⟩⟩
    have hgt := Nat.find_spec hex
    refine ⟨Nat.find hex, fun i hi ↦ (le_of_not_gt (Nat.find_min hex hi)).trans_lt hgt, ?_⟩
    exact lt_of_not_ge fun hn ↦ hgt.not_ge
      ((le_partialSups h _).trans ((partialSups h).monotone hn))
  have hp := Nat.nth_strictMono (p := (· ∈ R)) hi
  exact ⟨_, computableIn_nth_of_turingReducible hi hr, hp, fun i j hij ↦
    Nat.nth_mem_of_infinite (p := (· ∈ R)) hi j _ (hp hij)⟩

/-- For bounded h, start the approximation after the entire relevant
prefix has settled. The shift is a single natural number. -/
private theorem approx_settled_from_start (a : Approx A) (k : ℕ) :
    ∃ b : Approx A, b.modulus k = 0 := by
  obtain ⟨s, hs⟩ := a.exists_settled k
  let b : Approx A := {
    bits := fun t i ↦ a.bits (s + t) i
    effective := a.effective.comp
      (Primrec.nat_add.to_comp.comp (Computable.const s) Computable.fst) Computable.snd
    converges := by
      intro i
      obtain ⟨N, hN⟩ := eventually_atTop.mp (a.converges i)
      exact eventually_atTop.mpr ⟨N, fun t ht ↦ hN _ (ht.trans (Nat.le_add_left t s))⟩ }
  exact ⟨b, Nat.eq_zero_of_le_zero (b.modulus_le_iff.mpr
    fun t _ ↦ hs (s + t) (Nat.le_add_right s t))⟩

/-- The intermediate inequality from the converse of 11.2 survives even
when h has repetitions or decreases. A majorant alone would only give
the weaker inequality a.modulus (h n) ≤ g n. -/
theorem fast_values_of_not_computesImmune (hn : ¬ ComputesImmune A)
    (hc : ComputableIn {A.oracle} h) :
    ∃ (a : Approx A) (g : ℕ → ℕ), Computable g ∧
      {n | a.modulus (h n) ≤ h n ∧ h n ≤ g n}.Infinite := by
  by_cases hb : ∃ k, ∀ n, h n ≤ k
  · obtain ⟨k, hk⟩ := hb
    have hA : IsDelta ∅ 2 (· ∈ A) := by
      by_contra hA
      exact hn (immuneDegree_of_not_delta_two hA).computes
    obtain ⟨a⟩ := delta_two_iff_approx.mp hA
    obtain ⟨b, he⟩ := approx_settled_from_start a k
    exact ⟨b, fun _ ↦ k, Computable.const k, Set.infinite_univ.mono fun n _ ↦
      ⟨(b.modulus_mono (hk n)).trans (he.le.trans (Nat.zero_le _)), hk n⟩⟩
  · obtain ⟨p, hp, hs, hh⟩ := record_indices hc hb
    obtain ⟨a, g, hg, hi⟩ := fast_subsequence_of_not_computesImmune hn (hc.comp hp) hh
    refine ⟨a, partialSups g, computable_partialSups hg,
      (hi.image hs.injective.injOn).mono ?_⟩
    rintro _ ⟨n, ⟨hm, hn⟩, rfl⟩
    exact ⟨hm, hn.trans ((le_partialSups g n).trans ((partialSups g).monotone (hs.id_le n)))⟩

end Pi01Tour
