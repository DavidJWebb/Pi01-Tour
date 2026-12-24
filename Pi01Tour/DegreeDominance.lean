import Pi01Tour.CEDegrees
import Pi01Tour.ComputableSeparation
import Pi01Tour.Robinson

/-!
# The degree characterization by moduli (Tour Theorem 11.2)

The same increasing function must work for every approximation. We
obtain it by bounding the use of a single computation of the principal
function, before any approximation has been chosen.
-/

open scoped Computability
open Filter Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

variable {A : Set ℕ} {h g : ℕ → ℕ}

/-- The quantifier over approximations is vacuous outside Δ⁰₂. -/
def DegreeDominant (A : Set ℕ) : Prop :=
  ∃ h : ℕ → ℕ, ComputableIn {A.oracle} h ∧ StrictMono h ∧
    ∀ a : Approx A, Dominant (a.modulus ∘ h)

theorem degreeDominant_of_computesImmune (ha : ComputesImmune A) : DegreeDominant A := by
  obtain ⟨X, hx, hi⟩ := ha
  obtain ⟨r, hr, hu⟩ := exists_useBound (computableIn_nth_of_turingReducible hi.1 hx)
  obtain ⟨h, hc, hs, he⟩ := increasing_bound hr
  refine ⟨h, hc, hs, fun a ↦ ?_⟩
  obtain ⟨b, hb, hm⟩ := hu.approx he a
  apply dominantIn_empty_iff.mp
  apply dominantIn_of_immune_range hi (Nat.nth_strictMono (p := (· ∈ X)) hi.1) _
    hb.computableIn hm
  rintro _ ⟨i, rfl⟩
  exact Nat.nth_mem_of_infinite (p := (· ∈ X)) hi.1 i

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
  obtain ⟨h, hc, hs, hdom⟩ := ha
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

end Pi01Tour
