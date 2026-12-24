import Pi01Tour.CEDegrees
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

theorem DegreeDominant.computesImmune (ha : DegreeDominant A) : ComputesImmune A := by
  by_cases hh : HighAt 1 A
  · exact (immuneDegree_of_high hh).computes
  obtain ⟨h, hc, hs, hdom⟩ := ha
  have hnd : ¬ Dominant h := fun hd ↦ hh (high_iff_dominant.mpr ⟨h, hc, hd⟩)
  obtain ⟨g, hg', hi⟩ := escapes_of_not_dominantIn (dominantIn_empty_iff.mp.mt hnd)
  have hg := computable_of_empty hg'
  let B := h '' {n | h n ≤ g n}
  have hbi : B.Infinite := hi.image hs.injective.injOn
  refine ⟨selectedPrefixes A B, (selectedPrefixes_equiv (lengths_le hc hs hg) hbi).1,
    infinite_selectedPrefixes A hbi, fun P hp hpi hsub ↦ ?_⟩
  have hsp := hsub.trans (selectedPrefixes_subset A B)
  obtain ⟨a, ha⟩ := exists_fast_approx hp hsp hpi
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdom a g hg)
  obtain ⟨m, hm, hlt⟩ := (infinite_lengths hsp hpi).exists_gt (h N)
  have hmb : m ∈ B := lengths_selectedPrefixes A B ▸ Set.image_mono hsub hm
  obtain ⟨n, hn, rfl⟩ := hmb
  exact (hN n (hs.lt_iff_lt.mp hlt).le).not_ge ((ha _ hm).trans hn)

/-- Theorem 11.2. This also holds for arbitrary reals by Lemma 1.4. -/
theorem computesImmune_iff_degreeDominant : ComputesImmune A ↔ DegreeDominant A :=
  ⟨degreeDominant_of_computesImmune, DegreeDominant.computesImmune⟩

end Pi01Tour
