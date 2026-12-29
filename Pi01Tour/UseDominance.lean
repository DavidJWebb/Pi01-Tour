import Pi01Tour.Simulation
import Pi01Tour.Domination

/-!
# Immunity and domination via the use (Tour §§4, 7 and 11)

View a computable g(n) as a guess for the stage when the oracle has
settled below the use on input n. The simulation searches forward for
a convergent run. From any correct guess onward all such runs agree.
The resulting persistent values form a co-c.e. subset of the immune
set, since we only need to consider indices n ≤ x for a candidate x.
-/

open scoped Computability
open Filter TauCeti.ArithmeticalHierarchy TauCeti.Approximation
open PaperLib.ArithmeticalHierarchy PaperLib.Approximation

namespace Pi01Tour

variable {Z A X : Set ℕ} {b : ℕ → ℕ → ℕ} {g f m h : ℕ → ℕ}

def persistentValues (b : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : Set ℕ :=
  {x | ∃ n < x + 1, ∀ t, t < g n ∨ b t n = x}

theorem pi_one_persistentValues (hb : ComputableIn₂ {Z.oracle} b)
    (hg : ComputableIn {Z.oracle} g) : IsPi Z 1 (· ∈ persistentValues b g) := by
  have h : IsSigma Z 0 (fun q : (ℕ × ℕ) × ℕ ↦
      q.2 < g q.1.2 ∨ b q.2 q.1.2 = q.1.1) :=
    (relative_lt ComputableIn.snd (hg.comp (ComputableIn.snd.comp ComputableIn.fst))).or
      (relative_eq (hb.comp (ComputableIn.snd.pair
        (ComputableIn.snd.comp ComputableIn.fst))) (ComputableIn.fst.comp ComputableIn.fst))
  have hp : IsPi Z 1 (fun q : ℕ × ℕ ↦ ∀ t, t < g q.2 ∨ b t q.2 = q.1) :=
    isPi_succ_iff.mpr ⟨_, h, fun _ ↦ Iff.rfl⟩
  exact hp.exists_lt Primrec.succ.computableIn

theorem persistentValues_subset (hm : IsModulus b f m) (g : ℕ → ℕ) :
    persistentValues b g ⊆ Set.range f := by
  rintro x ⟨n, _, h⟩
  let t := max (g n) (m n)
  exact ⟨n, (hm n t (le_max_right _ _)).symm.trans
    ((h t).resolve_left (not_lt_of_ge (le_max_left _ _)))⟩

/-- A modulus for an increasing enumeration of an immune set dominates
every function computable in the immunity oracle. -/
theorem dominantIn_of_immune_range (hi : ImmuneIn Z X)
    (hf : StrictMono f) (hs : Set.range f ⊆ X) (hb : ComputableIn₂ {Z.oracle} b)
    (hm : IsModulus b f m) : DominantIn Z m := by
  intro g hg
  have hfin : (persistentValues b g).Finite := by
    by_contra h
    exact hi.2 _ (pi_one_persistentValues hb hg) h ((persistentValues_subset hm g).trans hs)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  apply lt_of_not_ge
  intro hle
  have hmem : f n ∈ persistentValues b g :=
    ⟨n, Nat.lt_succ_of_le (hf.id_le n), fun t ↦
      (lt_or_ge t (g n)).imp_right (fun h ↦ hm n t (hle.trans h))⟩
  exact hn.not_ge ((hf.id_le n).trans (hN hmem))

/-- Relative form of the use lemma. Any bound m on the settling stages
of the prefixes suffices, even if neither m nor h is computable in Z. -/
theorem piimdom_relative (hi : ImmuneIn Z X) (hu : UseBound A (Nat.nth (· ∈ X)) h)
    {a : ℕ → ℕ → ℕ} (ha : ComputableIn₂ {Z.oracle} a) (hc : Converges a (A.indicator 1))
    (hm : ∀ n t, m n ≤ t → ∀ i < n, a t i = A.indicator 1 i) :
    DominantIn Z (m ∘ h) := by
  obtain ⟨b, hb, hs⟩ := hu.simulate ha hc
  apply dominantIn_of_immune_range hi (Nat.nth_strictMono (p := (· ∈ X)) hi.1) _ hb
    (hs (m ∘ h) fun n ↦ hm (h n))
  rintro _ ⟨i, rfl⟩
  exact Nat.nth_mem_of_infinite (p := (· ∈ X)) hi.1 i

/-- If the principal function of a Π⁰₁-immune set is computed from A
with use bounded by h, every computable approximation to A has dominant
modulus along h. The bound h need not be computable or increasing. -/
theorem piimdom (hi : Pi01Immune X) (hu : UseBound A (Nat.nth (· ∈ X)) h)
    (a : Approx A) : Dominant (a.modulus ∘ h) := by
  obtain ⟨u, hc, hlim, hs⟩ := a.indicator_approx
  exact dominantIn_empty_iff.mp (piimdom_relative hi hu hc hlim hs)

end Pi01Tour
