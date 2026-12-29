import Pi01Tour.Robinson
import PaperLib.Computability.TuringDegree.WeakTruthTable

/-!
# Weak truth-table preservation (Tour §§4.7–4.9)

The use of a weak truth-table reduction for the individual bits can be
enlarged to a computable increasing bound for all the prefix codes.
-/

open scoped Computability
open Filter Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy PaperLib.Approximation PaperLib.Computability

namespace Pi01Tour

variable {A B : Set ℕ} {m h : ℕ → ℕ}

/-- If a nondecreasing function dominates on a computable increasing
sequence of arguments, then it dominates everywhere. -/
theorem dominant_of_comp (hm : Monotone m) (hc : Computable h) (hs : StrictMono h)
    (hd : Dominant (m ∘ h)) : Dominant m := by
  intro g hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hd _ ((computable_partialSups hg).comp (hc.comp Computable.succ)))
  filter_upwards [eventually_ge_atTop (h N)] with k hk
  obtain ⟨n, hn, hl, hr⟩ := hs.tendsto_atTop.exists_le_lt_succ hk
  exact lt_of_le_of_lt ((le_partialSups g k).trans ((partialSups g).monotone hr.le))
    (lt_of_lt_of_le (hN n hn) (hm hl))

/-- A weak truth-table reduction can be given a strictly increasing use bound. -/
theorem useBound_of_wtt (hw : WeakTruthTableReducible A B) :
    ∃ h : ℕ → ℕ, Computable h ∧ StrictMono h ∧ UseBound B (A.indicator 1) h := by
  obtain ⟨c, r, hr, hrun⟩ := weakTruthTableReducible_iff_exists_evalHalt.mp hw
  obtain ⟨h, hc, hs, he⟩ := increasing_bound (A := ∅) hr.computableIn
  refine ⟨h, computable_of_empty hc, hs, c, fun x ↦ ?_⟩
  obtain ⟨d, hd, hout, hle⟩ := hrun x
  obtain ⟨k, hk⟩ := PaperLib.Oracle.Single.Code.mem_evalHalt_oracle_iff.mp hd
  exact ⟨k, d, hk, hout, hle.trans (he x)⟩

/-- Theorem 4.8. -/
theorem RobinsonDominant.of_wtt (ha : RobinsonDominant A)
    (hw : WeakTruthTableReducible A B) (hb : IsDelta ∅ 2 (· ∈ B)) :
    RobinsonDominant B := by
  obtain ⟨h, hc, hs, hu⟩ := useBound_of_wtt hw
  have hp := hu.for_prefixSet (h := h) fun _ _ hi ↦ hs.monotone hi.le
  exact ⟨hb, fun b ↦ dominant_of_comp b.modulus_mono hc hs (piimdom ha.immune_prefixSet hp b)⟩

/-- Corollary 4.9, with no Δ⁰₂ assumption on either oracle. -/
theorem immune_prefixSet_of_wtt (hw : WeakTruthTableReducible A B)
    (hi : Pi01Immune (prefixSet A)) : Pi01Immune (prefixSet B) := by
  by_cases hb : IsDelta ∅ 2 (· ∈ B)
  · have ha := isDelta_two_mem_iff_turingReducible_jump.mpr
      (hw.turingReducible_oracle.trans (isDelta_two_mem_iff_turingReducible_jump.mp hb))
    exact (((robinsonDominant_iff_immune_prefixSet ha).mpr hi).of_wtt hw hb).immune_prefixSet
  · exact immune_prefixSet_of_not_delta_two hb

/-- The stronger comparison of individual moduli in the original proof.
The computable use bound is uniform in the approximation to B. -/
theorem approx_of_wtt (hw : WeakTruthTableReducible A B) :
    ∃ h : ℕ → ℕ, Computable h ∧ StrictMono h ∧
      ∀ b : Approx B, ∃ a : Approx A, ∀ n, a.modulus n ≤ b.modulus (h n) := by
  obtain ⟨h, hc, hs, hu⟩ := useBound_of_wtt hw
  refine ⟨h, hc, hs, fun b ↦ ?_⟩
  obtain ⟨v, hv, hm⟩ := hu.approx (h := h) (fun _ ↦ le_rfl) b
  let u (s i : ℕ) := decide (v s i = 1)
  have hcomp : Computable₂ u := Primrec.eq.decide.to_comp.comp hv (Computable.const 1)
  have heq (i t : ℕ) (ht : b.modulus (h i) ≤ t) : u t i = A.memBool i := by
    have hvi := hm i t ht
    apply Bool.eq_iff_iff.mpr
    by_cases hi : i ∈ A <;> simp [u, hvi, Set.memBool_eq_true_iff, hi]
  let a : Approx A := ⟨u, hcomp, fun i ↦ eventually_atTop.mpr ⟨_, heq i⟩⟩
  exact ⟨a, fun n ↦ a.modulus_le_iff.mpr fun t ht i hi ↦
    heq i t ((b.modulus_mono (hs.monotone hi.le)).trans ht)⟩

end Pi01Tour
