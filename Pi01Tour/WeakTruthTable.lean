import Pi01Tour.Simulation
import Pi01Tour.Robinson
import PaperLib.Computability.TuringDegree.WeakTruthTable

/-!
# Weak truth-table preservation (Tour §§4.7–4.9)

PaperLib supplies the reducibility relation. The bound on actual oracle
computations suffices since agreement on the entire use reproduces the
same run.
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

/-- A computable use bound uniform in the approximation to B. -/
theorem approx_of_wtt (hw : WeakTruthTableReducible A B) :
    ∃ h : ℕ → ℕ, Computable h ∧ StrictMono h ∧
      ∀ b : Approx B, ∃ a : Approx A, ∀ n, a.modulus n ≤ b.modulus (h n) := by
  obtain ⟨c, r, hr, hrun⟩ := weakTruthTableReducible_iff_exists_evalHalt.mp hw
  have hu : UseBound B (A.indicator 1) r := by
    refine ⟨c, fun x ↦ ?_⟩
    obtain ⟨d, hd, he, hle⟩ := hrun x
    obtain ⟨k, hk⟩ := PaperLib.Oracle.Single.Code.mem_evalHalt_oracle_iff.mp hd
    exact ⟨k, d, hk, he, hle⟩
  obtain ⟨h, hc, hs, he⟩ := increasing_bound (A := ∅) hr.computableIn
  refine ⟨h, computable_of_empty hc, hs, fun b ↦ ?_⟩
  obtain ⟨v, hv, hm⟩ := hu.approx he b
  let u (s i : ℕ) := decide (v s i = 1)
  have hcomp : Computable₂ u := Primrec.eq.decide.to_comp.comp hv (Computable.const 1)
  have heq (i t : ℕ) (ht : b.modulus (h i) ≤ t) : u t i = A.memBool i := by
    have hvi := hm i t ht
    apply Bool.eq_iff_iff.mpr
    by_cases hi : i ∈ A <;> simp [u, hvi, Set.memBool_eq_true_iff, hi]
  let a : Approx A := ⟨u, hcomp, fun i ↦ eventually_atTop.mpr ⟨_, heq i⟩⟩
  exact ⟨a, fun n ↦ a.modulus_le_iff.mpr fun t ht i hi ↦
    heq i t ((b.modulus_mono (hs.monotone hi.le)).trans ht)⟩

/-- Theorem 4.8. -/
theorem RobinsonDominant.of_wtt (ha : RobinsonDominant A)
    (hw : WeakTruthTableReducible A B) (hb : IsDelta ∅ 2 (· ∈ B)) :
    RobinsonDominant B := by
  obtain ⟨h, hc, hs, he⟩ := approx_of_wtt hw
  refine ⟨hb, fun b ↦ ?_⟩
  obtain ⟨a, hle⟩ := he b
  apply dominant_of_comp b.modulus_mono hc hs
  intro g hg
  filter_upwards [ha.2 a g hg] with n hn
  exact hn.trans_le (hle n)

/-- Corollary 4.9, with no Δ⁰₂ assumption on either oracle. -/
theorem immune_prefixSet_of_wtt (hw : WeakTruthTableReducible A B)
    (hi : Pi01Immune (prefixSet A)) : Pi01Immune (prefixSet B) := by
  by_cases hb : IsDelta ∅ 2 (· ∈ B)
  · have ha := isDelta_two_mem_iff_turingReducible_jump.mpr
      (hw.turingReducible_oracle.trans (isDelta_two_mem_iff_turingReducible_jump.mp hb))
    exact (((robinsonDominant_iff_immune_prefixSet ha).mpr hi).of_wtt hw hb).immune_prefixSet
  · exact immune_prefixSet_of_not_delta_two hb

end Pi01Tour
