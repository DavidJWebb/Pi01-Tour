import Pi01Tour.Robinson
import PaperLib.Computability.AlgorithmicRandomness.SchnorrRandom

/-!
# Schnorr randomness gives immune Dekker sets (Tour §§4.10–4.12)

Use PaperLib's Schnorr randomness predicate and its Downey–Griffiths
characterization by total Solovay tests. Singleton tests of lengths n + 1
realize exactly the weight-one calculation in the Tour.
-/

open Filter Computability Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

variable {R : Set ℕ}

/-- Every uniformly computable sequence of strings of lengths 1, 2, …
is a total Solovay test when each string is viewed as a singleton list. -/
theorem singleton_test {w : ℕ → List Bool} (hw : Computable w)
    (hl : ∀ n, (w n).length = n + 1) : IsTotalSolovayTest (fun n ↦ [w n]) := by
  have he : (fun n ↦ (fairCoinMeasure (cylinderListSet [w n])).toReal) =
      fun n : ℕ ↦ (1 : ℝ) / 2 / 2 ^ n := by
    funext n
    rw [cylinderListSet_singleton, fairCoinMeasure_wordCylinder, hl,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    simp [pow_succ', div_eq_mul_inv]
  refine ⟨Primrec.list_cons.to_comp.comp hw (Computable.const []), ?_, ?_⟩
  · rw [he]
    exact (hasSum_geometric_two' 1).summable
  · rw [he, (hasSum_geometric_two' 1).tsum_eq]
    simpa using isComputablePoint_cauchyRepReal_rat 1

/-- Lemma 4.11, in the form needed for a particular approximation. -/
theorem dominant_of_schnorr (hr : IsSchnorrRandom R.memBool) (a : Approx R) :
    Dominant a.modulus := by
  intro g hg
  let w (n : ℕ) := (List.range (n + 1)).map (a.bits (g (n + 1)))
  have hw : Computable w :=
    (Primrec.list_range.comp Primrec.succ).to_comp.list_map
      (a.effective.comp ((hg.comp Primrec.succ.to_comp).comp Computable.fst) Computable.snd)
  have hl : ∀ n, (w n).length = n + 1 := by simp [w]
  have havoid := isSchnorrRandom_iff_forall_totalSolovay.mp hr _ (singleton_test hw hl)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp (capturesTotalSolovay_iff.mp.mt havoid))
  refine eventually_atTop.mpr ⟨N + 1, ?_⟩
  rintro (_ | n) hn
  · omega
  apply lt_of_not_ge
  intro hle
  apply hN n (Nat.le_of_succ_le_succ hn)
  rw [cylinderListSet_singleton, mem_wordCylinder_iff_prefixWord]
  refine prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩
  rw [hl] at hi
  simpa [w] using (a.modulus_le_iff.mp hle _ le_rfl i hi).symm

theorem robinsonDominant_of_schnorr (hr : IsSchnorrRandom R.memBool)
    (hd : IsDelta ∅ 2 (· ∈ R)) : RobinsonDominant R :=
  ⟨hd, dominant_of_schnorr hr⟩

/-- Corollary 4.12, with an explicit witness even outside Δ⁰₂. -/
theorem immune_prefixSet_of_schnorr (hr : IsSchnorrRandom R.memBool) :
    Pi01Immune (prefixSet R) := by
  by_cases hd : IsDelta ∅ 2 (· ∈ R)
  · exact (robinsonDominant_of_schnorr hr hd).immune_prefixSet
  · exact immune_prefixSet_of_not_delta_two hd

theorem immuneDegree_of_schnorr (hr : IsSchnorrRandom R.memBool) : ImmuneDegree R :=
  ⟨prefixSet R, turingEquivalent_prefixSet R, immune_prefixSet_of_schnorr hr⟩

end Pi01Tour
