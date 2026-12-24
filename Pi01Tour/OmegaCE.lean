import TauCeti.Computability.Partrec.List
import Pi01Tour.Changes
import Pi01Tour.Modulus
import PaperLib.Logic.ReverseMathematics.TuringIdeal
import PaperLib.Computability.TuringDegree.TruthTableDegree

/-!
# Post's truth-table characterization of ω-c.e. sets (Tour 9.3)

Ask the jump successively whether the count of changes ever exceeds
each threshold below the computable bound. The parity of the answers
recovers the final bit when the approximation starts with zero.
-/

open scoped Computability
open Filter Computability TauCeti.Approximation TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy PaperLib.Approximation

namespace Pi01Tour

variable {A B : Set ℕ} {p : ℕ → ℕ → Bool}

private def parity (l : List Bool) := l.foldl Bool.xor false

private theorem primrec_parity : Primrec parity :=
  Primrec.list_foldl Primrec.id (Primrec.const false)
    (((Primrec.dom_bool₂ Bool.xor).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂)

private theorem parity_threshold (m n : ℕ) :
    parity ((List.range n).map (fun k ↦ decide (k < m))) =
      decide (Odd (min n m)) := by
  induction n with
  | zero => simp [parity, Nat.odd_iff]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    rw [parity, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change Bool.xor (parity _) (decide (n < m)) = _
    rw [ih]
    by_cases h : n < m
    · rw [min_eq_left h.le, min_eq_left h]
      simp only [decide_eq_true h, Bool.xor_true]
      apply Bool.eq_iff_iff.mpr
      simp [Nat.odd_iff]
      omega
    · simp [h, min_eq_right (le_of_not_gt h), min_eq_right (show m ≤ n + 1 by omega)]

theorem bit_eq_iff (u : Bool) (x : ℕ) :
    cond u (1 : ℕ) 0 = A.indicator 1 x ↔ (u = true ↔ x ∈ A) := by
  by_cases h : x ∈ A <;> cases u <;> simp [h]

theorem omegaCE_of_bits {b : ℕ → ℕ} (hp : Computable₂ p) (hb : Computable b)
    (hc : ∀ x, ∀ᶠ s in atTop, p s x = true ↔ x ∈ A)
    (hm : ∀ x, ChangesAtMost (fun s ↦ p s x) (b x)) : IsOmegaCE A :=
  ⟨p, b, hp, hb, fun x ↦ (hc x).mono fun _ he ↦ (bit_eq_iff _ _).mpr he,
    fun x s ↦ ChangesAtMost.count_le (hm x) s⟩

open Classical in
theorem tt_of_omegaCE (ha : IsOmegaCE A) :
    TruthTableReducible A (∅ : Set ℕ).jump := by
  obtain ⟨f, b, hf, hb, h0, hlim, hbound⟩ := isOmegaCE_iff_exists_zero_false.mp ha
  have hmc := computable₂_mindChangesUpTo hf
  have hp : IsSigma ∅ 0 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 < mindChangesUpTo f q.2 q.1.1) :=
    sigma_zero_lt (Computable.snd.comp Computable.fst)
      (hmc.comp Computable.snd (Computable.fst.comp Computable.fst))
  obtain ⟨u, hu, he⟩ := isSigma_one_iff_manyOneReducible_jump.mp hp.one_of_zero.exists_nat
  let q (x : ℕ) := (List.range (b x)).map (fun k ↦ u (x, k))
  have hq : Computable q := Computable.list_map (Primrec.list_range.to_comp.comp hb) hu.to₂
  refine ⟨q, fun _ l ↦ parity l, hq, (primrec_parity.to_comp.comp Computable.snd).to₂, ?_⟩
  intro x
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hlim x)
  have hconv : Converges f A.memBool := fun i ↦ (hlim i).mono fun _ h ↦
    Bool.eq_iff_iff.mpr (((bit_eq_iff _ _).mp h).trans Set.memBool_eq_true_iff.symm)
  obtain ⟨m, hm⟩ := hconv.exists_isModulus
  let t := max S (m x)
  have hmax (s : ℕ) : mindChangesUpTo f s x ≤ mindChangesUpTo f t x := by
    have h := monotone_mindChangesUpTo f x (le_max_left s t)
    dsimp only at h
    rw [PaperLib.Approximation.IsModulus.mindChangesUpTo_eq_ncard hm (show m x ≤ max s t from
      (le_max_right _ _).trans (le_max_right _ _))] at h
    rwa [PaperLib.Approximation.IsModulus.mindChangesUpTo_eq_ncard hm (show m x ≤ t from le_max_right _ _)]
  have hans (k : ℕ) : (@decide (u (x,k) ∈ (∅ : Set ℕ).jump) (Classical.propDecidable _)) =
      decide (k < mindChangesUpTo f t x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← he]
    exact ⟨fun ⟨s, hs⟩ ↦ hs.trans_le (hmax s), fun h ↦ ⟨t, h⟩⟩
  unfold q
  rw [List.map_map]
  simp only [Function.comp_def, hans, parity_threshold, min_eq_right (hbound x t),
    decide_eq_true_eq]
  exact ((bit_eq_iff _ _).mp (hS t (le_max_left _ _))).symm.trans
    (eq_true_iff_odd_mindChangesUpTo_of_zero_eq_false (h0 x) t)

/-- With a c.e. oracle each entry on the query list changes at most once. -/
private theorem list_changes (h : ∀ x, ChangesAtMost (fun s ↦ p s x) 1) (l : List ℕ) :
    ChangesAtMost (fun s ↦ l.map (p s)) l.length := by
  induction l with
  | nil => exact ChangesAtMost.const []
  | cons x l ih =>
    simpa [Nat.add_comm] using ((h x).pair ih).map (fun z ↦ z.1 :: z.2)

/-- The reverse implication holds for truth tables over any c.e. oracle. -/
theorem omegaCE_of_tt_ce (ht : TruthTableReducible A B) (hb : REPred (· ∈ B)) :
    IsOmegaCE A := by
  classical
  obtain ⟨q, e, hq, he, ht⟩ := ht
  obtain ⟨f, hf, _, hc, hm⟩ := isNCE_one_iff.mpr hb
  let p (s x : ℕ) := e x ((q x).map (f s))
  have hp : Computable₂ p := he.comp Computable.snd
    (Computable.list_map (hq.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
  refine omegaCE_of_bits hp (Primrec.list_length.to_comp.comp hq) (fun x ↦ ?_) (fun x ↦ ?_)
  · filter_upwards [hc.eventually_forall_mem (q x).toFinset] with s hs
    have hl : (q x).map (f s) = (q x).map
        (fun k ↦ @decide (k ∈ B) (Classical.propDecidable _)) := by
      apply List.map_congr_left
      intro i hi
      exact Bool.eq_iff_iff.mpr (((bit_eq_iff _ _).mp
        (hs i (List.mem_toFinset.mpr hi))).trans decide_eq_true_iff.symm)
    unfold p
    rw [hl]
    exact (ht x).symm
  · exact (list_changes (fun x ↦ ChangesAtMost.of_bound hm x) (q x)).map (e x)

/-- Theorem 9.3. -/
theorem omegaCE_iff_tt_jump : IsOmegaCE A ↔ TruthTableReducible A (∅ : Set ℕ).jump :=
  ⟨tt_of_omegaCE, fun h ↦ omegaCE_of_tt_ce h Set.rePred_mem_jump_empty⟩

open PaperLib.Computability in
/-- The same characterization with the total oracle programs of Definition 9.2.
Nerode's theorem identifies them with the finite truth tables used above. -/
theorem omegaCE_iff_total_functional :
    IsOmegaCE A ↔ ∃ Φ, IsTTFunctional Φ ∧ Φ (setToCantor (∅ : Set ℕ).jump) = setToCantor A :=
  omegaCE_iff_tt_jump.trans truthTableReducible_iff_exists_isTTFunctional

end Pi01Tour
