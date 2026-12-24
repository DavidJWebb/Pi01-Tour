import Pi01Tour.Major
import PaperLib.Computability.TuringDegree.MindChange
import PaperLib.Computability.TuringDegree.CEDegree
import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Enumeration.Range

/-!
# Finite levels of the Ershov hierarchy (Tour §8)

PaperLib supplies the equivalence between bounded mind changes and nested
c.e. differences. Pairing consecutive levels gives the Tour's Aᵢ and Bᵢ.
-/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.Approximation PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

variable {E : ℕ → Set ℕ} {X : Set ℕ} {n : ℕ}

private theorem diff_subset (E : ℕ → Set ℕ) (n : ℕ) : ershovDiff E n ⊆ E 0 := by
  cases n with
  | zero => exact Set.empty_subset _
  | succ n => exact Set.sdiff_subset

private theorem tail_subset (h : Antitone E) (n : ℕ) :
    ershovDiff (fun i ↦ E (i + 2)) n ⊆ E 1 :=
  (diff_subset _ _).trans (h (show 1 ≤ 0 + 2 by decide))

theorem diff_pair (h : Antitone E) (n : ℕ) :
    ershovDiff E (n + 2) = (E 0 \ E 1) ∪ ershovDiff (fun i ↦ E (i + 2)) n := by
  have ht := (tail_subset h n).trans (h (show 0 ≤ 1 by decide))
  change E 0 \ (E 1 \ ershovDiff (fun i ↦ E (i + 2)) n) = _
  grind

private theorem even_diff_iff (h : Antitone E) (hc : ∀ i, REPred (· ∈ E i)) (k : ℕ) :
    IsPi01Immune (ershovDiff E (2 * k)) ↔
      ∀ i < k, (E (2 * i) \ E (2 * i + 1)).Finite ∨ MajorSubset (E (2 * i + 1)) (E (2 * i)) := by
  induction k generalizing E with
  | zero =>
    exact ⟨fun _ i hi ↦ (Nat.not_lt_zero i hi).elim,
      fun _ ↦ IsPi01Immune.of_finite (by simp)⟩
  | succ k ih =>
    have ht : Antitone (fun i ↦ E (i + 2)) := fun _ _ hi ↦ h (Nat.add_le_add_right hi _)
    rw [Nat.mul_succ, diff_pair h, split_difference (hc 1) (tail_subset h _),
      difference_iff_finite_or_major (hc 0) (hc 1) (h (by decide)),
      ih ht (fun i ↦ hc (i + 2))]
    constructor
    · rintro ⟨h0, ht'⟩ (_ | i) hi
      · exact h0
      · simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ht' i (Nat.lt_of_succ_lt_succ hi)
    · intro hall
      refine ⟨hall 0 (Nat.zero_lt_succ k), fun i hi ↦ ?_⟩
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hall (i + 1) (Nat.succ_lt_succ hi)

/-- Theorem 8.3. Each infinite pair of consecutive layers must be major. -/
theorem even_immune_iff (h : Antitone E) (hc : ∀ i, REPred (· ∈ E i)) (k : ℕ)
    (hi : (ershovDiff E (2 * k)).Infinite) :
    Pi01Immune (ershovDiff E (2 * k)) ↔
      ∀ i < k, (E (2 * i) \ E (2 * i + 1)).Finite ∨ MajorSubset (E (2 * i + 1)) (E (2 * i)) :=
  ⟨fun hx ↦ (even_diff_iff h hc k).mp hx.2, fun hall ↦ ⟨hi, (even_diff_iff h hc k).mpr hall⟩⟩

/-- Definition 8.5. -/
def Introreducible (X : Set ℕ) : Prop :=
  X.Infinite ∧ ∀ D : Set ℕ, D ⊆ X → D.Infinite → X.oracle ≤ᵀ D.oracle

/-- Locate a c.e. layer A on which X is infinite and A minus X is c.e.
This avoids passing to the least level at which X is n-c.e. -/
private theorem infinite_layer (n : ℕ) (h : Antitone E) (hc : ∀ i, REPred (· ∈ E i))
    (hi : (ershovDiff E n).Infinite) :
    ∃ A : Set ℕ, A ⊆ E 0 ∧ REPred (· ∈ A) ∧ (A ∩ ershovDiff E n).Infinite ∧
      REPred (· ∈ A \ ershovDiff E n) := by
  induction n using Nat.twoStepInduction generalizing E with
  | zero => exact (hi Set.finite_empty).elim
  | one =>
    rw [ershovDiff_one] at hi ⊢
    refine ⟨E 0, Set.Subset.rfl, hc 0, by simpa, ?_⟩
    rw [Set.sdiff_self]
    exact (Set.finite_empty.computablePred_mem).to_re
  | more n ih _ =>
    let Y := ershovDiff (fun i ↦ E (i + 2)) n
    have hy : Y ⊆ E 1 := tail_subset h n
    rw [diff_pair h] at hi ⊢
    by_cases hf : Y.Finite
    · have he : E 0 \ ((E 0 \ E 1) ∪ Y) = E 1 \ Y := by
        have := h (show 0 ≤ 1 by decide)
        grind
      refine ⟨E 0, Set.Subset.rfl, hc 0, ?_, ?_⟩
      · apply hi.mono
        intro x hx
        exact ⟨hx.elim (fun h' ↦ h'.1)
          (fun h' ↦ h (show 0 ≤ 1 by decide) (hy h')), hx⟩
      · rw [he]
        exact isSigma_one_empty_iff_rePred.mp
          ((isSigma_one_empty_iff_rePred.mpr (hc 1)).diff_finite hf)
    · have ht : Antitone (fun i ↦ E (i + 2)) := fun _ _ hi' ↦ h (Nat.add_le_add_right hi' _)
      obtain ⟨A, ha, hce, hinf, hdiff⟩ := ih ht (fun i ↦ hc (i + 2)) hf
      have hs : A ⊆ E 1 := ha.trans (h (show 1 ≤ 0 + 2 by decide))
      have he : A \ ((E 0 \ E 1) ∪ Y) = A \ Y := by grind
      exact ⟨A, hs.trans (h (show 0 ≤ 1 by decide)), hce,
        hinf.mono (Set.inter_subset_inter Set.Subset.rfl Set.subset_union_right),
        by rw [he]; exact hdiff⟩

/-- Enumerate the selected layer and pull back its c.e. exception set.
Keep the layer A as well as the witnesses from Lemma 8.6, for the
observation following Theorem 8.4. -/
theorem nce_bounds_ce_layer (hx : IsNCE n X) (hi : X.Infinite) :
    ∃ A B D : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ A \ X) ∧ REPred (· ∈ B) ∧
      B.oracle ≤ᵀ X.oracle ∧ D.oracle ≤ᵀ B.oracle ∧ D.Infinite ∧ D ⊆ A ∩ X := by
  obtain ⟨E, h, hc, _, rfl⟩ := isNCE_iff_exists_antitone_rePred_ershovDiff.mp hx
  let X := ershovDiff E n
  obtain ⟨A, _, ha, hai, had⟩ := infinite_layer n h hc hi
  obtain ⟨f, hf, hr⟩ := ha.exists_computable_range
    (hai.nonempty.mono Set.inter_subset_left)
  have hfa (i : ℕ) : f i ∈ A := hr ▸ Set.mem_range_self i
  let B := f ⁻¹' Xᶜ
  have hb : REPred (· ∈ B) := by
    apply isSigma_one_empty_iff_rePred.mp
    exact ((isSigma_one_empty_iff_rePred.mpr had).preimage hf.computableIn).of_eq
      fun i ↦ ⟨And.right, fun hi' ↦ ⟨hfa i, hi'⟩⟩
  have hbx : B.oracle ≤ᵀ X.oracle := by
    apply isDelta_one_mem_iff_turingReducible.mp
    have hx' : IsDelta X 1 (· ∈ X) := isDelta_one_mem_iff_turingReducible.mpr TuringReducible.rfl
    have hneg : IsDelta X 1 (· ∉ X) :=
      isDelta_iff.mpr ⟨isSigma_not_iff.mpr (isDelta_iff.mp hx').2,
        isPi_not_iff.mpr (isDelta_iff.mp hx').1⟩
    exact hneg.preimage hf.computableIn
  have he : f '' Bᶜ = A ∩ X := by
    ext x
    simp [B, ← hr, Set.mem_range, Set.mem_image]
    grind
  have hs : IsSigma B 1 (· ∈ Bᶜ) :=
    isSigma_not_iff.mpr (isDelta_iff.mp
      (isDelta_one_mem_iff_turingReducible.mpr TuringReducible.rfl)).2
  have ht := hs.image hf.computableIn
  rw [he] at ht
  obtain ⟨D, hd, hdi, hdc⟩ := Set.exists_isDelta_one_subset_of_isSigma_one hai ht
  exact ⟨A, B, D, ha, had, hb, hbx, isDelta_one_mem_iff_turingReducible.mp hdc, hdi, hd⟩

/-- Lemma 8.6. -/
theorem nce_bounds_ce (hx : IsNCE n X) (hi : X.Infinite) :
    ∃ B D : Set ℕ, REPred (· ∈ B) ∧ B.oracle ≤ᵀ X.oracle ∧
      D.oracle ≤ᵀ B.oracle ∧ D.Infinite ∧ D ⊆ X := by
  obtain ⟨_, B, D, _, _, hb, hbx, hdb, hdi, hd⟩ := nce_bounds_ce_layer hx hi
  exact ⟨B, D, hb, hbx, hdb, hdi, hd.trans Set.inter_subset_right⟩

/-- Corollary 8.7. -/
theorem introreducible_ce_degree (hx : IsNCE n X) (hr : Introreducible X) :
    (TuringDegree.ofSet X).IsCE := by
  obtain ⟨B, D, hb, hbx, hdb, hi, hs⟩ := nce_bounds_ce hx hr.1
  exact ⟨B, hb, TuringDegree.ofSet_eq_ofSet_iff.mpr ⟨hbx, (hr.2 D hs hi).trans hdb⟩⟩

end Pi01Tour
