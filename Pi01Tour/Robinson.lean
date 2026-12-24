import Pi01Tour.Dekker
import Pi01Tour.Modulus

/-!
# Robinson-dominance and the Dekker set (Tour Theorem 4.5)

For one direction, a co-c.e. subset of the true prefixes provides a
computable approximation settling quickly at each represented length.
For the other, a computable deadline g defines a co-c.e. set of strings
that remain prefixes from their deadline onward.
-/

open Filter Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

/-- Bits outside the coded string are immaterial. -/
def codeBit (k i : ℕ) := ((ofDyadicNat k)[i]?).getD false

theorem primrec_codeBit : Primrec₂ codeBit :=
  Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_ofDyadicNat.comp Primrec.fst) Primrec.snd)
    (Primrec.const false)

variable {A P : Set ℕ}

theorem mem_prefix_iff {k : ℕ} :
    k ∈ prefixSet A ↔ ∀ i < codeLen k, A.memBool i = codeBit k i := by
  rw [mem_prefixSet, Set.extendsOraclePrefix_iff_memBool]
  unfold codeLen codeBit
  exact forall₂_congr fun i hi ↦ by simp [List.getElem?_eq_getElem hi]

/-! ## Producing an approximation from a co-c.e. subset of S(A) -/

private def admissible (P : Set ℕ) (s i y : ℕ) : Prop :=
  ∀ k < codeBound s, k ∉ P ∨ codeLen k ≤ i ∨ codeBit k i = decide (y = 1)

private theorem sigma_one_admissible (hp : IsPi ∅ 1 (· ∈ P)) :
    IsSigma ∅ 1 (fun q : (ℕ × ℕ) × ℕ ↦ admissible P q.1.1 q.1.2 q.2) := by
  have hi : Computable (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hy : Computable (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ decide (q.1.2 = 1)) :=
    Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 1)
  have hle := sigma_zero_le (primrec_codeLen.to_comp.comp Computable.snd) hi
  have he := sigma_zero_eq (primrec_codeBit.to_comp.comp Computable.snd hi) hy
  exact (((isSigma_not_iff.mpr hp).preimage ComputableIn.snd).or
    (hle.or he).one_of_zero).forall_lt
      (primrec_codeBound.computableIn.comp (ComputableIn.fst.comp ComputableIn.fst))

/-- A bit is admissible once all the finitely many strings that contradict
it have been enumerated out of P. The true bit is always admissible. -/
private theorem exists_admissible (hs : P ⊆ prefixSet A) (s i : ℕ) :
    ∃ y, admissible P s i y := by
  refine ⟨(A.memBool i).toNat, fun k _ ↦ ?_⟩
  by_cases hk : k ∈ P
  · by_cases hi : i < codeLen k
    · right
      right
      rw [← mem_prefix_iff.mp (hs hk) i hi]
      cases A.memBool i <;> rfl
    · exact Or.inr (Or.inl (le_of_not_gt hi))
  · exact Or.inl hk

/-- Every infinite Π⁰₁ subset of S(A) yields one approximation fast at
*all* its lengths. This form is useful again in the degree argument in §11. -/
theorem exists_fast_approx (hp : IsPi ∅ 1 (· ∈ P)) (hs : P ⊆ prefixSet A)
    (hi : P.Infinite) :
    ∃ a : Approx A, ∀ n ∈ codeLen '' P, a.modulus n ≤ n := by
  obtain ⟨f, hf, hf'⟩ := computable_selector (sigma_one_admissible hp)
    (fun q ↦ exists_admissible hs q.1 q.2)
  let b (s i : ℕ) := decide (f (s, i) = 1)
  have hb : Computable₂ b := Primrec.eq.decide.to_comp.comp hf (Computable.const 1)
  have settle : ∀ n ∈ codeLen '' P, ∀ t ≥ n, ∀ i < n, b t i = A.memBool i := by
    rintro _ ⟨k, hk, rfl⟩ t ht i hi'
    have hk' : k < codeBound t :=
      (code_lt_bound k).trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ht))
    have h := hf' (t, i) k hk'
    exact ((h.resolve_left (not_not.mpr hk)).resolve_left hi'.not_ge).symm.trans
      (mem_prefix_iff.mp (hs hk) i hi').symm
  have hc : TauCeti.Approximation.Converges b A.memBool := by
    intro i
    obtain ⟨n, hn, hin⟩ := (infinite_lengths hs hi).exists_gt i
    exact eventually_atTop.mpr ⟨n, fun t ht ↦ settle n hn t ht i hin⟩
  let a : Approx A := ⟨b, hb, hc⟩
  exact ⟨a, fun n hn ↦ a.modulus_le_iff.mpr (settle n hn)⟩

theorem RobinsonDominant.immune_prefixSet (h : RobinsonDominant A) :
    Pi01Immune (prefixSet A) := by
  refine ⟨infinite_prefixSet A, fun P hp hi hs ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_fast_approx hp hs hi
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.2 a id Computable.id)
  obtain ⟨n, hn, hn'⟩ := (infinite_lengths hs hi).exists_gt N
  exact (hN n hn'.le).not_ge (ha n hn)

/-! ## Producing a co-c.e. subset of S(A) from an approximation -/

namespace Approx

variable (a : Approx A) (g : ℕ → ℕ)

/-- The strings that persist from stage g(length) onward. -/
def persistent : Set ℕ :=
  {k | ∀ t, t < g (codeLen k) ∨ ∀ i < codeLen k, a.bits t i = codeBit k i}

theorem pi_one_persistent (hg : Computable g) : IsPi ∅ 1 (· ∈ a.persistent g) := by
  have he : IsSigma ∅ 0 (fun q : (ℕ × ℕ) × ℕ ↦
      a.bits q.1.2 q.2 = codeBit q.1.1 q.2) :=
    sigma_zero_eq (a.effective.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (primrec_codeBit.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hl : Computable (fun q : ℕ × ℕ ↦ codeLen q.1) :=
    primrec_codeLen.to_comp.comp Computable.fst
  exact isPi_succ_iff.mpr ⟨_, (sigma_zero_lt Computable.snd (hg.comp hl)).or
    (he.forall_lt hl.computableIn), fun _ ↦ Iff.rfl⟩

theorem persistent_subset : a.persistent g ⊆ prefixSet A := by
  intro k hk
  apply mem_prefix_iff.mpr
  intro i hi
  obtain ⟨s, hs⟩ := eventually_atTop.mp (a.converges i)
  let t := max s (g (codeLen k))
  exact (hs t (le_max_left _ _)).symm.trans
    (((hk t).resolve_left (not_lt_of_ge (le_max_right _ _))) i hi)

/-- The lengths in this co-c.e. set are precisely the regaining lengths for g. -/
theorem lengths_persistent : codeLen '' a.persistent g = {n | a.modulus n ≤ g n} := by
  ext n
  constructor
  · rintro ⟨k, hk, rfl⟩
    apply a.modulus_le_iff.mpr
    intro t ht i hi
    exact (((hk t).resolve_left ht.not_gt) i hi).trans
      (mem_prefix_iff.mp (a.persistent_subset g hk) i hi).symm
  · intro hn
    refine ⟨prefixCode A n, ?_, codeLen_prefixCode A n⟩
    intro t
    by_cases ht : t < g (codeLen (prefixCode A n))
    · exact Or.inl ht
    right
    intro i hi
    have h := mem_prefix_iff.mp (prefixCode_mem A n) i hi
    rw [codeLen_prefixCode] at hi ht
    exact (a.modulus_le_iff.mp hn t (le_of_not_gt ht) i hi).trans h

theorem dominant_of_immune_prefixSet (h : Pi01Immune (prefixSet A)) : Dominant a.modulus := by
  intro g hg
  have hf : (a.persistent g).Finite := by
    by_contra hi
    exact h.2 _ (a.pi_one_persistent g hg) hi (a.persistent_subset g)
  have hlen := hf.image codeLen
  rw [a.lengths_persistent g] at hlen
  obtain ⟨N, hN⟩ := hlen.bddAbove
  exact eventually_atTop.mpr ⟨N + 1, fun n hn ↦ lt_of_not_ge fun hle ↦
    (Nat.not_succ_le_self N) (hn.trans (hN (show n ∈ {m | a.modulus m ≤ g m} from hle)))⟩

end Approx

/-- Theorem 4.5. -/
theorem robinsonDominant_iff_immune_prefixSet (hA : IsDelta ∅ 2 (· ∈ A)) :
    RobinsonDominant A ↔ Pi01Immune (prefixSet A) :=
  ⟨RobinsonDominant.immune_prefixSet, fun h ↦
    ⟨hA, fun a ↦ a.dominant_of_immune_prefixSet h⟩⟩

end Pi01Tour
