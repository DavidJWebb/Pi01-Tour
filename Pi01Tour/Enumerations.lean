import Pi01Tour.WeakTruthTable
import PaperLib.Computability.Simple.Permitting

/-!
# C.e. enumerations and true stages

For the negative half of Corollary 4.6, use the deficiency set of an
injective computable enumeration. At each nondeficient stage n, the
first n deficiency decisions have already stabilized.
-/

open scoped Computability
open Filter Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open TauCeti

namespace Pi01Tour

variable {X : Set ℕ} {f : ℕ → ℕ}

/-- Turn a decidable increasing stage predicate into a binary approximation. -/
theorem enumeration_of_stages {p : ℕ × ℕ → Prop} (hp : IsSigma ∅ 0 p)
    (hm : ∀ x s t, s ≤ t → p (x, s) → p (x, t)) (hlim : ∀ x, x ∈ X ↔ ∃ s, p (x, s)) :
    ∃ a : Approx X, a.IsEnumeration ∧ ∀ s x, a.bits s x = true ↔ p (x, s) := by
  obtain ⟨b, hb, he⟩ := isSigma_zero_iff.mp hp
  have hc : Computable₂ (fun s x ↦ b (x, s)) :=
    (computable_of_empty hb).comp (Computable.snd.pair Computable.fst)
  have hconv : TauCeti.Approximation.Converges (fun s x ↦ b (x, s)) X.memBool := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨s, hs⟩ := (hlim x).mp hx
      filter_upwards [eventually_ge_atTop s] with t ht
      exact ((he _).mpr (hm x s t ht hs)).trans (Set.memBool_eq_true_iff.mpr hx).symm
    · exact Eventually.of_forall (fun s ↦ Bool.eq_iff_iff.mpr
        (iff_of_false (fun h ↦ hx ((hlim x).mpr ⟨s, (he _).mp h⟩))
          (Set.memBool_eq_true_iff.mp.mt hx)))
  exact ⟨⟨_, hc, hconv⟩, fun i s t h ↦ Bool.le_iff_imp.mpr fun hs ↦
    (he _).mpr (hm i s t h ((he _).mp hs)), fun _ _ ↦ he _⟩

/-- Deficiency of i is witnessed as soon as a smaller value is seen later. -/
theorem deficiency_not_immune (hf : Computable f) :
    ¬ Pi01Immune (prefixSet (dekkerDeficiency f)) := by
  let p (q : ℕ × ℕ) := ∃ j < q.2 + 1, q.1 < j ∧ f j < f q.1
  have hp : IsSigma ∅ 0 p := by
    have hi : Computable (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := Computable.fst.comp Computable.fst
    exact ((sigma_zero_lt hi Computable.snd).and
      (sigma_zero_lt (hf.comp Computable.snd) (hf.comp hi))).exists_lt
        (Primrec.succ.computableIn.comp ComputableIn.snd)
  have hm : ∀ x s t, s ≤ t → p (x, s) → p (x, t) := by
    rintro x s t h ⟨j, hj, he⟩
    exact ⟨j, hj.trans_le (Nat.succ_le_succ h), he⟩
  have hlim : ∀ x, x ∈ dekkerDeficiency f ↔ ∃ s, p (x, s) := by
    intro x
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j, Nat.lt_succ_self _, hj⟩,
      fun ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  obtain ⟨a, ha, he⟩ := enumeration_of_stages hp hm hlim
  intro hi
  obtain ⟨N, hN⟩ := eventually_atTop.mp (a.dominant_of_immune_prefixSet hi id Computable.id)
  obtain ⟨n, hn, hn'⟩ := (infinite_compl_dekkerDeficiency f).exists_gt N
  apply (hN n hn'.le).not_ge
  apply a.modulus_le_iff.mpr
  apply ha.settled_of_agree
  intro i hin
  rw [Bool.eq_iff_iff, he, Set.memBool_eq_true_iff]
  constructor
  · exact fun h ↦ (hlim i).mpr ⟨n, h⟩
  · rintro ⟨j, hij, hj⟩
    rcases le_or_gt j n with h | h
    · exact ⟨j, Nat.lt_succ_of_le h, hij, hj⟩
    · exact ⟨n, Nat.lt_succ_self _, hin, (notMem_dekkerDeficiency.mp hn j h).trans_lt hj⟩

/-- The negative half of Corollary 4.6 works in every nonzero c.e. degree. -/
theorem exists_nonimmune_ce_rep (hx : REPred (· ∈ X)) (hi : X.Infinite) :
    ∃ B : Set ℕ, REPred (· ∈ B) ∧ B.oracle ≡ᵀ X.oracle ∧ ¬ Pi01Immune (prefixSet B) := by
  obtain ⟨f, hf, hinj, rfl⟩ := hi.exists_injective_computable_range_eq hx
  exact ⟨dekkerDeficiency f, rePred_mem_dekkerDeficiency hf,
    turingEquivalent_dekkerDeficiency_range hf hinj, deficiency_not_immune hf⟩

end Pi01Tour
