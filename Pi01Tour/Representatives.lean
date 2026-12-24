import Pi01Tour.Domination
import Pi01Tour.Enumerations
import PaperLib.Computability.TuringDegree.CEDegree

/-!
# Two representatives in each high c.e. degree (Tour Corollary 4.6)

Approximate a dominant d by b with a modulus computable in the given
c.e. set. Put (e,n) into a new c.e. set if program e on n halts within
some b(s,n) steps. Delay the enumeration until after the output.

The old oracle can decide membership by checking the finitely many
guesses through the modulus. For a total program the true d eventually
exceeds its running time, so its output forces a late enumeration.
-/

open scoped Computability
open Encodable Denumerable Filter Nat.Partrec TauCeti.ArithmeticalHierarchy
open TauCeti.Approximation PaperLib.ArithmeticalHierarchy PaperLib.Computability
open Papers.arxiv_2609_13297

namespace Pi01Tour

variable {b : ℕ → ℕ → ℕ} {d m : ℕ → ℕ} {A C : Set ℕ}

namespace Delayed

noncomputable def trial (b : ℕ → ℕ → ℕ) (q : ℕ × ℕ) : Option ℕ :=
  Code.evaln (b q.2 q.1.unpair.2) (ofNat Code q.1.unpair.1) q.1.unpair.2

def domain (b : ℕ → ℕ → ℕ) : Set ℕ := {x | ∃ s, (trial b (x, s)).isSome = true}

theorem trial_computable (hb : Computable₂ b) : Computable (trial b) := by
  have hu : Computable (fun q : ℕ × ℕ ↦ q.1.unpair) := Primrec.unpair.to_comp.comp Computable.fst
  have hn := Computable.snd.comp hu
  exact Code.primrec_evaln.to_comp.comp (((hb.comp Computable.snd hn).pair
    ((Primrec.ofNat Code).to_comp.comp (Computable.fst.comp hu))).pair hn)

theorem decidable_trial (hb : Computable₂ b) :
    IsSigma ∅ 0 (fun q ↦ (trial b q).isSome = true) :=
  isSigma_zero_iff.mpr ⟨_, (Primrec.option_isSome.to_comp.comp
    (trial_computable hb)).computableIn, fun _ ↦ Iff.rfl⟩

theorem ce (hb : Computable₂ b) : REPred (· ∈ domain b) :=
  isSigma_one_empty_iff_rePred.mp (decidable_trial hb).one_of_zero.exists_nat

/-- Checking the stage m(n) itself also accounts for every later trial. -/
theorem le_oracle (hb : Computable₂ b) (hm : ComputableIn {C.oracle} m)
    (hs : IsModulus b d m) : (domain b).oracle ≤ᵀ C.oracle := by
  have hu : ComputableIn {C.oracle} (fun x : ℕ ↦ m x.unpair.2 + 1) :=
    Primrec.succ.computableIn.comp (hm.comp (Primrec.snd.comp Primrec.unpair).computableIn)
  have hp := lift_decision (Set.empty_turingReducible C.oracle) (decidable_trial hb)
  apply isSigma_zero_mem_iff_turingReducible.mp
  refine (hp.exists_lt hu).of_eq fun x ↦ ?_
  constructor
  · rintro ⟨s, _, h⟩
    exact ⟨s, h⟩
  · rintro ⟨s, h⟩
    rcases le_total s (m x.unpair.2) with hl | hl
    · exact ⟨s, Nat.lt_succ_of_le hl, h⟩
    · refine ⟨m x.unpair.2, Nat.lt_succ_self _, ?_⟩
      simpa only [trial, hs _ _ hl, hs _ _ le_rfl] using h

/-- Only announce successes whose stage and output are both below t. -/
def announced (b : ℕ → ℕ → ℕ) (q : ℕ × ℕ) : Prop :=
  ∃ s < q.2, ∃ y < q.2, trial b (q.1, s) = some y

theorem enumeration (hb : Computable₂ b) :
    ∃ a : Approx (domain b), a.IsEnumeration ∧
      ∀ t x, a.bits t x = true ↔ announced b (x, t) := by
  apply enumeration_of_stages
  · have hp : IsSigma ∅ 0 (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        trial b (q.1.1.1, q.1.2) = some q.2) :=
      sigma_zero_eq ((trial_computable hb).comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.comp Computable.fst))) (Primrec.option_some.to_comp.comp Computable.snd)
    exact (hp.exists_lt (ComputableIn.snd.comp ComputableIn.fst)).exists_lt ComputableIn.snd
  · rintro x t u h ⟨s, hs, y, hy, he⟩
    exact ⟨s, hs.trans_le h, y, hy.trans_le h, he⟩
  · intro x
    constructor
    · rintro ⟨s, h⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
      exact ⟨max s y + 1, s, Nat.lt_succ_of_le (le_max_left _ _), y,
        Nat.lt_succ_of_le (le_max_right _ _), hy⟩
    · rintro ⟨_, s, _, y, _, hy⟩
      exact ⟨s, Option.isSome_iff_exists.mpr ⟨y, hy⟩⟩

/-- Every total program admits a computable running time bound. -/
private theorem total_runtime {g : ℕ → ℕ} (hg : Computable g) :
    ∃ (e : Code) (k : ℕ → ℕ), e.eval = (g : ℕ →. ℕ) ∧ Computable k ∧
      ∀ n, Code.evaln (k n) e n = some (g n) := by
  obtain ⟨e, he⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  have hp : IsSigma ∅ 0 (fun q : ℕ × ℕ ↦ Code.evaln q.2 e q.1 = some (g q.1)) :=
    sigma_zero_eq (Code.primrec_evaln.to_comp.comp
      ((Computable.snd.pair (Computable.const e)).pair Computable.fst))
      (Primrec.option_some.to_comp.comp (hg.comp Computable.fst))
  have hx (n : ℕ) : ∃ s, Code.evaln s e n = some (g n) := by
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp (show g n ∈ e.eval n by simp [he])
    exact ⟨s, Option.mem_def.mp hs⟩
  obtain ⟨k, hk, hr⟩ := computable_selector hp.one_of_zero hx
  exact ⟨e, k, he, hk, hr⟩

/-- At length ⟨n,n⟩ + 1, the modulus eventually beats the output
of each fixed total program on n. -/
theorem dominant (hb : Computable₂ b) (hs : IsModulus b d m) (hd : Dominant d) :
    RobinsonDominant (domain b) := by
  obtain ⟨a, ha, hann⟩ := enumeration hb
  apply (robinsonDominant_iff_enumeration a ha).mpr
  let u (n : ℕ) := Nat.pair n n + 1
  have hu : Computable u :=
    Computable.succ.comp (Primrec₂.natPair.to_comp.comp Computable.id Computable.id)
  have hmono : StrictMono u := fun i j hij ↦ Nat.succ_lt_succ
    ((Nat.pair_lt_pair_left i hij).trans (Nat.pair_lt_pair_right j hij))
  apply dominant_of_comp a.modulus_mono hu hmono
  intro g hg
  obtain ⟨e, k, he, hk, hrun⟩ := total_runtime hg
  filter_upwards [hd k hk, eventually_gt_atTop (encode e)] with n hn hen
  let x := Nat.pair (encode e) n
  have hx : x < u n := Nat.lt_succ_of_le (Nat.pair_lt_pair_left n hen).le
  have hmem : x ∈ domain b := by
    have hout := Code.evaln_mono hn.le (Option.mem_def.mpr (hrun n))
    refine ⟨m n, Option.isSome_iff_exists.mpr ⟨g n, ?_⟩⟩
    simpa only [trial, x, Nat.unpair_pair, ofNat_encode, hs n _ le_rfl] using
      Option.mem_def.mp hout
  have hbit : a.bits (a.modulus (u n)) x = true :=
    (a.modulus_le_iff.mp le_rfl _ le_rfl x hx).trans (Set.memBool_eq_true_iff.mpr hmem)
  obtain ⟨s, _, y, hy, htrial⟩ := (hann _ _).mp hbit
  have hout : y ∈ Code.evaln (b s n) e n := by
    simpa only [trial, x, Nat.unpair_pair, ofNat_encode] using Option.mem_def.mpr htrial
  have hy' := Code.evaln_sound hout
  rw [he] at hy'
  exact (show y = g n from Part.mem_some_iff.mp hy') ▸ hy

end Delayed

/-- The positive half of Corollary 4.6. The join recovers the original
degree, preserving immunity of the prefix set by Corollary 4.9. -/
theorem exists_immune_ce_rep (hc : REPred (· ∈ C)) (hh : HighAt 1 C) :
    ∃ B : Set ℕ, REPred (· ∈ B) ∧ B.oracle ≡ᵀ C.oracle ∧ Pi01Immune (prefixSet B) := by
  obtain ⟨d, hd, hdom⟩ := high_iff_dominant.mp hh
  obtain ⟨b, m, hb, hm, hs⟩ := relative_modulus (Set.empty_turingReducible C.oracle)
    (isSigma_one_empty_iff_rePred.mpr hc) hd
  have hbc : Computable₂ b := computable_of_empty hb
  refine ⟨C.turingJoin (Delayed.domain b), Set.rePred_turingJoin hc (Delayed.ce hbc),
    ⟨Set.oracle_turingJoin_turingReducible_iff.mpr
      ⟨TuringReducible.rfl, Delayed.le_oracle hbc hm hs⟩,
      (weakTruthTableReducible_turingJoin_left _ _).turingReducible_oracle⟩, ?_⟩
  exact immune_prefixSet_of_wtt (weakTruthTableReducible_turingJoin_right _ _)
    (Delayed.dominant hbc hs hdom).immune_prefixSet

/-- Corollary 4.6. Both representatives are c.e. -/
theorem robinson_representatives (ha : (TuringDegree.ofSet A).IsCE) (hh : HighAt 1 A) :
    ∃ B D : Set ℕ, REPred (· ∈ B) ∧ REPred (· ∈ D) ∧ B.oracle ≡ᵀ A.oracle ∧
      D.oracle ≡ᵀ A.oracle ∧ Pi01Immune (prefixSet B) ∧ ¬ Pi01Immune (prefixSet D) := by
  obtain ⟨C, hc, he⟩ := ha
  have heq := TuringDegree.ofSet_eq_ofSet_iff.mp he
  have hh' : HighAt 1 C := hh.trans (Set.turingReducible_jump_jump heq.2)
  have hi : C.Infinite := by
    intro hf
    have hce := (Set.turingReducible_empty_iff C).mpr hf.computablePred_mem
    exact (∅ : Set ℕ).jump.not_jump_turingReducible
      (hh'.trans (Set.turingReducible_jump_jump hce))
  obtain ⟨B, hb, hbe, hbi⟩ := exists_immune_ce_rep hc hh'
  obtain ⟨D, hd, hde, hdi⟩ := exists_nonimmune_ce_rep hc hi
  exact ⟨B, D, hb, hd, ⟨hbe.1.trans heq.1, heq.2.trans hbe.2⟩,
    ⟨hde.1.trans heq.1, heq.2.trans hde.2⟩, hbi, hdi⟩

end Pi01Tour
