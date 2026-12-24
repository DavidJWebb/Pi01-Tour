import Pi01Tour.Search
import Pi01Tour.EffectiveStages
import TauCeti.Computability.Jump.Low

/-!
# A low 1-generic real immune to a uniform Δ⁰₂ family (Tour 6.6)

First fix the true sequence of proposals. For each finite stage the
approximating construction eventually follows that very sequence, since
only finitely many answers are used on the true path to that stage.
-/

open scoped Computability
open Filter TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

namespace Pi01Tour
namespace Extension

variable {w : ℕ → Tests} {p : Tests} {v : Plan} {D : ℕ → Set ℕ}

def TendsTo (w : ℕ → Tests) (p : Tests) : Prop :=
  ∀ i x, ∀ᶠ s in atTop, w s i x = p i x

theorem TendsTo.active_eq (hw : TendsTo w p) (σ : Str) (i : ℕ) :
    ∀ᶠ s in atTop, active (w s) σ i = active p σ i := by
  have h : ∀ᶠ s in atTop, ∀ x ∈ Finset.range σ.length, w s i x = p i x :=
    (eventually_all_finset _).mpr fun x _ ↦ hw i x
  filter_upwards [h] with s hs
  apply Bool.eq_iff_iff.mpr
  rw [active_iff, active_iff]
  exact forall₂_congr fun x hx ↦ by rw [hs x (Finset.mem_range.mpr hx)]

theorem TendsTo.clash_eq (hw : TendsTo w p) (e : ℕ) (σ τ : Str) :
    ∀ᶠ s in atTop, clash (w s) e σ τ = clash p e σ τ := by
  have h : ∀ᶠ s in atTop, ∀ i ∈ Finset.range (e+1),
      active (w s) σ i = active p σ i ∧
      active (w s) (pad σ τ) i = active p (pad σ τ) i :=
    (eventually_all_finset _).mpr fun i _ ↦ (hw.active_eq σ i).and (hw.active_eq _ i)
  filter_upwards [h] with s hs
  apply Bool.eq_iff_iff.mpr
  rw [clash_iff, clash_iff]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  obtain ⟨hl, hr⟩ := hs i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [hl, hr]

def Approaches (v : Plan) : Prop := ∀ e σ, ∀ᶠ s in atTop, propose s e σ = v e σ

theorem TendsTo.step_eq (hw : TendsTo w p) (hv : Approaches v) (e : ℕ) (σ : Str) :
    ∀ᶠ s in atTop, step (w s) (propose s) e σ = step p v e σ := by
  filter_upwards [hv e σ, hw.clash_eq e σ (v e σ)] with s h h'
  simp only [step, h, h']

theorem TendsTo.attempts_eq (hw : TendsTo w p) (hv : Approaches v) (e : ℕ) (σ : Str)
    (n : ℕ) : ∀ᶠ s in atTop, attempts (w s) (propose s) e σ n = attempts p v e σ n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ rfl
  | succ n ih =>
    filter_upwards [ih, hw.step_eq hv e (attempts p v e σ n)] with s hs ht
    change step _ _ _ (attempts (w s) (propose s) e σ n) = _
    rw [hs]
    exact ht

theorem TendsTo.estimate_eq (hw : TendsTo w p) (hv : Approaches v) (n : ℕ) :
    ∀ᶠ s in atTop, estimate w s n = stage p v n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ rfl
  | succ n ih =>
    filter_upwards [ih, hw.attempts_eq hv n (stage p v n) (n+2)] with s hs ht
    change attempts (w s) (propose s) n (estimate w s n) (n+2) = _
    rw [hs]
    exact ht

/-- Keep the computable indexing of the jump requirements for use
in the superlow refinement. -/
theorem realization (hw : TendsTo w p) (hp : ∀ i x, p i x = true ↔ x ∉ D i) :
    ∃ (A : Set ℕ) (j : ℕ → ℕ), OneGeneric A ∧ FamilyImmune D A ∧ Computable j ∧
      ∀ e, ∀ᶠ s in atTop, jumpGuess w j s e = true ↔ e ∈ A.jump := by
  choose v hv using exists_proposal
  have hv' : ∀ e σ, Valid e σ (v e σ) := fun e σ ↦ (hv e σ).1
  have hlim : Approaches v := fun e σ ↦ (hv e σ).2
  obtain ⟨j, hj, he⟩ := jump_indices
  refine ⟨real p v, j, generic_real hv' p, immune_real hv' hp, hj, fun e ↦ ?_⟩
  filter_upwards [hw.estimate_eq hlim (j e + 1)] with s hs
  rw [jumpGuess, hs]
  exact jump_real hv' p he e

theorem low_of_jump_guess {A : Set ℕ} {f : ℕ → ℕ → Bool}
    (hf : Computable₂ f) (hl : ∀ e, ∀ᶠ s in atTop, f s e = true ↔ e ∈ A.jump) : A.Low := by
  apply Set.low_iff_jump_turingReducible.mpr
  apply isDelta_two_mem_iff_turingReducible_jump.mp
  exact isDelta_two_iff_exists_converges_bool.mpr
    ⟨f, A.jump.memBool, hf.computableIn, fun e ↦ (hl e).mono fun _ h ↦
      Bool.eq_iff_iff.mpr (h.trans Set.memBool_eq_true_iff.symm),
      fun _ ↦ Set.memBool_eq_true_iff⟩

end Extension

open Extension

/-- The set of pairs ⟨x,i⟩ with x ∈ Dᵢ, as in Definition 6.5. -/
def familyCode (D : ℕ → Set ℕ) : Set ℕ := {k | k.unpair.1 ∈ D k.unpair.2}

@[simp] theorem pair_mem_familyCode {D : ℕ → Set ℕ} {x i : ℕ} :
    Nat.pair x i ∈ familyCode D ↔ x ∈ D i := by simp [familyCode]

theorem uniformDeltaTwo_iff {D : ℕ → Set ℕ} :
    UniformDeltaTwo D ↔ (familyCode D).oracle ≤ᵀ (∅ : Set ℕ).jump.oracle := by
  rw [← isDelta_two_mem_iff_turingReducible_jump]
  constructor
  · intro h
    exact IsDelta.preimage h (((Primrec.snd.comp Primrec.unpair).pair
      (Primrec.fst.comp Primrec.unpair)).computableIn)
  · intro h
    have hp : Primrec (fun q : ℕ × ℕ ↦ Nat.pair q.2 q.1) :=
      Primrec₂.natPair.comp Primrec.snd Primrec.fst
    simpa only [UniformDeltaTwo, pair_mem_familyCode] using h.preimage hp.computableIn

/-- Theorem 6.6. No effectiveness assumption on which family members
are infinite is needed. -/
theorem low_generic_family {D : ℕ → Set ℕ} (hd : UniformDeltaTwo D) :
    ∃ A : Set ℕ, A.Low ∧ OneGeneric A ∧ FamilyImmune D A := by
  obtain ⟨f, b, hf, hlim, hb⟩ := isDelta_two_iff_exists_converges_bool.mp hd
  let p : Tests := fun i x ↦ !(b (i,x))
  let w : ℕ → Tests := fun s i x ↦ !(f s (i,x))
  have hw : Effective w := (Primrec.dom_bool not).to_comp.comp (computable_of_empty hf)
  have ht : TendsTo w p := fun i x ↦ (hlim (i,x)).mono fun _ h ↦ congrArg not h
  have hp (i x : ℕ) : p i x = true ↔ x ∉ D i := by
    have he : b (i,x) = true ↔ x ∈ D i := hb (i,x)
    simp [p, Bool.eq_false_iff, he]
  obtain ⟨A, j, hg, hi, hj, hl⟩ := realization ht hp
  exact ⟨A, low_of_jump_guess (computable_jumpGuess hw hj) hl, hg, hi⟩

open Papers.arxiv_2609_13297

def UniformPiOne (D : ℕ → Set ℕ) : Prop :=
  IsPi ∅ 1 (fun q : ℕ × ℕ ↦ q.2 ∈ D q.1)

theorem UniformPiOne.delta_two {D : ℕ → Set ℕ} (h : UniformPiOne D) : UniformDeltaTwo D :=
  isDelta_iff.mpr ⟨isSigma_succ_iff.mpr ⟨_, h.preimage ComputableIn.fst,
    fun _ ↦ ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩⟩, h.of_le (by decide)⟩

def coceFamily (i : ℕ) := (ceSet i)ᶜ

theorem uniform_coceFamily : UniformPiOne coceFamily := by
  have h : REPred (fun q : ℕ × ℕ ↦ q.2 ∈ ceSet q.1) :=
    (Nat.Partrec.Code.eval_part.comp
      ((Primrec.ofNat Nat.Partrec.Code).to_comp.comp Computable.fst) Computable.snd).dom_re
  exact isPi_not_iff.mpr (isSigma_one_empty_iff_rePred.mpr h)

theorem pi01Immune_of_family {A : Set ℕ} (h : FamilyImmune coceFamily A) : Pi01Immune A := by
  refine ⟨h.1, fun X hx hi hs ↦ ?_⟩
  have he : REPred (· ∈ Xᶜ) := isPi_one_empty_mem_iff_rePred_notMem.mp hx
  obtain ⟨i, hi'⟩ := rePred_iff_exists_ceSet.mp he
  have hX : coceFamily i = X := by rw [coceFamily, ← hi', compl_compl]
  exact h.2 i (hX.symm ▸ hi) (hX.symm ▸ hs)

theorem familyImmune_coceFamily_iff {A : Set ℕ} :
    FamilyImmune coceFamily A ↔ Pi01Immune A := by
  refine ⟨pi01Immune_of_family, fun h ↦ ⟨h.1, fun i hi ↦ h.2 _ ?_ hi⟩⟩
  exact uniform_coceFamily.preimage ((Primrec.const i).pair Primrec.id).computableIn

/-- Corollary 6.7. -/
theorem low_generic_immune :
    ∃ A : Set ℕ, A.Low ∧ OneGeneric A ∧ Pi01Immune A := by
  obtain ⟨A, hl, hg, hi⟩ := low_generic_family uniform_coceFamily.delta_two
  exact ⟨A, hl, hg, pi01Immune_of_family hi⟩

end Pi01Tour
