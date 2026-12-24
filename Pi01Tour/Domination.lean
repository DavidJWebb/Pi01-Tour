import Pi01Tour.Relative
import Pi01Tour.Modulus
import TauCeti.Computability.Hierarchy.Totality
import TauCeti.Computability.Jump.Iterate

/-!
# Domination and the jump

Martin's characterization, relative to Z. A function dominating all
Z-computable functions gives a limit decision for every Π⁰₂(Z) predicate.
Conversely, approximating the totality problem yields a table that
eventually agrees columnwise with every Z-computable function.
-/

open scoped Computability
open Filter TauCeti.ArithmeticalHierarchy TauCeti.Approximation TauCeti.Oracle.Single
open PaperLib.ArithmeticalHierarchy PaperLib.Approximation

namespace Pi01Tour

/-- Definitions 6.1 and 6.2 use just the indicated jump inequalities. -/
def LowAt (n : ℕ) (A : Set ℕ) : Prop :=
  (Set.jump^[n] A).oracle ≤ᵀ (Set.jump^[n] (∅ : Set ℕ)).oracle

def HighAt (n : ℕ) (A : Set ℕ) : Prop :=
  (Set.jump^[n + 1] (∅ : Set ℕ)).oracle ≤ᵀ (Set.jump^[n] A).oracle

def DominantIn (Z : Set ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ComputableIn {Z.oracle} g → ∀ᶠ n in atTop, g n < d n

variable {Z A : Set ℕ} {d : ℕ → ℕ}

theorem dominantIn_empty_iff : DominantIn ∅ d ↔ Dominant d :=
  ⟨fun h g hg ↦ h g hg.computableIn, fun h g hg ↦ h g (computable_of_empty hg)⟩

/-- Failure of domination supplies a computable bound on infinitely
many inputs. Sections 5 and 11 each use this kind of restriction. -/
theorem escapes_of_not_dominantIn (hnd : ¬ DominantIn Z d) :
    ∃ g : ℕ → ℕ, ComputableIn {Z.oracle} g ∧ {n | d n ≤ g n}.Infinite := by
  unfold DominantIn at hnd
  obtain ⟨g, hg'⟩ := not_forall.mp hnd
  obtain ⟨hg, hne⟩ := not_imp.mp hg'
  refine ⟨g, hg, fun hfin ↦ ?_⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact hne ((eventually_gt_atTop N).mono fun _ hn ↦ lt_of_not_ge fun h ↦ hn.not_ge (hN h))

/-- At stage n, look for bounded witnesses to the first n requirements.
A positive instance has a Z-computable witness function. For a negative
instance a single failed requirement persists forever. -/
theorem delta_two_of_dominant (hza : Z.oracle ≤ᵀ A.oracle)
    (hd : ComputableIn {A.oracle} d) (hdom : DominantIn Z d)
    {X : Set ℕ} (hx : IsPi Z 2 (· ∈ X)) : IsDelta A 2 (· ∈ X) := by
  obtain ⟨p, hp, he⟩ := isPi_succ_iff.mp hx
  obtain ⟨b, hb, hb'⟩ := isSigma_one_iff.mp hp
  let test (q : ℕ × ℕ) := ∀ i < q.1, ∃ y < d q.1, b ((q.2, i), y) = true
  have ht : IsSigma A 0 test := by
    have h : IsSigma A 0 (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ b ((q.1.1.2, q.1.2), q.2) = true) :=
      isSigma_zero_iff.mpr ⟨_, (lift_computation hza hb).comp
        (((ComputableIn.snd.comp (ComputableIn.fst.comp ComputableIn.fst)).pair
          (ComputableIn.snd.comp ComputableIn.fst)).pair ComputableIn.snd), fun _ ↦ Iff.rfl⟩
    exact (h.exists_lt (hd.comp (ComputableIn.fst.comp ComputableIn.fst))).forall_lt
      ComputableIn.fst
  obtain ⟨c, hc, hc'⟩ := isSigma_zero_iff.mp ht
  refine isDelta_two_iff_exists_converges_bool.mpr
    ⟨fun n x ↦ c (n, x), X.memBool, hc, ?_, fun _ ↦ Set.memBool_eq_true_iff⟩
  intro x
  by_cases h : x ∈ X
  · have hsel : IsSigma Z 0 (fun q : ℕ × ℕ ↦ b ((x, q.1), q.2) = true) :=
      isSigma_zero_iff.mpr ⟨_, hb.comp (((ComputableIn.const x).pair ComputableIn.fst).pair
        ComputableIn.snd), fun _ ↦ Iff.rfl⟩
    obtain ⟨f, hf, hw⟩ := relative_selector hsel.one_of_zero
      (fun i ↦ (hb' _).mp ((he x).mp h i))
    filter_upwards [hdom _ (computableIn_partialSups hf)] with n hn
    refine Bool.eq_iff_iff.mpr ((hc' (n, x)).trans
      (iff_of_true ?_ (Set.memBool_eq_true_iff.mpr h)))
    intro i hi
    exact ⟨f i, lt_of_le_of_lt ((le_partialSups f i).trans
      ((partialSups f).monotone hi.le)) hn, hw i⟩
  · have hn := (he x).mpr.mt h
    obtain ⟨i, hi⟩ := not_forall.mp hn
    filter_upwards [eventually_gt_atTop i] with n hn'
    refine Bool.eq_iff_iff.mpr ((hc' (n, x)).trans
      (iff_of_false ?_ (Set.memBool_eq_true_iff.mp.mt h)))
    intro htest
    obtain ⟨y, _, hy⟩ := htest i hn'
    exact hi ((hb' _).mpr ⟨y, hy⟩)

theorem high_of_dominantIn (hza : Z.oracle ≤ᵀ A.oracle)
    (hd : ComputableIn {A.oracle} d) (hdom : DominantIn Z d) :
    Z.jump.jump.oracle ≤ᵀ A.jump.oracle := by
  have hp : IsPi Z 2 (· ∈ Z.jump.jumpᶜ) :=
    isPi_not_iff.mpr (isSigma_two_iff_isSigma_one_jump.mpr isSigma_one_jump)
  have hc := isDelta_two_mem_iff_turingReducible_jump.mp
    (delta_two_of_dominant hza hd hdom hp)
  simpa only [compl_compl] using (Set.turingReducible_compl Z.jump.jumpᶜ).trans hc

/-- Row n contains the guesses for input n. For every total Z-computable
function one fixed column is eventually correct. -/
def CoversIn (Z : Set ℕ) (v : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ComputableIn {Z.oracle} g → ∃ e, ∀ᶠ n in atTop, v n e = g n

private noncomputable def run (Z : Set ℕ) (n s e : ℕ) :=
  Code.evaln (fun i ↦ some (Z.indicator 1 i)) s (Denumerable.ofNat Code e) n

private def readOutput (o : Option Code.Halt) := (o.map Code.Halt.output).getD 0

private theorem primrec_readOutput : Primrec readOutput :=
  Primrec.option_getD.comp
    (Primrec.option_map Primrec.id (Code.Halt.primrec_output.comp Primrec.snd).to₂)
    (Primrec.const 0)

private theorem run_computable (hza : Z.oracle ≤ᵀ A.oracle) :
    ComputableIn {A.oracle} (fun q : (ℕ × ℕ) × ℕ ↦ run Z q.1.1 q.1.2 q.2) := by
  have ho : ComputableIn₂ {A.oracle} (fun (_ : ℕ) i ↦ Z.indicator 1 i) :=
    (lift_computation hza Z.computableIn_indicator).comp ComputableIn.snd
  exact (Code.computableIn_evaln ho).comp ((ComputableIn.const 0).pair
    ((ComputableIn.snd.comp ComputableIn.fst).pair
      (((Primrec.ofNat Code).computableIn.comp ComputableIn.snd).pair
        (ComputableIn.fst.comp ComputableIn.fst))))

/-- Pick a stage s ≥ n where every program below n currently guessed total
has halted on n. For fixed n, both the guesses and those computations
are eventually correct. -/
theorem covering_table_of_high (hza : Z.oracle ≤ᵀ A.oracle)
    (hh : Z.jump.jump.oracle ≤ᵀ A.jump.oracle) :
    ∃ v, ComputableIn₂ {A.oracle} v ∧ CoversIn Z v := by
  have ht : (totality Z).oracle ≤ᵀ Z.jump.jump.oracle := by
    have hσ := isSigma_two_iff_isSigma_one_jump.mp (isSigma_not_iff.mpr
      (isPi_two_totality (Z := Z)))
    exact coce_le_jump (isSigma_not_iff.mp hσ)
  obtain ⟨a, b, ha, hlim, hb⟩ := isDelta_two_iff_exists_converges_bool.mp
    (isDelta_two_mem_iff_turingReducible_jump.mpr (ht.trans hh))
  let ready (q : ℕ × ℕ) := q.1 ≤ q.2 ∧
    ∀ e < q.1, a q.2 e = false ∨ (run Z q.1 q.2 e).isSome = true
  have hr := run_computable hza
  have hready : IsSigma A 0 ready := by
    have hguess : IsSigma A 0 (fun q : (ℕ × ℕ) × ℕ ↦ a q.1.2 q.2 = false) :=
      relative_eq (ha.comp ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd))
        (ComputableIn.const false)
    exact (relative_le ComputableIn.fst ComputableIn.snd).and
      ((hguess.or (isSigma_zero_iff.mpr ⟨_, Primrec.option_isSome.computableIn.comp hr,
        fun _ ↦ Iff.rfl⟩)).forall_lt ComputableIn.fst)
  have hex (n : ℕ) : ∃ s, ready (n, s) := by
    have hall : ∀ᶠ s in atTop, ∀ e ∈ Finset.range n,
        a s e = false ∨ (run Z n s e).isSome = true := by
      apply (eventually_all_finset _).mpr
      intro e _
      by_cases he : e ∈ totality Z
      · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (mem_totality.mp he n)
        obtain ⟨k, u, hu, _⟩ := Code.exists_evaln_eq_some_of_mem_eval
          (σ := fun i ↦ some (Z.indicator 1 i)) (by simp) hy
        filter_upwards [eventually_ge_atTop k] with s hs
        exact Or.inr (by simp [run, Code.evaln_mono hs hu])
      · filter_upwards [hlim e] with s hs
        exact Or.inl (hs.trans (Bool.eq_false_iff.mpr ((hb e).mp.mt he)))
    obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop n).and hall).exists
    exact ⟨s, hs, fun e he ↦ hs' e (Finset.mem_range.mpr he)⟩
  obtain ⟨s, hs, hs'⟩ := relative_selector hready.one_of_zero hex
  let v (n e : ℕ) := readOutput (run Z n (s n) e)
  have hv : ComputableIn₂ {A.oracle} v :=
    primrec_readOutput.computableIn.comp (hr.comp
      ((ComputableIn.fst.pair (hs.comp ComputableIn.fst)).pair ComputableIn.snd))
  refine ⟨v, hv, fun g hg ↦ ?_⟩
  obtain ⟨c, hc⟩ := Code.exists_code.mp (RecursiveIn.iff_nat.mp hg)
  let e := Encodable.encode c
  have he : Denumerable.ofNat Code e = c := Denumerable.ofNat_encode c
  have ht' : e ∈ totality Z := mem_totality.mpr (fun x ↦ by rw [he, hc]; exact trivial)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim e)
  refine ⟨e, ?_⟩
  filter_upwards [eventually_gt_atTop e, eventually_ge_atTop N] with n hn hN'
  have hb' := (hN _ (hN'.trans (hs' n).1)).trans ((hb e).mpr ht')
  have hh' := ((hs' n).2 e hn).resolve_left (by simp [hb'])
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hh'
  change run Z n (s n) e = some u at hu
  have hout : u.output ∈ Code.eval Z.oracle (Denumerable.ofNat Code e) n :=
    Code.evaln_sound hu (by simp)
  rw [he, hc] at hout
  simpa [v, hu, readOutput] using hout

theorem dominant_of_covering_table {v : ℕ → ℕ → ℕ}
    (hv : ComputableIn₂ {A.oracle} v) (hcov : CoversIn Z v) :
    ∃ d, ComputableIn {A.oracle} d ∧ DominantIn Z d := by
  have hp : IsSigma A 0 (fun q : (ℕ × ℕ) × ℕ ↦ v q.1.1 q.2 < q.1.2) :=
    relative_lt (hv.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
      (ComputableIn.snd.comp ComputableIn.fst)
  have hex (n : ℕ) : ∃ r, ∀ e < n, v n e < r := by
    obtain ⟨m, hm⟩ := ((Set.finite_Iio n).image (v n)).bddAbove
    exact ⟨m + 1, fun e he ↦ Nat.lt_succ_of_le (hm ⟨e, he, rfl⟩)⟩
  obtain ⟨d, hd, h⟩ := relative_selector (hp.forall_lt ComputableIn.fst).one_of_zero hex
  refine ⟨d, hd, fun g hg ↦ ?_⟩
  obtain ⟨e, he⟩ := hcov g hg
  filter_upwards [he, eventually_gt_atTop e] with n hn hn'
  exact hn.symm.trans_lt (h n e hn')

/-- Martin's High Domination Theorem relative to Z. -/
theorem high_iff_dominantIn (hza : Z.oracle ≤ᵀ A.oracle) :
    Z.jump.jump.oracle ≤ᵀ A.jump.oracle ↔ ∃ d, ComputableIn {A.oracle} d ∧ DominantIn Z d := by
  constructor
  · intro hh
    obtain ⟨_, hv, hc⟩ := covering_table_of_high hza hh
    exact dominant_of_covering_table hv hc
  · rintro ⟨d, hd, h⟩
    exact high_of_dominantIn hza hd h

theorem high_iff_dominant :
    HighAt 1 A ↔ ∃ d, ComputableIn {A.oracle} d ∧ Dominant d := by
  change (∅ : Set ℕ).jump.jump.oracle ≤ᵀ A.jump.oracle ↔ _
  rw [high_iff_dominantIn (Set.empty_turingReducible A.oracle)]
  simp only [dominantIn_empty_iff]

end Pi01Tour
