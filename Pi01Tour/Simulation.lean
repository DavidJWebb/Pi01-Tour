import Pi01Tour.Relative
import Pi01Tour.Modulus

/-!
# Approximating a computation by oracle stages

The use bound is chosen once from the true oracle computation. For
each proposed approximation we search forward for a successful run.
Once the relevant bits are correct, any such run gives the right answer.
This allows the same lemma to serve Sections 4, 7 and 11.
-/

open scoped Computability
open PaperLib.Approximation
open Filter TauCeti.ArithmeticalHierarchy TauCeti.Approximation TauCeti.Oracle.Single

namespace Pi01Tour

variable {C Z : Set ℕ} {a : ℕ → ℕ → ℕ} {f r : ℕ → ℕ}

/-- The actual computations of f on C halt and use only positions below r(x).
No claim about the computation on another oracle is required. -/
def UseBound (C : Set ℕ) (f r : ℕ → ℕ) : Prop :=
  ∃ c : Code, ∀ x, ∃ k u,
    Code.evaln (fun i ↦ some (C.indicator 1 i)) k c x = some u ∧
      u.output = f x ∧ u.use ≤ r x

theorem exists_useBound (hf : ComputableIn {C.oracle} f) :
    ∃ r, ComputableIn {C.oracle} r ∧ UseBound C f r := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (RecursiveIn.iff_nat.mp hf)
  let run (q : ℕ × ℕ) := Code.evaln (fun i ↦ some (C.indicator 1 i)) q.2 c q.1
  have ho : ComputableIn₂ {C.oracle} (fun (_ : ℕ) i ↦ C.indicator 1 i) :=
    C.computableIn_indicator.comp ComputableIn.snd
  have hr : ComputableIn {C.oracle} run :=
    (Code.computableIn_evaln ho).comp ((ComputableIn.const 0).pair
      (ComputableIn.snd.pair ((ComputableIn.const c).pair ComputableIn.fst)))
  have hp : IsSigma C 0 (fun q ↦ (run q).isSome = true) :=
    isSigma_zero_iff.mpr ⟨_, Primrec.option_isSome.computableIn.comp hr, fun _ ↦ Iff.rfl⟩
  have hex (x : ℕ) : ∃ k, (run (x, k)).isSome = true := by
    have hx : f x ∈ Code.eval C.oracle c x := by rw [hc]; simp
    obtain ⟨k, u, hu, _⟩ := Code.exists_evaln_eq_some_of_mem_eval
      (σ := fun i ↦ some (C.indicator 1 i)) (by simp) hx
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨u, hu⟩⟩
  obtain ⟨r, hrc, hw⟩ := relative_selector hp.one_of_zero hex
  refine ⟨r, hrc, c, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hw x)
  refine ⟨r x, u, hu, ?_, Code.evaln_use_le hu⟩
  have hout : u.output ∈ Code.eval C.oracle c x := Code.evaln_sound hu (by simp)
  simpa [hc] using hout

/-- Every stage agreeing below the use yields the original computation
once enough time is allowed. -/
private theorem transfer_run {c : Code} {x k : ℕ} {u : Code.Halt}
    (hrun : Code.evaln (fun i ↦ some (C.indicator 1 i)) k c x = some u)
    {v : ℕ → ℕ} (hv : ∀ i < u.use, v i = C.indicator 1 i) :
    Code.evaln (fun i ↦ some (v i)) k c x = some u :=
  Code.evaln_eq_some_of_eqOn hrun fun i hi ↦ congrArg some (hv i hi).symm

/-- The approximation b is independent of the choice of modulus m. -/
theorem UseBound.simulate (hr : UseBound C f r) (ha : ComputableIn₂ {Z.oracle} a)
    (hc : Converges a (C.indicator 1)) :
    ∃ b, ComputableIn₂ {Z.oracle} b ∧ ∀ m : ℕ → ℕ,
      (∀ x t, m x ≤ t → ∀ i < r x, a t i = C.indicator 1 i) → IsModulus b f m := by
  obtain ⟨c, hrun⟩ := hr
  let run (t x : ℕ) := Code.evaln (fun i ↦ some (a t i)) t c x
  have heval : ComputableIn₂ {Z.oracle} run :=
    (Code.computableIn_evaln ha).comp (ComputableIn.fst.pair
      (ComputableIn.fst.pair ((ComputableIn.const c).pair ComputableIn.snd)))
  let p (q : (ℕ × ℕ) × ℕ) := q.1.1 ≤ q.2 ∧ (run q.2 q.1.2).isSome = true
  have hp : IsSigma Z 0 p :=
    (relative_le (ComputableIn.fst.comp ComputableIn.fst) ComputableIn.snd).and
      (isSigma_zero_iff.mpr ⟨_, Primrec.option_isSome.computableIn.comp
        (heval.comp (ComputableIn.snd.pair (ComputableIn.snd.comp ComputableIn.fst))),
        fun _ ↦ Iff.rfl⟩)
  have hex (q : ℕ × ℕ) : ∃ t, p (q, t) := by
    obtain ⟨k, u, hu, _, _⟩ := hrun q.2
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (max k q.1)).and
      (hc.eventually_forall_mem (Finset.range u.use))).exists
    have h := transfer_run hu (v := a t) (fun i hi ↦ ht' i (Finset.mem_range.mpr hi))
    exact ⟨t, (le_max_right _ _).trans ht, Option.isSome_iff_exists.mpr
      ⟨u, Code.evaln_mono ((le_max_left _ _).trans ht) h⟩⟩
  obtain ⟨t, ht, h⟩ := relative_selector hp.one_of_zero hex
  let out (o : Option Code.Halt) := (o.map Code.Halt.output).getD 0
  have hout : Primrec out := Primrec.option_getD.comp
    (Primrec.option_map Primrec.id (Code.Halt.primrec_output.comp Primrec.snd).to₂)
    (Primrec.const 0)
  refine ⟨fun s x ↦ out (run (t (s, x)) x),
    hout.computableIn.comp (heval.comp (ht.pair ComputableIn.snd)), ?_⟩
  intro m hm x s hs
  obtain ⟨k, u, hu, heq, huse⟩ := hrun x
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h (s, x)).2
  have htrue := transfer_run hu (v := a (t (s, x))) (fun i hi ↦
    hm x _ (hs.trans (h (s, x)).1) i (hi.trans_le huse))
  have hveq : v = u := Code.evaln_unique hv htrue
  change run (t (s, x)) x = some v at hv
  simp only [hv, hveq, out, Option.map_some, Option.getD_some, heq]

/-- A relative c.e. enumeration. Once a bit agrees with the limit,
all later stages agree at that bit. -/
theorem ce_approximation (h : IsSigma Z 1 (· ∈ C)) :
    ∃ a : ℕ → ℕ → ℕ, ComputableIn₂ {Z.oracle} a ∧ Converges a (C.indicator 1) ∧
      ∀ s t i, s ≤ t → a s i = C.indicator 1 i → a t i = C.indicator 1 i := by
  obtain ⟨b, hb, he⟩ := isSigma_one_iff.mp h
  let p (q : ℕ × ℕ) := ∃ k < q.1, b (q.2, k) = true
  have hp : IsSigma Z 0 p := by
    have htest : IsSigma Z 0 (fun q : (ℕ × ℕ) × ℕ ↦ b (q.1.2, q.2) = true) :=
      isSigma_zero_iff.mpr ⟨_, hb.comp ((ComputableIn.snd.comp ComputableIn.fst).pair
        ComputableIn.snd), fun _ ↦ Iff.rfl⟩
    exact htest.exists_lt ComputableIn.fst
  let S := {q | p q}
  let a (s i : ℕ) := S.indicator (1 : ℕ × ℕ → ℕ) (s, i)
  have ha : ComputableIn₂ {Z.oracle} a :=
    PaperLib.ArithmeticalHierarchy.isSigma_zero_iff_computableIn_indicator.mp hp
  have hzero (i : ℕ) (hi : i ∉ C) (s : ℕ) : a s i = C.indicator 1 i := by
    have hn : (s, i) ∉ S := fun ⟨k, _, hk⟩ ↦ hi ((he i).mpr ⟨k, hk⟩)
    simp [a, hi, hn]
  refine ⟨a, ha, fun i ↦ ?_, fun s t i hst hsi ↦ ?_⟩
  · by_cases hi : i ∈ C
    · obtain ⟨k, hk⟩ := (he i).mp hi
      filter_upwards [eventually_gt_atTop k] with s hs
      have hm : (s, i) ∈ S := ⟨k, hs, hk⟩
      simp [a, hm, hi]
    · exact Eventually.of_forall (hzero i hi)
  · by_cases hi : i ∈ C
    · have hm : (s, i) ∈ S := by
        by_contra hn
        simp [a, hi, hn] at hsi
      obtain ⟨k, hk, hk'⟩ := hm
      have hm' : (t, i) ∈ S := ⟨k, hk.trans_le hst, hk'⟩
      simp [a, hi, hm']
    · exact hzero i hi t

/-- A c.e. oracle C which computes the base Z can find a settling stage
for each prefix of its enumeration. Agreement at a single stage suffices. -/
theorem relative_prefix_modulus (hzc : Z.oracle ≤ᵀ C.oracle) (hc : IsSigma Z 1 (· ∈ C)) :
    ∃ (a : ℕ → ℕ → ℕ) (m : ℕ → ℕ), ComputableIn₂ {Z.oracle} a ∧
      Converges a (C.indicator 1) ∧ ComputableIn {C.oracle} m ∧
      ∀ n t, m n ≤ t → ∀ i < n, a t i = C.indicator 1 i := by
  obtain ⟨a, ha, hlim, hstable⟩ := ce_approximation hc
  have ha' : ComputableIn₂ {C.oracle} a := lift_computation hzc ha
  have he : IsSigma C 0 (fun q : (ℕ × ℕ) × ℕ ↦ a q.1.2 q.2 = C.indicator 1 q.2) :=
    relative_eq (ha'.comp ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd))
      (C.computableIn_indicator.comp ComputableIn.snd)
  have hex (n : ℕ) : ∃ s, ∀ i < n, a s i = C.indicator 1 i := by
    obtain ⟨s, hs⟩ := (hlim.eventually_forall_mem (Finset.range n)).exists
    exact ⟨s, fun i hi ↦ hs i (Finset.mem_range.mpr hi)⟩
  obtain ⟨m, hm, hm'⟩ := relative_selector (he.forall_lt ComputableIn.fst).one_of_zero hex
  exact ⟨a, m, ha, hlim, hm, fun n t ht i hi ↦ hstable _ _ _ ht (hm' n i hi)⟩

/-- A C-computable function has a Z-computable approximation with
a C-computable modulus when C is c.e. in Z and computes Z. -/
theorem relative_modulus (hzc : Z.oracle ≤ᵀ C.oracle) (hc : IsSigma Z 1 (· ∈ C))
    (hf : ComputableIn {C.oracle} f) :
    ∃ b m, ComputableIn₂ {Z.oracle} b ∧ ComputableIn {C.oracle} m ∧ IsModulus b f m := by
  obtain ⟨r, hrc, hr⟩ := exists_useBound hf
  obtain ⟨a, m, ha, hlim, hm, hs⟩ := relative_prefix_modulus hzc hc
  obtain ⟨b, hb, h⟩ := hr.simulate ha hlim
  exact ⟨b, m ∘ r, hb, hm.comp hrc, h _ fun x ↦ hs (r x)⟩

/-- A strictly increasing upper bound, computable in the same oracle. -/
theorem increasing_bound {A : Set ℕ} (hr : ComputableIn {A.oracle} r) :
    ∃ h : ℕ → ℕ, ComputableIn {A.oracle} h ∧ StrictMono h ∧ ∀ n, r n ≤ h n := by
  refine ⟨fun n ↦ partialSups r n + n, Primrec.nat_add.computableIn.comp
    ((computableIn_partialSups hr).pair ComputableIn.id), ?_, fun n ↦
    (le_partialSups r n).trans (Nat.le_add_right _ _)⟩
  exact fun _ _ h ↦ Nat.add_lt_add_of_le_of_lt ((partialSups r).monotone h.le) h

/-- Pass from bits to numerical oracle answers without changing the
prefix modulus. -/
theorem Approx.indicator_approx {A : Set ℕ} (a : Approx A) :
    ∃ u : ℕ → ℕ → ℕ, ComputableIn₂ {(∅ : Set ℕ).oracle} u ∧
      Converges u (A.indicator 1) ∧
      ∀ n t, a.modulus n ≤ t → ∀ i < n, u t i = A.indicator 1 i := by
  let u (s i : ℕ) := cond (a.bits s i) (1 : ℕ) 0
  have hc : ComputableIn₂ {(∅ : Set ℕ).oracle} u :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
      a.effective.computableIn
  have he {t i : ℕ} (hi : a.bits t i = A.memBool i) : u t i = A.indicator 1 i := by
    by_cases hmem : i ∈ A
    · simp [u, hi, Set.memBool_eq_true_iff.mpr hmem, hmem]
    · simp [u, hi, Bool.eq_false_iff.mpr (Set.memBool_eq_true_iff.mp.mt hmem), hmem]
  have hlim : Converges u (A.indicator 1) := fun i ↦ (a.converges i).mono (fun _ ↦ he)
  exact ⟨u, hc, hlim, fun _ t ht i hi ↦ he (a.modulus_le_iff.mp ht t le_rfl i hi)⟩

/-- Simulate from binary approximations. The modulus for the value
at x only needs agreement on the first h(x) oracle bits. -/
theorem UseBound.approx {A : Set ℕ} {h : ℕ → ℕ} (hu : UseBound A f r)
    (hr : ∀ x, r x ≤ h x) (a : Approx A) :
    ∃ b, Computable₂ b ∧ IsModulus b f (a.modulus ∘ h) := by
  obtain ⟨u, hc, hlim, hs⟩ := a.indicator_approx
  obtain ⟨b, hb, hmod⟩ := hu.simulate hc hlim
  exact ⟨b, computable_of_empty hb, hmod _ fun x t ht i hi ↦
    hs (h x) t ht i (hi.trans_le (hr x))⟩

end Pi01Tour
