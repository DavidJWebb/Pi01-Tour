import Pi01Tour.Dekker
import Pi01Tour.Domination

/-!
# Eventually different functions and immune sets (Tour §§5.1–5.3)

The graph argument works relative to Z. In the high case we first compute
a function bounded by the identity that avoids the first n entries in
row n of a covering table. Otherwise the given eventually different
function has an infinite part of its graph under a Z-computable bound.
-/

open scoped Computability
open Filter TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

/-- Definition 5.2. -/
def EventuallyDifferent (f : ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, Computable g → {n | f n = g n}.Finite

def EventuallyDifferentIn (Z : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, ComputableIn {Z.oracle} g → ∀ᶠ n in atTop, f n ≠ g n

def ComputesED (A : Set ℕ) : Prop :=
  ∃ f, ComputableIn {A.oracle} f ∧ EventuallyDifferent f

variable {Z A : Set ℕ} {f g : ℕ → ℕ}

theorem eventuallyDifferentIn_empty_iff :
    EventuallyDifferentIn ∅ f ↔ EventuallyDifferent f := by
  constructor
  · intro h g hg
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h g hg.computableIn)
    exact (Set.finite_Iio N).subset (fun n hn ↦ lt_of_not_ge fun hle ↦ hN n hle hn)
  · intro h g hg
    obtain ⟨N, hN⟩ := (h g (computable_of_empty hg)).bddAbove
    exact (eventually_gt_atTop N).mono fun n hn he ↦ hn.not_ge (hN he)

/-- A row has only n entries in the first n columns. Pick a missing
value from 0 through n. Each total function is eventually avoided. -/
theorem bounded_ed_of_high (hza : Z.oracle ≤ᵀ A.oracle)
    (hh : Z.jump.jump.oracle ≤ᵀ A.jump.oracle) :
    ∃ f, ComputableIn {A.oracle} f ∧ EventuallyDifferentIn Z f ∧ ∀ n, f n ≤ n := by
  obtain ⟨v, hv, hcov⟩ := covering_table_of_high hza hh
  let p (q : ℕ × ℕ) := q.2 ≤ q.1 ∧ ∀ e < q.1, q.2 ≠ v q.1 e
  have hne : IsSigma A 0 (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 ≠ v q.1.1 q.2) :=
    relative_not (relative_eq (ComputableIn.snd.comp ComputableIn.fst)
      (hv.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)))
  have hp : IsSigma A 0 p := (relative_le ComputableIn.snd ComputableIn.fst).and
    (hne.forall_lt ComputableIn.fst)
  have hex (n : ℕ) : ∃ x, p (n, x) := by
    have hcard : ((Finset.range n).image (v n)).card < (Finset.range (n + 1)).card := by
      rw [Finset.card_range]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans (Finset.card_range n).le)
    obtain ⟨x, hx, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨x, Nat.le_of_lt_succ (Finset.mem_range.mp hx), fun e he heq ↦
      hmiss (Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, heq.symm⟩)⟩
  obtain ⟨f, hf, h⟩ := relative_selector hp.one_of_zero hex
  refine ⟨f, hf, fun g hg ↦ ?_, fun n ↦ (h n).1⟩
  obtain ⟨e, he⟩ := hcov g hg
  filter_upwards [he, eventually_gt_atTop e] with n hn hn'
  rw [← hn]
  exact (h n).2 e hn'

/-- Coded pairs (n, f(n)) retained wherever f(n) ≤ g(n). -/
def boundedGraph (f g : ℕ → ℕ) : Set ℕ :=
  {m | m.unpair.2 = f m.unpair.1 ∧ m.unpair.2 ≤ g m.unpair.1}

theorem boundedGraph_le (hf : ComputableIn {A.oracle} f) (hg : ComputableIn {A.oracle} g) :
    (boundedGraph f g).oracle ≤ᵀ A.oracle := by
  have hx : ComputableIn {A.oracle} (fun n : ℕ ↦ n.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).computableIn
  have hy : ComputableIn {A.oracle} (fun n : ℕ ↦ n.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).computableIn
  exact isSigma_zero_mem_iff_turingReducible.mp
    ((relative_eq hy (hf.comp hx)).and (relative_le hy (hg.comp hx)))

/-- A co-c.e. subset of the bounded graph can only keep pairs on
which one total computable guess is correct. -/
theorem predictor_of_subset_graph (hg : ComputableIn {Z.oracle} g)
    {P : Set ℕ} (hp : IsPi Z 1 (· ∈ P)) (hs : P ⊆ boundedGraph f g) :
    ∃ h : ℕ → ℕ, ComputableIn {Z.oracle} h ∧ ∀ m ∈ P, h m.unpair.1 = m.unpair.2 := by
  let p (q : ℕ × ℕ) := ∀ y < g q.1 + 1, Nat.pair q.1 y ∉ P ∨ q.2 = y
  have hne : IsSigma Z 1 (fun q : (ℕ × ℕ) × ℕ ↦ Nat.pair q.1.1 q.2 ∉ P) :=
    (isSigma_not_iff.mpr hp).preimage (Primrec₂.natPair.computableIn.comp
      ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
  have hp' : IsSigma Z 1 p :=
    (hne.or (relative_eq (ComputableIn.snd.comp ComputableIn.fst)
      ComputableIn.snd).one_of_zero).forall_lt
        (Primrec.succ.computableIn.comp (hg.comp ComputableIn.fst))
  have hex (n : ℕ) : ∃ y, p (n, y) := by
    refine ⟨f n, fun y _ ↦ or_iff_not_imp_left.mpr fun hh ↦ ?_⟩
    simpa using (hs (not_not.mp hh)).1.symm
  obtain ⟨h, hh, h'⟩ := relative_selector hp' hex
  exact ⟨h, hh, fun m hm ↦ (h' _ _ (Nat.lt_succ_of_le (hs hm).2)).resolve_left
    (not_not.mpr (by simpa using hm))⟩

theorem immune_boundedGraph (he : EventuallyDifferentIn Z f)
    (hg : ComputableIn {Z.oracle} g) (hi : {n | f n ≤ g n}.Infinite) :
    ImmuneIn Z (boundedGraph f g) := by
  let code (n : ℕ) := Nat.pair n (f n)
  have hinj : Function.Injective code := by
    intro n m h
    simpa [code] using congrArg (fun x : ℕ ↦ x.unpair.1) h
  constructor
  · apply (hi.image hinj.injOn).mono
    rintro _ ⟨n, hn, rfl⟩
    simpa [code, boundedGraph] using (show f n ≤ g n from hn)
  · intro P hp hpi hs
    obtain ⟨h, hh, h'⟩ := predictor_of_subset_graph hg hp hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he h hh)
    apply hpi
    apply ((Set.finite_Iio N).image code).subset
    intro m hm
    have hm' := (hs hm).1
    refine ⟨m.unpair.1, lt_of_not_ge (fun hn ↦ hN _ hn (hm'.symm.trans (h' m hm).symm)), ?_⟩
    exact (congrArg (Nat.pair m.unpair.1) hm'.symm).trans (Nat.pair_unpair m)

/-- Theorem 5.1, relative to Z. -/
theorem immuneDegreeIn_of_high (hza : Z.oracle ≤ᵀ A.oracle)
    (hh : Z.jump.jump.oracle ≤ᵀ A.jump.oracle) : ImmuneDegreeIn Z A := by
  obtain ⟨f, hf, he, hb⟩ := bounded_ed_of_high hza hh
  have hi : {n | f n ≤ id n}.Infinite := Set.infinite_univ.mono (fun n _ ↦ hb n)
  exact computes_iff_contains.mp ⟨_, boundedGraph_le hf ComputableIn.id,
    immune_boundedGraph he ComputableIn.id hi⟩

theorem immuneDegree_of_high (hh : HighAt 1 A) : ImmuneDegree A :=
  immuneDegreeIn_of_high (Set.empty_turingReducible A.oracle) hh

/-- Theorem 5.3, including the relative version. -/
theorem computesImmuneIn_of_ed (hza : Z.oracle ≤ᵀ A.oracle)
    (hf : ComputableIn {A.oracle} f) (he : EventuallyDifferentIn Z f) :
    ComputesImmuneIn Z A := by
  by_cases hh : Z.jump.jump.oracle ≤ᵀ A.jump.oracle
  · exact (immuneDegreeIn_of_high hza hh).computes
  have hnd : ¬ DominantIn Z f := fun hd ↦ hh (high_of_dominantIn hza hf hd)
  obtain ⟨g, hg, hi⟩ := escapes_of_not_dominantIn hnd
  exact ⟨_, boundedGraph_le hf (lift_computation hza hg), immune_boundedGraph he hg hi⟩

theorem computesImmune_of_ed (h : ComputesED A) : ComputesImmune A := by
  obtain ⟨f, hf, he⟩ := h
  exact computesImmuneIn_of_ed (Set.empty_turingReducible A.oracle) hf
    (eventuallyDifferentIn_empty_iff.mpr he)

end Pi01Tour
