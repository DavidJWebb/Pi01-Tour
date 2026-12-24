import Pi01Tour.EventuallyDifferent

/-!
# Diagonal noncomputability (Tour §§5.4–5.6)

We use the ordinary Mathlib numbering of partial computable functions.
The forward implication of Theorem 5.5 splits according to the number
of agreements with the partial diagonal. In the other direction the
fixed-point theorem turns a DNC function into an eventually different one.
-/

open scoped Computability
open Encodable Denumerable Filter Nat.Partrec TauCeti.ArithmeticalHierarchy
open PaperLib.Approximation

namespace Pi01Tour

/-- Definition 5.4. Divergence imposes no condition. -/
def DNC (f : ℕ → ℕ) : Prop := ∀ e, f e ∉ (ofNat Code e).eval e

def ComputesDNC (A : Set ℕ) : Prop := ∃ f, ComputableIn {A.oracle} f ∧ DNC f

variable {A : Set ℕ} {f : ℕ → ℕ}

private def agreements (f : ℕ → ℕ) := {i | f i ∈ (ofNat Code i).eval i}

/-- Correct the finitely many agreements by adding one at those inputs. -/
private theorem dnc_of_finite (hf : ComputableIn {A.oracle} f)
    (hfin : (agreements f).Finite) : ComputesDNC A := by
  classical
  let u (i : ℕ) := decide (i ∈ agreements f)
  have hu : Computable u := hfin.computablePred_mem.decide
  let d (i : ℕ) := bif u i then f i + 1 else f i
  have hd : ComputableIn {A.oracle} d :=
    (Primrec.cond Primrec.fst (Primrec.succ.comp Primrec.snd) Primrec.snd).computableIn.comp
      (hu.computableIn.pair hf)
  refine ⟨d, hd, fun i hi ↦ ?_⟩
  by_cases h : i ∈ agreements f
  · have he : d i = f i := Part.mem_unique hi h
    simp [d, u, h] at he
  · exact h (show f i ∈ (ofNat Code i).eval i by simpa [d, u, h] using hi)

/-- On input n find a diagonal agreement i ≥ n and a stage witnessing it.
The stage must eventually beat every computable deadline. Otherwise a
bounded simulation would be a total computable predictor for f. -/
private theorem high_of_infinite (hf : ComputableIn {A.oracle} f)
    (he : EventuallyDifferent f) (hi : (agreements f).Infinite) : HighAt 1 A := by
  let p (q : ℕ × ℕ × ℕ) := q.1 ≤ q.2.1 ∧
    Code.evaln q.2.2 (ofNat Code q.2.1) q.2.1 = some (f q.2.1)
  have hp : IsSigma A 0 p := by
    have hi' : ComputableIn {A.oracle} (fun q : ℕ × ℕ × ℕ ↦ q.2.1) :=
      ComputableIn.fst.comp ComputableIn.snd
    have hr : ComputableIn {A.oracle} (fun q : ℕ × ℕ × ℕ ↦
        Code.evaln q.2.2 (ofNat Code q.2.1) q.2.1) :=
      Code.primrec_evaln.computableIn.comp
        (((ComputableIn.snd.comp ComputableIn.snd).pair
          ((Primrec.ofNat Code).computableIn.comp hi')).pair hi')
    exact (relative_le ComputableIn.fst hi').and
      (relative_eq hr (Primrec.option_some.computableIn.comp (hf.comp hi')))
  have hex (n : ℕ) : ∃ q, p (n, q) := by
    obtain ⟨i, h, hni⟩ := hi.exists_gt n
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp h
    exact ⟨(i, s), hni.le, Option.mem_def.mp hs⟩
  obtain ⟨w, hw, hw'⟩ := relative_selector hp.one_of_zero hex
  refine high_iff_dominant.mpr ⟨fun n ↦ (w n).2, ComputableIn.snd.comp hw, ?_⟩
  intro g hg
  let t (i : ℕ) := (Code.evaln (partialSups g i) (ofNat Code i) i).getD 0
  have ht : Computable t :=
    Primrec.option_getD.to_comp.comp (Code.primrec_evaln.to_comp.comp
      (((computable_partialSups hg).pair (Primrec.ofNat Code).to_comp).pair Computable.id))
      (Computable.const 0)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventuallyDifferentIn_empty_iff.mpr he) t ht.computableIn)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply lt_of_not_ge
  intro hle
  have hni : n ≤ (w n).1 := (hw' n).1
  have htime : (w n).2 ≤ partialSups g (w n).1 :=
    hle.trans ((le_partialSups g n).trans ((partialSups g).monotone hni))
  have hrun := Code.evaln_mono htime (Option.mem_def.mpr (hw' n).2)
  exact hN _ (hn.trans hni) (by simp [t, Option.mem_def.mp hrun])

theorem high_or_dnc_of_ed (h : ComputesED A) : HighAt 1 A ∨ ComputesDNC A := by
  obtain ⟨f, hf, he⟩ := h
  by_cases hfin : (agreements f).Finite
  · exact Or.inr (dnc_of_finite hf hfin)
  · exact Or.inl (high_of_infinite hf he hfin)

/-- Read coordinate i from the finite sequence coded by y. -/
private def coord (y i : ℕ) : ℕ := ((decode (α := List ℕ) y).getD []).getD i 0

private theorem primrec_coord : Primrec₂ coord :=
  (Primrec.list_getD 0).comp (Primrec.option_getD.comp
    (Primrec.decode.comp Primrec.fst) (Primrec.const [])) Primrec.snd

private def entry (d : ℕ → ℕ) (n i : ℕ) := d (encode ((ofNat Code i).curry n))

private def row (d : ℕ → ℕ) (n : ℕ) := encode ((List.range n).map (entry d n))

private theorem primrec_index :
    Primrec (fun q : ℕ × ℕ ↦ encode ((ofNat Code q.2).curry q.1)) :=
  Primrec.encode.comp (Code.primrec₂_curry.comp
    ((Primrec.ofNat Code).comp Primrec.snd) Primrec.fst)

private theorem computable_rows {r : ℕ → ℕ → ℕ} (hr : ComputableIn₂ {A.oracle} r) :
    ComputableIn {A.oracle} (fun n ↦ encode ((List.range n).map (r n))) :=
  Primrec.encode.computableIn.comp (hr.list_range_map.comp
    (ComputableIn.id.pair ComputableIn.id))

private theorem row_computable {d : ℕ → ℕ} (hd : ComputableIn {A.oracle} d) :
    ComputableIn {A.oracle} (row d) :=
  computable_rows (r := entry d) (hd.comp primrec_index.computableIn)

private theorem coord_row (d : ℕ → ℕ) (c : Code) {n : ℕ} (hc : encode c < n) :
    coord (row d n) (encode c) = d (encode (c.curry n)) := by
  simp [coord, row, List.getD_eq_getElem?_getD, hc, entry]

private theorem reader {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ n x, (c.curry n).eval x = Part.some (coord (g n) (encode c)) := by
  let read (q : Code × ℕ) := coord (g q.2.unpair.1) (encode q.1)
  have hu : Computable read :=
    primrec_coord.to_comp.comp
      (hg.comp (Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.snd)))
      (Computable.encode.comp Computable.fst)
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c x ↦ Part.some (read (c, x))) hu.partrec.to₂
  refine ⟨c, fun n x ↦ ?_⟩
  rw [Code.eval_curry, hc]
  simp only [read, Nat.unpair_pair]

/-- Row n lists the DNC answers for the first n programs with parameter n.
A program c knowing its own index reads coordinate c of the opponent's
guess. Equality on any row longer than c would give a diagonal agreement. -/
theorem ed_of_dnc (h : ComputesDNC A) : ComputesED A := by
  obtain ⟨d, hd, hdiag⟩ := h
  refine ⟨row d, row_computable hd, fun g hg ↦ ?_⟩
  obtain ⟨c, hc⟩ := reader hg
  apply (Set.finite_Iic (encode c)).subset
  intro n hn
  change n ≤ encode c
  apply le_of_not_gt
  intro hcn
  have heq : row d n = g n := hn
  apply hdiag (encode (c.curry n))
  rw [ofNat_encode, hc, ← heq, coord_row d c hcn]
  exact Part.mem_some_iff.mpr rfl

/-- Theorem 5.5 (Kjos-Hanssen, Merkle and Stephan). -/
theorem computesED_iff : ComputesED A ↔ HighAt 1 A ∨ ComputesDNC A := by
  refine ⟨high_or_dnc_of_ed, ?_⟩
  rintro (hh | hd)
  · obtain ⟨f, hf, he, _⟩ := bounded_ed_of_high (Set.empty_turingReducible A.oracle) hh
    exact ⟨f, hf, eventuallyDifferentIn_empty_iff.mp he⟩
  · exact ed_of_dnc hd

/-- Corollary 5.6. -/
theorem immuneDegree_of_dnc (h : ComputesDNC A) : ImmuneDegree A :=
  computes_iff_contains.mp (computesImmune_of_ed (ed_of_dnc h))

end Pi01Tour
