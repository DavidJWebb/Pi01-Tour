import Pi01Tour.Dekker
import Pi01Tour.Simulation
import PaperLib.Computability.TuringDegree.SingleOracle.Substitution

/-!
# Use bounds for the principal function of a Dekker set

Compute the code of the length-n prefix by appending one bit at a time.
Working with a partial oracle defined only below n ensures that the
program can be composed with a reduction for the bits with no extra use.
-/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.Oracle.Single

namespace Pi01Tour

variable {A B : Set ℕ} {r h : ℕ → ℕ}

/-- One program computes the nth prefix code from just the first n answers. -/
private theorem prefix_program (A : Set ℕ) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ),
      (∀ i < n, O i = Part.some (A.indicator 1 i)) →
      Code.eval O c n = Part.some (Nat.nth (· ∈ prefixSet A) n) := by
  let appendBit (x : ℕ) :=
    toDyadicNat (ofDyadicNat x.unpair.1 ++ [decide (x.unpair.2 = 1)])
  have hp : Primrec appendBit :=
    primrec_toDyadicNat.comp (Primrec.list_append.comp
      (primrec_ofDyadicNat.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.const 1)) (Primrec.const [])))
  obtain ⟨d, hd⟩ := Code.exists_forall_eval_eq_of_partrec
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hp))
  have hd' (O : ℕ →. ℕ) (x : ℕ) : Code.eval O d x = Part.some (appendBit x) := by
    rw [hd]
    rfl
  let step : Code := .comp d (.pair (.comp .right .right) (.comp .oracle (.comp .left .right)))
  refine ⟨(Code.prec .zero step).curry 0, fun O n hn ↦ ?_⟩
  rw [Code.eval_curry, nth_prefixSet]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Code.eval_prec_succ, ih (fun i hi ↦ hn i (Nat.lt_succ_of_lt hi))]
    have hbit : decide (A.indicator 1 n = 1) = A.memBool n := by
      apply Bool.eq_iff_iff.mpr
      by_cases hi : n ∈ A <;> simp [hi]
    simp [step, Seq.seq, hn n (Nat.lt_succ_self n), hd', appendBit, hbit,
      Set.oraclePrefix_def, List.range_succ]

/-- A reduction for the bits of A gives a reduction for its prefix codes.
The bound at n need only cover the original uses on inputs i < n. -/
theorem UseBound.for_prefixSet (hu : UseBound B (A.indicator 1) r)
    (hh : ∀ n i, i < n → r i ≤ h n) :
    UseBound B (Nat.nth (· ∈ prefixSet A)) h := by
  obtain ⟨c, hc⟩ := prefix_program A
  obtain ⟨d, hd⟩ := hu
  refine ⟨PaperLib.Oracle.Single.Code.substOracle c d, fun n ↦ ?_⟩
  let O (i : ℕ) : Part ℕ := if i < n then Part.some (A.indicator 1 i) else Part.none
  let ans (i : ℕ) : Option ℕ := if i < n then some (A.indicator 1 i) else none
  have hout : Nat.nth (· ∈ prefixSet A) n ∈ Code.eval O c n := by
    rw [hc O n (fun i hi ↦ ite_eq_left hi)]
    exact Part.mem_some _
  have hans : ∀ i y, y ∈ O i → ans i = some y := by
    intro i y
    by_cases hi : i < n <;> simp [O, ans, hi, eq_comm]
  obtain ⟨k, u, hk, he⟩ := Code.exists_evaln_eq_some_of_mem_eval hans hout
  rw [← he]
  apply PaperLib.Oracle.Single.Code.exists_evaln_substOracle_of_evaln hk
  intro i _ y hy
  by_cases hi : i < n
  · simp only [ans, ite_eq_left hi, Option.some.injEq] at hy
    obtain ⟨t, v, ht, hv, hle⟩ := hd i
    exact ⟨t, v, ht, hv.trans hy, hle.trans (hh n i hi)⟩
  · simp [ans, hi] at hy

/-- Reading the first n bits of A has use bounded by n, including at n = 0. -/
theorem prefixSet_useBound (A : Set ℕ) : UseBound A (Nat.nth (· ∈ prefixSet A)) id := by
  have hu : UseBound A (A.indicator 1) Nat.succ :=
    ⟨.oracle, fun i ↦ ⟨i + 1, ⟨A.indicator 1 i, i + 1⟩,
      Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, _, rfl, rfl⟩, rfl, le_rfl⟩⟩
  exact hu.for_prefixSet fun _ _ hi ↦ hi

end Pi01Tour
