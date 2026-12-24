import Pi01Tour.LowGeneric

/-!
# A computable bound on revisions of the construction

For a fixed prefix, activity of a co-c.e. requirement can only go
from false to true as we learn negative information. Its contribution
to a clash depends on two activity bits. This gives a uniform bound
independent of the lengths of the two strings.
-/

open Filter TauCeti.ArithmeticalHierarchy

namespace Pi01Tour.Extension

variable {w : ℕ → Tests} {D : ℕ → Set ℕ}

def Increasing (w : ℕ → Tests) : Prop := ∀ i x, Monotone (fun s ↦ w s i x)

/-- A co-c.e. family has increasing evidence for nonmembership. -/
theorem increasing_approx (hd : UniformPiOne D) :
    ∃ (w : ℕ → Tests) (p : Tests), Effective w ∧ Increasing w ∧ TendsTo w p ∧
      ∀ i x, p i x = true ↔ x ∉ D i := by
  classical
  obtain ⟨b, hb, he⟩ := isSigma_one_iff.mp (isSigma_not_iff.mpr hd)
  let w : ℕ → Tests := fun s i x ↦ (List.range s).any fun k ↦ b ((i,x),k)
  let p : Tests := fun i x ↦ decide (x ∉ D i)
  have hc : Effective w :=
    computable_any Computable.fst ((computable_of_empty hb).comp
      ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂
  have hw (s i x : ℕ) : w s i x = true ↔ ∃ k < s, b ((i,x),k) = true := by
    simp [w]
  refine ⟨w, p, hc, fun i x s t h ↦ Bool.le_iff_imp.mpr ?_, fun i x ↦ ?_,
    fun _ _ ↦ decide_eq_true_iff⟩
  · intro h'
    obtain ⟨k, hk, hk'⟩ := (hw s i x).mp h'
    exact (hw t i x).mpr ⟨k, hk.trans_le h, hk'⟩
  · by_cases hx : x ∈ D i
    · refine Eventually.of_forall fun s ↦ Bool.eq_iff_iff.mpr
        (iff_of_false (fun h ↦ ?_) (by simp [p, hx]))
      obtain ⟨k, _, hk⟩ := (hw s i x).mp h
      exact (he (i,x)).mpr ⟨k, hk⟩ hx
    · obtain ⟨k, hk⟩ := (he (i,x)).mp hx
      filter_upwards [eventually_gt_atTop k] with s hs
      exact ((hw s i x).mpr ⟨k, hs, hk⟩).trans (by simp [p, hx])

theorem Increasing.active_mono (hw : Increasing w) (σ : Str) (i : ℕ) :
    Monotone (fun s ↦ active (w s) σ i) := by
  intro s t h
  apply Bool.le_iff_imp.mpr
  intro ha
  exact active_iff.mpr fun x hx ↦ (active_iff.mp ha x hx).imp_left
    (Bool.le_iff_imp.mp (hw i x h))

private theorem any_bound {f : ℕ → ℕ → Bool}
    (h : ∀ i, ChangesAtMost (fun s ↦ f s i) 2) (l : List ℕ) :
    ChangesAtMost (fun s ↦ l.any (f s)) (2 * l.length) := by
  induction l with
  | nil => exact ChangesAtMost.const false
  | cons i l ih =>
    simpa [Nat.mul_succ, Nat.add_comm] using
      ((h i).pair ih).map (fun z ↦ z.1 || z.2)

theorem Increasing.clash_bound (hw : Increasing w) (e : ℕ) (σ τ : Str) :
    ChangesAtMost (fun s ↦ clash (w s) e σ τ) (2 * (e + 1)) := by
  let f (s i : ℕ) := active (w s) σ i && !(active (w s) (pad σ τ) i)
  have h (i : ℕ) : ChangesAtMost (fun s ↦ f s i) 2 :=
    ((ChangesAtMost.of_bool (hw.active_mono σ i)).pair
      (ChangesAtMost.of_bool (hw.active_mono (pad σ τ) i))).map (fun z ↦ z.1 && !z.2)
  simpa only [List.length_range, f, clash] using any_bound h (List.range (e + 1))

/-- Compose two bounds, allowing a full restart after each change of input. -/
def cost (n m : ℕ) := n * (m + 1) + m

def stepBound (e : ℕ) := cost 1 (2 * (e + 1))

def attemptBound (e n : ℕ) : ℕ := Nat.rec 0 (fun _ k ↦ cost k (stepBound e)) n

def stageBound (n : ℕ) : ℕ := Nat.rec 0 (fun e k ↦ cost k (attemptBound e (e+2))) n

theorem primrec_cost : Primrec₂ cost :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst
    (Primrec.succ.comp Primrec.snd)) Primrec.snd

theorem primrec_stageBound : Primrec stageBound := by
  have hs : Primrec stepBound := primrec_cost.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
  have ha : Primrec₂ attemptBound :=
    Primrec.nat_rec (Primrec.const 0)
      (primrec_cost.comp (Primrec.snd.comp Primrec.snd) (hs.comp Primrec.fst)).to₂
  exact Primrec.nat_rec₁ 0 (primrec_cost.comp Primrec.snd
    (ha.comp Primrec.fst (Primrec.succ.comp (Primrec.succ.comp Primrec.fst)))).to₂

theorem Increasing.step_bound (hw : Increasing w) (e : ℕ) (σ : Str) :
    ChangesAtMost (fun s ↦ step (w s) (propose s) e σ) (stepBound e) := by
  let g (s : ℕ) (τ : Str) := bif clash (w s) e σ τ then pad σ τ else τ
  exact (propose_changes e σ).bind (g := g) fun τ ↦
    (hw.clash_bound e σ τ).map (fun b ↦ bif b then pad σ τ else τ)

theorem Increasing.attempt_bound (hw : Increasing w) (e : ℕ) (σ : Str) (n : ℕ) :
    ChangesAtMost (fun s ↦ attempts (w s) (propose s) e σ n) (attemptBound e n) := by
  induction n with
  | zero => exact ChangesAtMost.const σ
  | succ n ih =>
    exact ih.bind (g := fun s τ ↦ step (w s) (propose s) e τ) (hw.step_bound e)

theorem Increasing.stage_bound (hw : Increasing w) (n : ℕ) :
    ChangesAtMost (fun s ↦ estimate w s n) (stageBound n) := by
  induction n with
  | zero => exact ChangesAtMost.const []
  | succ n ih =>
    exact ih.bind (g := fun s σ ↦ attempts (w s) (propose s) n σ (n+2))
      (fun σ ↦ hw.attempt_bound n σ (n+2))

theorem Increasing.jump_bound (hw : Increasing w) (j : ℕ → ℕ) (e : ℕ) :
    ChangesAtMost (fun s ↦ jumpGuess w j s e) (stageBound (j e + 1)) :=
  (hw.stage_bound _).map (halts e)

end Pi01Tour.Extension
