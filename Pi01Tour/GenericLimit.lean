import Pi01Tour.ExtensionSteps

/-!
# The real built by the finite-extension construction

Each round adds at least one positive bit. If Dᵢ were a subset of
the limit, its requirement would remain active forever. From stage
i onward every new interval would then be disjoint from Dᵢ.
-/

open TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

/-- Definition 6.5. We use a product input for uniformity. -/
def UniformDeltaTwo (D : ℕ → Set ℕ) : Prop :=
  IsDelta ∅ 2 (fun q : ℕ × ℕ ↦ q.2 ∈ D q.1)

def FamilyImmune (D : ℕ → Set ℕ) (A : Set ℕ) : Prop :=
  A.Infinite ∧ ∀ i, (D i).Infinite → ¬ D i ⊆ A

namespace Extension

def real (p : Tests) (v : Plan) : Set ℕ :=
  {x | ∃ n, ∃ hx : x < (stage p v n).length, (stage p v n)[x] = true}

variable {p : Tests} {v : Plan} {D : ℕ → Set ℕ}

theorem stages_nested (hv : ∀ e σ, Valid e σ (v e σ)) {a b : ℕ} (h : a ≤ b) :
    stage p v a <+: stage p v b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => exact ih.trans (stage_spec hv p b).1

theorem extends_stage (hv : ∀ e σ, Valid e σ (v e σ)) (p : Tests) (n : ℕ) :
    Set.ExtendsOraclePrefix (stage p v n) (real p v) := by
  intro x hx
  constructor
  · rintro ⟨m, hm, he⟩
    have h₁ := stages_nested (p := p) hv (le_max_left n m)
    have h₂ := stages_nested (p := p) hv (le_max_right n m)
    exact (h₁.getElem hx).trans ((h₂.getElem hm).symm.trans he)
  · exact fun he ↦ ⟨n, hx, he⟩

theorem stage_length (hv : ∀ e σ, Valid e σ (v e σ)) (p : Tests) (n : ℕ) :
    n ≤ (stage p v n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨x, hl, hx, _⟩ := (stage_spec hv p n).2.2.2
    exact Nat.succ_le_of_lt ((ih.trans hl).trans_lt hx)

theorem infinite_real (hv : ∀ e σ, Valid e σ (v e σ)) (p : Tests) :
    (real p v).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨x, hl, hx, he⟩ := (stage_spec hv p (n + 1)).2.2.2
  exact ⟨x, ⟨_, hx, he⟩, (stage_length hv p (n + 1)).trans hl⟩

theorem generic_real (hv : ∀ e σ, Valid e σ (v e σ)) (p : Tests) :
    OneGeneric (real p v) :=
  generic_of_decides fun e ↦ ⟨_, extends_stage hv p (e + 1), (stage_spec hv p e).2.2.1⟩

theorem immune_real (hv : ∀ e σ, Valid e σ (v e σ))
    (hp : ∀ i x, p i x = true ↔ x ∉ D i) : FamilyImmune D (real p v) := by
  refine ⟨infinite_real hv p, fun i hi hs ↦ ?_⟩
  have ha (n : ℕ) : active p (stage p v n) i = true := by
    apply active_iff.mpr
    intro x hx
    by_cases hm : x ∈ D i
    · exact Or.inr ((extends_stage hv p n x hx).mp (hs hm))
    · exact Or.inl ((hp i x).mpr hm)
  obtain ⟨x, hx, hlt⟩ := hi.exists_gt (stage p v i).length
  have havoid (n : ℕ) (hn : i ≤ n) : (stage p v n).length ≤ x := by
    induction n, hn using Nat.le_induction with
    | base => exact hlt.le
    | succ n h ih =>
      exact le_of_not_gt fun h' ↦
        ((hp i x).mp ((stage_spec hv p n).2.1 i h (ha _) x ih h')) hx
  have hix := (stage_length hv p i).trans hlt.le
  exact Nat.not_succ_le_self x ((stage_length hv p (x + 1)).trans
    (havoid _ (Nat.le_succ_of_le hix)))

theorem jump_real (hv : ∀ e σ, Valid e σ (v e σ)) (p : Tests)
    {j : ℕ → ℕ} (hj : ∀ e σ, target (j e) σ ↔ halts e σ = true) (e : ℕ) :
    halts e (stage p v (j e + 1)) = true ↔ e ∈ (real p v).jump :=
  jump_read (hj e) (extends_stage hv p _) (stage_spec hv p (j e)).2.2.1

end Extension
end Pi01Tour
