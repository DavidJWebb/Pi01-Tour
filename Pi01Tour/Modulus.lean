import Pi01Tour.Search

/-!
# Prefix moduli and Robinson-dominance (Tour §§4.2–4.4)

We use the bitwise convergence predicate from TauCeti. The modulus at n
concerns all positions i < n simultaneously, so its value at zero is zero.
-/

open Filter TauCeti.Approximation TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

/-- A uniformly computable approximation with the indicated limit. -/
structure Approx (A : Set ℕ) where
  bits : ℕ → ℕ → Bool
  effective : Computable₂ bits
  converges : Converges bits A.memBool

variable {A : Set ℕ}

/-- Bridge to the limit lemma in PaperLib. -/
theorem delta_two_iff_approx : IsDelta ∅ 2 (· ∈ A) ↔ Nonempty (Approx A) := by
  rw [isDelta_two_iff_exists_converges_bool]
  constructor
  · rintro ⟨f, b, hf, hc, hb⟩
    have he : b = A.memBool := funext fun i ↦
      Bool.eq_iff_iff.mpr ((hb i).trans Set.memBool_eq_true_iff.symm)
    subst b
    exact ⟨⟨f, computable_of_empty hf, hc⟩⟩
  · rintro ⟨a⟩
    exact ⟨a.bits, A.memBool, a.effective.computableIn, a.converges,
      fun _ ↦ Set.memBool_eq_true_iff⟩

namespace Approx

variable (a : Approx A)

def Settled (n s : ℕ) : Prop := ∀ t ≥ s, ∀ i < n, a.bits t i = A.memBool i

theorem exists_settled (n : ℕ) : ∃ s, a.Settled n s := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := eventually_atTop.mp (a.converges n)
    refine ⟨max s t, fun u hu i hi ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hs u (le_trans (le_max_left _ _) hu) i h
    · exact ht u (le_trans (le_max_right _ _) hu)

open Classical in
/-- Definition 4.2. The least stage by which the first n bits have settled. -/
noncomputable def modulus (n : ℕ) : ℕ := Nat.find (a.exists_settled n)

theorem modulus_le_iff {n s : ℕ} : a.modulus n ≤ s ↔ a.Settled n s := by
  classical
  exact ⟨fun h t ht ↦ Nat.find_spec (a.exists_settled n) t (h.trans ht),
    Nat.find_min' (a.exists_settled n)⟩

theorem modulus_mono : Monotone a.modulus := by
  intro m n h
  apply a.modulus_le_iff.mpr
  intro t ht i hi
  exact (a.modulus_le_iff.mp le_rfl) t ht i (hi.trans_le h)

@[simp] theorem modulus_zero : a.modulus 0 = 0 :=
  Nat.eq_zero_of_le_zero (a.modulus_le_iff.mpr fun _ _ _ h ↦ False.elim (Nat.not_lt_zero _ h))

/-- A c.e. approximation can add a bit but can never retract it. -/
def IsEnumeration : Prop := ∀ i, Monotone (fun s ↦ a.bits s i)

theorem IsEnumeration.settled_of_agree {a : Approx A} (ha : a.IsEnumeration)
    {n s : ℕ} (h : ∀ i < n, a.bits s i = A.memBool i) : a.Settled n s := by
  intro t ht i hi
  obtain ⟨r, hr⟩ := eventually_atTop.mp (a.converges i)
  have e := hr (max t r) (le_max_right _ _)
  exact le_antisymm ((ha i (le_max_left t r)).trans_eq e)
    ((h i hi).symm.trans_le (ha i ht))

/-- Find a stage at or after g(n) where two approximations agree up to n. -/
theorem computable_agreement (b : Approx A) {g : ℕ → ℕ} (hg : Computable g) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ n, g n ≤ f n ∧ ∀ i < n, a.bits (f n) i = b.bits (f n) i := by
  let p (q : ℕ × ℕ) := g q.1 ≤ q.2 ∧ ∀ i < q.1, a.bits q.2 i = b.bits q.2 i
  have he : IsSigma ∅ 0 (fun q : (ℕ × ℕ) × ℕ ↦ a.bits q.1.2 q.2 = b.bits q.1.2 q.2) :=
    sigma_zero_eq (a.effective.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (b.effective.comp (Computable.snd.comp Computable.fst) Computable.snd)
  have hp : IsSigma ∅ 0 p :=
    (sigma_zero_le (hg.comp Computable.fst) Computable.snd).and
      (he.forall_lt ComputableIn.fst)
  apply computable_selector hp.one_of_zero
  intro n
  let t := max (g n) (max (a.modulus n) (b.modulus n))
  have ha : a.modulus n ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : b.modulus n ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨t, le_max_left _ _, fun i hi ↦
    (a.modulus_le_iff.mp ha t le_rfl i hi).trans (b.modulus_le_iff.mp hb t le_rfl i hi).symm⟩

end Approx

def Dominant (f : ℕ → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, Computable g → ∀ᶠ n in atTop, g n < f n

/-- Definition 4.3. The explicit Δ⁰₂ clause excludes vacuous instances. -/
def RobinsonDominant (A : Set ℕ) : Prop :=
  IsDelta ∅ 2 (· ∈ A) ∧ ∀ a : Approx A, Dominant a.modulus

/-- Theorem 4.4, for any given monotone computable enumeration. -/
theorem robinsonDominant_iff_enumeration (e : Approx A) (he : e.IsEnumeration) :
    RobinsonDominant A ↔ Dominant e.modulus := by
  refine ⟨fun h ↦ h.2 e, fun hd ↦ ⟨delta_two_iff_approx.mpr ⟨e⟩, ?_⟩⟩
  intro a g hg
  obtain ⟨f, hf, h⟩ := e.computable_agreement a hg
  filter_upwards [hd f hf] with n hn
  by_contra! hle
  have ha := a.modulus_le_iff.mp (hle.trans (h n).1)
  exact hn.not_ge (e.modulus_le_iff.mpr (he.settled_of_agree fun i hi ↦
    ((h n).2 i hi).trans (ha _ le_rfl i hi)))

end Pi01Tour
