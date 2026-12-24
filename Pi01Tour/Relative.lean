import Pi01Tour.Search
import PaperLib.Computability.TuringDegree.SettlingModulus

/-! # Relative selection and bounded computations

These lemmas let us work with arithmetical predicates on tuples while
keeping track of which oracle performs a search.
-/

open scoped Computability
open TauCeti.ArithmeticalHierarchy PaperLib.Computability
open PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

variable {Z C : Set ℕ} {α β : Type} [Primcodable α] [Primcodable β]

theorem lift_computation (h : Z.oracle ≤ᵀ C.oracle) {f : α → β}
    (hf : ComputableIn {Z.oracle} f) : ComputableIn {C.oracle} f :=
  hf.subst fun _ hg ↦ (Set.mem_singleton_iff.mp hg) ▸ h

theorem lift_decision (h : Z.oracle ≤ᵀ C.oracle) {p : α → Prop}
    (hp : IsSigma Z 0 p) : IsSigma C 0 p := by
  obtain ⟨b, hb, he⟩ := isSigma_zero_iff.mp hp
  exact isSigma_zero_iff.mpr ⟨b, lift_computation h hb, he⟩

theorem lift_enumeration (h : Z.oracle ≤ᵀ C.oracle) {p : α → Prop}
    (hp : IsSigma Z 1 p) : IsSigma C 1 p := by
  obtain ⟨b, hb, he⟩ := isSigma_one_iff.mp hp
  exact isSigma_one_iff.mpr ⟨b, lift_computation h hb, he⟩

theorem relative_eq [DecidableEq β] {f g : α → β} (hf : ComputableIn {Z.oracle} f)
    (hg : ComputableIn {Z.oracle} g) : IsSigma Z 0 (fun x ↦ f x = g x) :=
  isSigma_zero_iff.mpr ⟨fun x ↦ decide (f x = g x),
    Primrec.eq.decide.computableIn.comp (hf.pair hg), fun _ ↦ by simp⟩

theorem relative_lt {f g : α → ℕ} (hf : ComputableIn {Z.oracle} f)
    (hg : ComputableIn {Z.oracle} g) : IsSigma Z 0 (fun x ↦ f x < g x) :=
  isSigma_zero_iff.mpr ⟨fun x ↦ decide (f x < g x),
    Primrec.nat_lt.decide.computableIn.comp (hf.pair hg), fun _ ↦ by simp⟩

theorem relative_le {f g : α → ℕ} (hf : ComputableIn {Z.oracle} f)
    (hg : ComputableIn {Z.oracle} g) : IsSigma Z 0 (fun x ↦ f x ≤ g x) :=
  isSigma_zero_iff.mpr ⟨fun x ↦ decide (f x ≤ g x),
    Primrec.nat_le.decide.computableIn.comp (hf.pair hg), fun _ ↦ by simp⟩

theorem relative_not {p : α → Prop} (hp : IsSigma Z 0 p) :
    IsSigma Z 0 (fun x ↦ ¬ p x) :=
  isPi_zero_iff.mp (isPi_not_iff.mpr hp)

/-- A total c.e. relation has a total selector computable in the same oracle.
The codomain can itself be a tuple of witnesses. -/
theorem relative_selector {p : α × β → Prop} (hp : IsSigma Z 1 p)
    (ht : ∀ x, ∃ y, p (x, y)) :
    ∃ f : α → β, ComputableIn {Z.oracle} f ∧ ∀ x, p (x, f x) := by
  have hr := rePredIn_singleton_oracle_iff_isSigma_one.mpr hp
  rw [Set.oracle_eq_indicator] at hr
  obtain ⟨s, hs, hd, hv⟩ := hr.exists_selector
  have hm (x : α) : (s x).Dom := (hd x).mpr (ht x)
  refine ⟨fun x ↦ (s x).get (hm x), ?_, fun x ↦ hv x _ (Part.get_mem (hm x))⟩
  rw [Set.oracle_eq_indicator]
  exact hs.of_eq_tot fun x ↦ Part.get_mem (hm x)

/-- A set c.e. in Z reduces to the jump of Z. -/
theorem ce_le_jump {X : Set ℕ} (h : IsSigma Z 1 (· ∈ X)) :
    X.oracle ≤ᵀ Z.jump.oracle :=
  (isSigma_one_iff_manyOneReducible_jump.mp h).turingReducible_oracle

theorem coce_le_jump {X : Set ℕ} (h : IsPi Z 1 (· ∈ X)) :
    X.oracle ≤ᵀ Z.jump.oracle := by
  have hc : Xᶜ.oracle ≤ᵀ Z.jump.oracle := ce_le_jump (isSigma_not_iff.mpr h)
  simpa only [compl_compl] using (Set.turingReducible_compl Xᶜ).trans hc

end Pi01Tour
