import Pi01Tour.Basic
import PaperLib.Computability.TuringDegree.DeltaTwo

/-! # Computable selection for total c.e. relations -/

open scoped Computability
open TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem computable_of_empty {f : α → β} (h : ComputableIn {(∅ : Set ℕ).oracle} f) :
    Computable f := by
  rw [Set.oracle_empty] at h
  exact h.partrec_of_const

theorem sigma_zero_eq [DecidableEq β] {f g : α → β} (hf : Computable f) (hg : Computable g) :
    IsSigma ∅ 0 (fun x ↦ f x = g x) := by
  refine isSigma_zero_iff.mpr ⟨fun x ↦ decide (f x = g x), ?_, fun _ ↦ by simp⟩
  exact (Primrec.eq.decide.to_comp.comp hf hg).computableIn

theorem sigma_zero_lt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    IsSigma ∅ 0 (fun x ↦ f x < g x) :=
  isSigma_zero_iff.mpr ⟨fun x ↦ decide (f x < g x),
    (Primrec.nat_lt.decide.to_comp.comp hf hg).computableIn, fun _ ↦ by simp⟩

theorem sigma_zero_le {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    IsSigma ∅ 0 (fun x ↦ f x ≤ g x) :=
  isSigma_zero_iff.mpr ⟨fun x ↦ decide (f x ≤ g x),
    (Primrec.nat_le.decide.to_comp.comp hf hg).computableIn, fun _ ↦ by simp⟩

/-- Search for an output and a stage witnessing its admissibility at the same time.
The resulting output need not be the least admissible one. -/
theorem computable_selector {p : α × ℕ → Prop} (hp : IsSigma ∅ 1 p)
    (ht : ∀ x, ∃ y, p (x, y)) :
    ∃ f : α → ℕ, Computable f ∧ ∀ x, p (x, f x) := by
  obtain ⟨b, hb, he⟩ := isSigma_one_iff.mp hp
  let c (x : α) (m : ℕ) := b ((x, m.unpair.1), m.unpair.2)
  have hc : Computable₂ c := by
    have hu : Computable (fun q : α × ℕ ↦ q.2.unpair) :=
      Primrec.unpair.to_comp.comp Computable.snd
    exact (computable_of_empty hb).comp
      ((Computable.fst.pair (Computable.fst.comp hu)).pair (Computable.snd.comp hu))
  have hx (x : α) : ∃ m, c x m = true := by
    obtain ⟨y, hy⟩ := ht x
    obtain ⟨s, hs⟩ := (he (x, y)).mp hy
    exact ⟨Nat.pair y s, by simpa [c] using hs⟩
  have hs : Computable (fun x ↦ Nat.find (hx x)) := by
    refine (Partrec.rfind hc.partrec.to₂).of_eq_tot ?_
    intro x
    exact Nat.mem_rfind.mpr ⟨by simp [Nat.find_spec (hx x)], fun {m} hm ↦
      by simp [Bool.eq_false_iff.mpr (Nat.find_min (hx x) hm)]⟩
  refine ⟨fun x ↦ (Nat.find (hx x)).unpair.1,
    Computable.fst.comp (Primrec.unpair.to_comp.comp hs), fun x ↦ ?_⟩
  exact (he _).mpr ⟨(Nat.find (hx x)).unpair.2, Nat.find_spec (hx x)⟩

end Pi01Tour
