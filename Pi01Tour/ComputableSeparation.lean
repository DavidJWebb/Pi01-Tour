import Pi01Tour.Search

/-!
# Computable separation

Search for the first evidence that x belongs to the outer set or
lies outside the inner set. This is used for the degree observations
in §3 and the refinement of Theorem 8.4.
-/

open TauCeti.ArithmeticalHierarchy

namespace Pi01Tour

variable {P W : Set ℕ}

/-- Interpolate a computable set between a co-c.e. set and a c.e. superset. -/
theorem computable_between (hp : IsPi ∅ 1 (· ∈ P)) (hw : IsSigma ∅ 1 (· ∈ W))
    (hs : P ⊆ W) : ∃ R : Set ℕ, ComputablePred (· ∈ R) ∧ P ⊆ R ∧ R ⊆ W := by
  let p (q : ℕ × ℕ) := (q.2 = 0 ∧ q.1 ∉ P) ∨ (q.2 = 1 ∧ q.1 ∈ W)
  have he : IsSigma ∅ 1 p :=
    ((sigma_zero_eq Computable.snd (Computable.const 0)).one_of_zero.and
      ((isSigma_not_iff.mpr hp).preimage ComputableIn.fst)).or
      ((sigma_zero_eq Computable.snd (Computable.const 1)).one_of_zero.and
        (hw.preimage ComputableIn.fst))
  have hex (x : ℕ) : ∃ y, p (x, y) := by
    by_cases h : x ∈ P
    · exact ⟨1, Or.inr ⟨rfl, hs h⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  obtain ⟨f, hf, h⟩ := computable_selector he hex
  refine ⟨{x | f x = 1}, (Primrec.eq.decide.to_comp.comp hf
    (Computable.const 1)).computablePred, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact ((h x).resolve_left (fun h' ↦ h'.2 hx)).1
  · exact ((h x).resolve_left (fun h' ↦ Nat.zero_ne_one (h'.1.symm.trans hx))).2

theorem exists_coce_subset_of_not_immune (hi : P.Infinite) (hn : ¬ Pi01Immune P) :
    ∃ Q : Set ℕ, IsPi ∅ 1 (· ∈ Q) ∧ Q.Infinite ∧ Q ⊆ P :=
  Classical.byContradiction fun h ↦ hn ⟨hi, fun Q hq hqi hs ↦ h ⟨Q, hq, hqi, hs⟩⟩

end Pi01Tour
