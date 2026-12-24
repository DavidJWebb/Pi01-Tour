import PaperLib.Computability.TuringDegree.MindChange

/-!
# Counting changes in a staged computation

A nondecreasing natural number that increases at each change bounds
the number of revisions. When a changing input feeds a second
approximation, use lexicographic order on their two counters.
-/

open PaperLib.Approximation

namespace Pi01Tour

variable {α β : Type} {u : ℕ → α} {v : ℕ → β} {n m : ℕ}

def ChangesAtMost (u : ℕ → α) (n : ℕ) : Prop :=
  ∃ r : ℕ → ℕ, ∀ s, r s ≤ n ∧ r s ≤ r (s + 1) ∧
    (r s = r (s + 1) → u s = u (s + 1))

namespace ChangesAtMost

theorem const (a : α) : ChangesAtMost (fun _ ↦ a) 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, le_rfl, fun _ ↦ rfl⟩⟩

theorem mono (h : ChangesAtMost u n) (hle : n ≤ m) : ChangesAtMost u m := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun s ↦ ⟨(hr s).1.trans hle, (hr s).2⟩⟩

theorem map (h : ChangesAtMost u n) (f : α → β) :
    ChangesAtMost (fun s ↦ f (u s)) n := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun s ↦ ⟨(hr s).1, (hr s).2.1, fun he ↦ congrArg f ((hr s).2.2 he)⟩⟩

theorem pair (h : ChangesAtMost u n) (k : ChangesAtMost v m) :
    ChangesAtMost (fun s ↦ (u s, v s)) (n + m) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨p, hp⟩ := k
  refine ⟨fun s ↦ r s + p s, fun s ↦ ⟨Nat.add_le_add (hr s).1 (hp s).1,
    Nat.add_le_add (hr s).2.1 (hp s).2.1, fun he ↦ ?_⟩⟩
  have := (hr s).2.1
  have := (hp s).2.1
  dsimp only at he
  exact Prod.ext ((hr s).2.2 (by omega)) ((hp s).2.2 (by omega))

/-- Each change of argument starts a fresh block of m+1 possible counter values. -/
theorem bind (h : ChangesAtMost u n) {g : ℕ → α → β}
    (k : ∀ a, ChangesAtMost (fun s ↦ g s a) m) :
    ChangesAtMost (fun s ↦ g s (u s)) (n * (m + 1) + m) := by
  obtain ⟨r, hr⟩ := h
  choose p hp using k
  refine ⟨fun s ↦ r s * (m + 1) + p (u s) s, fun s ↦
    ⟨Nat.add_le_add (Nat.mul_le_mul_right _ (hr s).1) (hp _ s).1, ?_⟩⟩
  dsimp only
  rcases (hr s).2.1.eq_or_lt with he | hl
  · rw [he, (hr s).2.2 he]
    exact ⟨Nat.add_le_add_left (hp _ s).2.1 _, fun h' ↦ (hp _ s).2.2 (Nat.add_left_cancel h')⟩
  · have ht : r s * (m + 1) + p (u s) s < r (s + 1) * (m + 1) := by
      have hn := Nat.mul_le_mul_right (m + 1) hl
      rw [Nat.succ_mul] at hn
      have := (hp (u s) s).1
      omega
    exact ⟨by omega, fun h' ↦ by omega⟩

theorem of_bool {f : ℕ → Bool} (h : Monotone f) : ChangesAtMost f 1 := by
  refine ⟨fun s ↦ (f s).toNat, fun s ↦ ?_⟩
  have he := Bool.le_iff_imp.mp (h (Nat.le_succ s))
  cases h₀ : f s <;> cases h₁ : f (s + 1) <;> simp_all

theorem of_bound {f : ℕ → α → β} {b : α → ℕ} (h : HasMindChangeBound f b) (x : α) :
    ChangesAtMost (fun s ↦ f s x) (b x) := by
  refine ⟨fun s ↦ mindChangesUpTo f s x, fun s ↦ ⟨h x s,
    monotone_mindChangesUpTo f x (Nat.le_succ _), fun he ↦ ?_⟩⟩
  by_contra hh
  have hx : s ∈ mindChangeStages f x := Ne.symm hh
  dsimp only at he
  rw [mindChangesUpTo_succ, Set.indicator_of_mem hx, Pi.one_apply] at he
  omega

theorem count_le {f : ℕ → α → β} {x : α} (h : ChangesAtMost (fun s ↦ f s x) n) (t : ℕ) :
    mindChangesUpTo f t x ≤ n := by
  obtain ⟨r, hr⟩ := h
  suffices mindChangesUpTo f t x ≤ r t from this.trans (hr t).1
  induction t with
  | zero => simp
  | succ s ih =>
    rw [mindChangesUpTo_succ]
    by_cases he : s ∈ mindChangeStages f x
    · have hlt := lt_of_le_of_ne (hr s).2.1 fun hh ↦ he ((hr s).2.2 hh).symm
      rw [Set.indicator_of_mem he, Pi.one_apply]
      omega
    · rw [Set.indicator_of_notMem he, add_zero]
      exact ih.trans (hr s).2.1

end ChangesAtMost
end Pi01Tour
