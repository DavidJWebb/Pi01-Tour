import Pi01Tour.Proposals

/-!
# Finite extensions with immunity requirements (Tour 6.6)

The bit p i x records nonmembership in Dᵢ. A requirement is active
while the prefix is consistent with Dᵢ being a subset of the real.
If padding with zeros would defeat an active requirement, do that.
Otherwise accept the generic proposal. We can reconstruct the active
list from the prefix, so no additional memory is needed.
-/

namespace Pi01Tour.Extension

abbrev Tests := ℕ → ℕ → Bool
abbrev Plan := ℕ → Str → Str

def active (p : Tests) (σ : Str) (i : ℕ) : Bool :=
  (List.range σ.length).all fun x ↦ p i x || σ.getD x false

def pad (σ τ : Str) := σ ++ List.replicate (τ.length - σ.length) false

def clash (p : Tests) (e : ℕ) (σ τ : Str) : Bool :=
  (List.range (e + 1)).any fun i ↦ active p σ i && !(active p (pad σ τ) i)

def step (p : Tests) (v : Plan) (e : ℕ) (σ : Str) : Str :=
  let τ := v e σ
  bif clash p e σ τ then pad σ τ else τ

/-- Perform n attempts to decide the same requirement. -/
def attempts (p : Tests) (v : Plan) (e : ℕ) (σ : Str) (n : ℕ) : Str :=
  Nat.rec σ (fun _ ρ ↦ step p v e ρ) n

def stage (p : Tests) (v : Plan) (n : ℕ) : Str :=
  Nat.rec [] (fun e σ ↦ attempts p v e σ (e + 2)) n

variable {p : Tests} {v : Plan} {e i n : ℕ} {σ τ ρ : Str}

theorem active_iff :
    active p σ i = true ↔ ∀ x (hx : x < σ.length), p i x = true ∨ σ[x] = true := by
  simp only [active, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  exact forall₂_congr fun x hx ↦ by simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hx]

theorem active_prefix (h : σ <+: τ) (ha : active p τ i = true) : active p σ i = true := by
  apply active_iff.mpr
  intro x hx
  rw [h.getElem hx]
  exact active_iff.mp ha x (hx.trans_le h.length_le)

theorem clash_iff : clash p e σ τ = true ↔
    ∃ i ≤ e, active p σ i = true ∧ active p (pad σ τ) i = false := by
  simp [clash]

def remaining (p : Tests) (e : ℕ) (σ : Str) :=
  (Finset.range (e + 1)).filter fun i ↦ active p σ i = true

theorem remaining_subset (h : σ <+: τ) : remaining p e τ ⊆ remaining p e σ := by
  intro i hi
  obtain ⟨he, ha⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨he, active_prefix h ha⟩

theorem rejection (h : clash p e σ τ = true) :
    (remaining p e (pad σ τ)).card < (remaining p e σ).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (remaining_subset (List.prefix_append _ _))).mpr
  obtain ⟨i, hi, ha, hn⟩ := clash_iff.mp h
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ha⟩,
    fun h' ↦ Bool.noConfusion (hn.symm.trans (Finset.mem_filter.mp h').2)⟩

/-- Active requirements at the end had no elements in this interval. -/
def Clear (p : Tests) (e : ℕ) (σ τ : Str) : Prop :=
  ∀ i ≤ e, active p τ i = true → ∀ x, σ.length ≤ x → x < τ.length → p i x = true

theorem clear_pad (h : σ.length ≤ τ.length) (ha : active p (pad σ τ) i = true)
    (x : ℕ) (hl : σ.length ≤ x) (hr : x < τ.length) : p i x = true := by
  have hx : x < (pad σ τ).length := by simp [pad]; omega
  refine (active_iff.mp ha x hx).resolve_right ?_
  simp only [pad, List.getElem_append_right hl, List.getElem_replicate]
  decide

theorem Clear.trans (h : Clear p e σ τ) (h' : Clear p e τ ρ) (hp : τ <+: ρ) :
    Clear p e σ ρ := by
  intro i hi ha x hl hr
  rcases lt_or_ge x τ.length with hx | hx
  · exact h i hi (active_prefix hp ha) x hl hx
  · exact h' i hi ha x hx hr

/-- Success persists through later attempts at the same stage. -/
def Success (e : ℕ) (σ τ : Str) : Prop :=
  Decides e τ ∧ ∃ x, σ.length ≤ x ∧ ∃ hx : x < τ.length, τ[x] = true

theorem Success.extend (h : Success e σ τ) (hp : τ <+: ρ) : Success e σ ρ := by
  obtain ⟨hd, x, hl, hx, ht⟩ := h
  exact ⟨hd.mono hp, x, hl, hx.trans_le hp.length_le, (hp.getElem hx).symm.trans ht⟩

theorem step_spec (hv : Valid e σ (v e σ)) :
    σ <+: step p v e σ ∧ Clear p e σ (step p v e σ) ∧
    (Success e σ (step p v e σ) ∨
      (remaining p e (step p v e σ)).card < (remaining p e σ).card) := by
  obtain ⟨⟨ρ, hp, he⟩, hd⟩ := hv
  have ht : σ <+: v e σ := he.symm ▸ hp.trans (List.prefix_append ρ [true])
  unfold step
  dsimp only
  cases h : clash p e σ (v e σ) with
  | true =>
    refine ⟨List.prefix_append _ _, fun i _ ha x hl hr ↦ ?_, Or.inr (rejection h)⟩
    apply clear_pad ht.length_le ha x hl
    have := ht.length_le
    change x < (pad σ (v e σ)).length at hr
    simp only [pad, List.length_append, List.length_replicate] at hr
    omega
  | false =>
    refine ⟨ht, fun i hi ha x hl hr ↦ ?_, Or.inl ⟨hd, ?_⟩⟩
    · apply clear_pad ht.length_le _ x hl hr
      apply Bool.eq_true_of_not_eq_false
      intro hn
      exact Bool.noConfusion (h.symm.trans
        (clash_iff.mpr ⟨i, hi, active_prefix ht ha, hn⟩))
    · rw [he]
      exact ⟨ρ.length, hp.length_le, by simp, by simp⟩

theorem attempts_spec (hv : ∀ e σ, Valid e σ (v e σ)) (p : Tests) (e : ℕ) (σ : Str)
    (n : ℕ) : σ <+: attempts p v e σ n ∧ Clear p e σ (attempts p v e σ n) ∧
    (Success e σ (attempts p v e σ n) ∨
      (remaining p e (attempts p v e σ n)).card + n ≤ (remaining p e σ).card) := by
  induction n with
  | zero =>
    exact ⟨List.prefix_refl _, fun _ _ _ _ hl hr ↦ (hr.not_ge hl).elim, Or.inr le_rfl⟩
  | succ n ih =>
    let τ := attempts p v e σ n
    obtain ⟨hp, hc, hs⟩ := ih
    obtain ⟨hp', hc', hs'⟩ := step_spec (p := p) (hv e τ)
    refine ⟨hp.trans hp', hc.trans hc' hp', ?_⟩
    rcases hs with hs | h
    · exact Or.inl (hs.extend hp')
    rcases hs' with ⟨hd, x, hl, hx⟩ | h'
    · exact Or.inl ⟨hd, x, hp.length_le.trans hl, hx⟩
    · right
      change (remaining p e (step p v e τ)).card + (n + 1) ≤ _
      change (remaining p e τ).card + n ≤ _ at h
      omega

theorem stage_spec (hv : ∀ e σ, Valid e σ (v e σ)) (p : Tests) (e : ℕ) :
    stage p v e <+: stage p v (e + 1) ∧ Clear p e (stage p v e) (stage p v (e + 1)) ∧
      Success e (stage p v e) (stage p v (e + 1)) := by
  obtain ⟨hp, hc, hs⟩ := attempts_spec hv p e (stage p v e) (e + 2)
  refine ⟨hp, hc, hs.resolve_right fun h ↦ ?_⟩
  have hle : (remaining p e (stage p v e)).card ≤ e + 1 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  omega

end Pi01Tour.Extension
