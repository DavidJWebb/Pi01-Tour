import Pi01Tour.EventuallyDifferent
import Pi01Tour.Simulation
import PaperLib.Computability.TuringDegree.CEDegree

/-!
# The c.e. degrees (Tour §7)

We approximate the principal function of the immune set directly. For
a computable deadline g, any value that persists from stage g(n) onward
belongs to the immune set. The bound n ≤ x on the index of a value x
makes this a co-c.e. test. This also works in the degree argument in §11.
-/

open scoped Computability
open Filter Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open TauCeti.Approximation PaperLib.ArithmeticalHierarchy

namespace Pi01Tour

variable {Z C A B X : Set ℕ} {b : ℕ → ℕ → ℕ} {g f m : ℕ → ℕ}

def persistentValues (b : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : Set ℕ :=
  {x | ∃ n < x + 1, ∀ t, t < g n ∨ b t n = x}

theorem pi_one_persistentValues (hb : ComputableIn₂ {Z.oracle} b)
    (hg : ComputableIn {Z.oracle} g) : IsPi Z 1 (· ∈ persistentValues b g) := by
  have h : IsSigma Z 0 (fun q : (ℕ × ℕ) × ℕ ↦
      q.2 < g q.1.2 ∨ b q.2 q.1.2 = q.1.1) :=
    (relative_lt ComputableIn.snd (hg.comp (ComputableIn.snd.comp ComputableIn.fst))).or
      (relative_eq (hb.comp (ComputableIn.snd.pair
        (ComputableIn.snd.comp ComputableIn.fst))) (ComputableIn.fst.comp ComputableIn.fst))
  have hp : IsPi Z 1 (fun q : ℕ × ℕ ↦ ∀ t, t < g q.2 ∨ b t q.2 = q.1) :=
    isPi_succ_iff.mpr ⟨_, h, fun _ ↦ Iff.rfl⟩
  exact hp.exists_lt Primrec.succ.computableIn

theorem persistentValues_subset (hm : IsModulus b f m) (g : ℕ → ℕ) :
    persistentValues b g ⊆ Set.range f := by
  rintro x ⟨n, _, h⟩
  let t := max (g n) (m n)
  exact ⟨n, (hm n t (le_max_right _ _)).symm.trans
    ((h t).resolve_left (not_lt_of_ge (le_max_left _ _)))⟩

/-- A modulus for an increasing enumeration of an immune set dominates
every function computable in the immunity oracle. -/
theorem dominantIn_of_immune_range (hi : ImmuneIn Z X)
    (hf : StrictMono f) (hs : Set.range f ⊆ X) (hb : ComputableIn₂ {Z.oracle} b)
    (hm : IsModulus b f m) : DominantIn Z m := by
  intro g hg
  have hfin : (persistentValues b g).Finite := by
    by_contra h
    exact hi.2 _ (pi_one_persistentValues hb hg) h ((persistentValues_subset hm g).trans hs)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  apply lt_of_not_ge
  intro hle
  have hmem : f n ∈ persistentValues b g :=
    ⟨n, Nat.lt_succ_of_le (hf.id_le n), fun t ↦
      (lt_or_ge t (g n)).imp_right (fun h ↦ hm n t (hle.trans h))⟩
  exact hn.not_ge ((hf.id_le n).trans (hN hmem))

theorem high_of_relative_ce (hzc : Z.oracle ≤ᵀ C.oracle) (hc : IsSigma Z 1 (· ∈ C))
    (h : ComputesImmuneIn Z C) : Z.jump.jump.oracle ≤ᵀ C.jump.oracle := by
  obtain ⟨X, hx, hi⟩ := h
  have hp := computableIn_nth_of_turingReducible hi.1 hx
  obtain ⟨b, m, hb, hm, hmod⟩ := relative_modulus hzc hc hp
  apply high_of_dominantIn hzc hm
  apply dominantIn_of_immune_range hi (Nat.nth_strictMono (p := (· ∈ X)) hi.1) _ hb hmod
  rintro _ ⟨i, rfl⟩
  exact Nat.nth_mem_of_infinite (p := (· ∈ X)) hi.1 i

/-- Theorem 7.1, relativized. Here C is c.e. in Z and computes Z. -/
theorem relative_ce_iff (hzc : Z.oracle ≤ᵀ C.oracle) (hc : IsSigma Z 1 (· ∈ C)) :
    ComputesImmuneIn Z C ↔ C.jump.oracle ≡ᵀ Z.jump.jump.oracle :=
  ⟨fun h ↦ ⟨Set.turingReducible_jump_jump (ce_le_jump hc),
    high_of_relative_ce hzc hc h⟩, fun h ↦ (immuneDegreeIn_of_high hzc h.2).computes⟩

theorem computesImmune_iff_high_of_ce (hc : REPred (· ∈ C)) :
    ComputesImmune C ↔ HighAt 1 C :=
  ⟨high_of_relative_ce (Set.empty_turingReducible C.oracle)
    (isSigma_one_empty_iff_rePred.mpr hc), fun h ↦ (immuneDegree_of_high h).computes⟩

/-- Theorem 7.1 for an arbitrary representative of a c.e. degree. -/
theorem ce_degree_iff_high (ha : (TuringDegree.ofSet A).IsCE) :
    ImmuneDegree A ↔ HighAt 1 A := by
  obtain ⟨C, hc, he⟩ := ha
  have heq := TuringDegree.ofSet_eq_ofSet_iff.mp he
  refine ⟨fun h ↦ ?_, immuneDegree_of_high⟩
  have hh := (computesImmune_iff_high_of_ce hc).mp (h.computes.mono heq.2)
  exact hh.trans (Set.turingReducible_jump_jump heq.1)

/-- Theorem 1.5 (Turetsky), now a consequence of Theorem 7.1. -/
theorem low_ce_cannot_compute (ha : (TuringDegree.ofSet A).IsCE) (hl : A.Low) :
    ¬ ComputesImmune A := by
  intro h
  have hh := (ce_degree_iff_high ha).mp (computes_iff_contains.mp h)
  exact (∅ : Set ℕ).jump.not_jump_turingReducible (hh.trans hl.1)

/-- The special case C = 0' in the proof of Corollary 7.2. -/
theorem jump_computes_iff_low_two (hb : IsDelta ∅ 2 (· ∈ B)) :
    ComputesImmuneIn B (∅ : Set ℕ).jump ↔ LowAt 2 B := by
  have hk : IsSigma B 1 (· ∈ (∅ : Set ℕ).jump) :=
    lift_enumeration (Set.empty_turingReducible B.oracle) isSigma_one_jump
  have hle := isDelta_two_mem_iff_turingReducible_jump.mp hb
  exact ⟨high_of_relative_ce hle hk, fun h ↦ (immuneDegreeIn_of_high hle h).computes⟩

/-- Corollary 7.2. The conclusion also covers finite X by definition. -/
theorem low_vs_not_low_two (ha : A.Low) (hb : IsDelta ∅ 2 (· ∈ B))
    (hn : ¬ LowAt 2 B) (hx : IsPi A 1 (· ∈ X)) : ¬ ImmuneIn B X :=
  fun hi ↦ hn ((jump_computes_iff_low_two hb).mp
    ⟨X, (coce_le_jump hx).trans ha.1, hi⟩)

end Pi01Tour
