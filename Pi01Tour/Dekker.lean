import Pi01Tour.Basic
import TauCeti.Computability.Primrec.Bitwise

/-!
# Restricting a Dekker set to selected lengths (Tour §4)

The length map on all strings has computably bounded fibers. On the prefixes
of any one real it is also injective. Both facts are used in Theorem 4.1.
-/

open scoped Computability
open Papers.arxiv_2609_13297 TauCeti.ArithmeticalHierarchy
open PaperLib.Computability

namespace Pi01Tour

def codeLen (k : ℕ) : ℕ := (ofDyadicNat k).length

theorem primrec_codeLen : Primrec codeLen :=
  Primrec.list_length.comp primrec_ofDyadicNat

def codeBound (n : ℕ) : ℕ := 2 ^ (n + 1)

theorem primrec_codeBound : Primrec codeBound :=
  Primrec.nat_pow.comp (Primrec.const 2) Primrec.succ

theorem code_lt_bound (k : ℕ) : k < codeBound (codeLen k) := by
  have h := toDyadicNat_succ_lt_two_pow_length_succ (ofDyadicNat k)
  rw [toDyadicNat_ofDyadicNat] at h
  exact (Nat.lt_succ_self k).trans h

variable {Z A B P : Set ℕ}

theorem pi_one_lengths (hP : IsPi Z 1 (· ∈ P)) :
    IsPi Z 1 (· ∈ codeLen '' P) :=
  hP.image_of_computable_bound primrec_codeLen.computableIn
    primrec_codeBound.computableIn code_lt_bound

theorem infinite_lengths (hs : P ⊆ prefixSet A) (hi : P.Infinite) :
    (codeLen '' P).Infinite := by
  apply hi.image
  intro k hk l hl he
  have ek : Nat.nth (· ∈ prefixSet A) (codeLen k) = k :=
    nth_prefixSet_length_ofDyadicNat (hs hk)
  rw [he] at ek
  exact ek.symm.trans (nth_prefixSet_length_ofDyadicNat (hs hl))

/-- The code of the unique prefix of A of length n. -/
noncomputable def prefixCode (A : Set ℕ) (n : ℕ) : ℕ := toDyadicNat (A.oraclePrefix n)

@[simp] theorem codeLen_prefixCode (A : Set ℕ) (n : ℕ) :
    codeLen (prefixCode A n) = n := by simp [codeLen, prefixCode]

theorem prefixCode_mem (A : Set ℕ) (n : ℕ) : prefixCode A n ∈ prefixSet A := by
  rw [prefixSet_eq_range]
  exact ⟨n, rfl⟩

/-- Keep the prefixes of A whose lengths lie in B. -/
def selectedPrefixes (A B : Set ℕ) : Set ℕ := {k ∈ prefixSet A | codeLen k ∈ B}

theorem selectedPrefixes_subset (A B : Set ℕ) : selectedPrefixes A B ⊆ prefixSet A :=
  fun _ hk ↦ hk.1

theorem lengths_selectedPrefixes (A B : Set ℕ) : codeLen '' selectedPrefixes A B = B := by
  ext n
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk.2
  · intro hn
    exact ⟨prefixCode A n, ⟨prefixCode_mem A n, by simpa using hn⟩, codeLen_prefixCode A n⟩

theorem infinite_selectedPrefixes (A : Set ℕ) (hi : B.Infinite) :
    (selectedPrefixes A B).Infinite := by
  apply Set.Infinite.of_image codeLen
  rwa [lengths_selectedPrefixes]

theorem selectedPrefixes_equiv (h : B.oracle ≤ᵀ A.oracle) (hi : B.Infinite) :
    (selectedPrefixes A B).oracle ≡ᵀ A.oracle := by
  refine ⟨?_, turingReducible_of_subset_prefixSet (selectedPrefixes_subset A B)
    (infinite_selectedPrefixes A hi)⟩
  have hb := computablePredIn_singleton_iff_turingReducible_oracle.mpr h
  exact computablePredIn_singleton_iff_turingReducible_oracle.mp
    ((computablePredIn_prefixSet A).and (hb.preimage primrec_codeLen.computableIn))

theorem ImmuneIn.selected (h : ImmuneIn Z B) (A : Set ℕ) :
    ImmuneIn Z (selectedPrefixes A B) := by
  refine ⟨infinite_selectedPrefixes A h.1, ?_⟩
  intro P hp hi hs
  have hs' := hs.trans (selectedPrefixes_subset A B)
  apply h.2 _ (pi_one_lengths hp) (infinite_lengths hs' hi)
  rintro _ ⟨k, hk, rfl⟩
  exact (hs hk).2

/-- Theorem 4.1, with the immunity oracle left arbitrary. -/
theorem ComputesImmuneIn.exists_subset_prefixSet (h : ComputesImmuneIn Z A) :
    ∃ C : Set ℕ, C ⊆ prefixSet A ∧ C.oracle ≡ᵀ A.oracle ∧ ImmuneIn Z C := by
  obtain ⟨B, hBA, hB⟩ := h
  exact ⟨selectedPrefixes A B, selectedPrefixes_subset A B,
    selectedPrefixes_equiv hBA hB.1, hB.selected A⟩

theorem computes_iff_contains : ComputesImmuneIn Z A ↔ ImmuneDegreeIn Z A := by
  refine ⟨fun h ↦ ?_, ImmuneDegreeIn.computes⟩
  obtain ⟨C, _, he, hi⟩ := h.exists_subset_prefixSet
  exact ⟨C, he, hi⟩

theorem ImmuneDegreeIn.mono (h : ImmuneDegreeIn Z A) (hAB : A.oracle ≤ᵀ B.oracle) :
    ImmuneDegreeIn Z B :=
  computes_iff_contains.mp (h.computes.mono hAB)

end Pi01Tour
