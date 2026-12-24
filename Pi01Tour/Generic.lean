import ClassicalComputabilityTheory.Prerequisites.Jump
import Pi01Tour.Dekker
import Papers.arxiv_2609_13297.PrefixCoding

/-!
# 1-genericity and the jump

We use the meet-or-avoid definition for arbitrary c.e. sets of strings.
The strings witnessing a given jump computation form a computable
family, uniformly indexable among the requirements for genericity.
-/

open scoped Computability
open Papers.arxiv_2609_13297 PaperLib.Computability
open TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single Encodable Denumerable

namespace Pi01Tour

/-- A real meets or avoids each c.e. set of binary strings. -/
def OneGeneric (A : Set ℕ) : Prop :=
  ∀ W : Set (List Bool), REPred (· ∈ W) →
    (∃ σ ∈ W, Set.ExtendsOraclePrefix σ A) ∨
      ∃ σ, Set.ExtendsOraclePrefix σ A ∧ ∀ τ, σ <+: τ → τ ∉ W

namespace Extension

abbrev Str := List Bool

def target (e : ℕ) (σ : Str) : Prop := toDyadicNat σ ∈ ceSet e

def Decides (e : ℕ) (σ : Str) : Prop :=
  (∃ τ, τ <+: σ ∧ target e τ) ∨ ∀ τ, σ <+: τ → ¬ target e τ

variable {e : ℕ} {σ τ : Str} {A : Set ℕ}

theorem Decides.mono (hd : Decides e σ) (h : σ <+: τ) : Decides e τ := by
  rcases hd with ⟨ρ, hp, hr⟩ | ha
  · exact Or.inl ⟨ρ, hp.trans h, hr⟩
  · exact Or.inr fun ρ hp ↦ ha ρ (h.trans hp)

theorem generic_of_decides (h : ∀ e, ∃ σ, Set.ExtendsOraclePrefix σ A ∧ Decides e σ) :
    OneGeneric A := by
  intro W hw
  have hre : REPred (· ∈ ofDyadicNat ⁻¹' W) :=
    isSigma_one_empty_iff_rePred.mp
      ((isSigma_one_empty_iff_rePred.mpr hw).preimage primrec_ofDyadicNat.computableIn)
  obtain ⟨e, he⟩ := rePred_iff_exists_ceSet.mp hre
  have he' (σ : Str) : target e σ ↔ σ ∈ W := by
    simp only [target, ← he, Set.mem_preimage, ofDyadicNat_toDyadicNat]
  obtain ⟨σ, hs, ⟨τ, ht, hm⟩ | hn⟩ := h e
  · exact Or.inl ⟨τ, (he' τ).mp hm, hs.of_isPrefix ht⟩
  · exact Or.inr ⟨σ, hs, fun τ ht hm ↦ hn τ ht ((he' τ).mpr hm)⟩

export Computability.JumpPrefix (answers halts primrec_halts halts_mono jump_iff_halts)

/-- Obtain the indices by applying s-m-n to the decidable relation. -/
theorem jump_indices :
    ∃ j : ℕ → ℕ, Computable j ∧ ∀ e σ, target (j e) σ ↔ halts e σ = true := by
  let R := {k : ℕ | halts k.unpair.1 (ofDyadicNat k.unpair.2) = true}
  have hr : REPred (· ∈ R) :=
    (primrec_halts.comp (Primrec.fst.comp Primrec.unpair)
      (primrec_ofDyadicNat.comp (Primrec.snd.comp Primrec.unpair))).to_comp.computablePred.to_re
  obtain ⟨c, hc⟩ := rePred_iff_exists_ceSet.mp hr
  let p := ofNat Nat.Partrec.Code c
  refine ⟨fun e ↦ encode (p.curry e),
    (Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const p) Primrec.id)).to_comp,
    fun e σ ↦ ?_⟩
  have he : Nat.pair e (toDyadicNat σ) ∈ R ↔ halts e σ = true := by simp [R]
  rw [hc, mem_ceSet_iff] at he
  simp only [target, mem_ceSet_iff, ofNat_encode, Nat.Partrec.Code.eval_curry]
  exact he

theorem jump_read {j : ℕ} (he : ∀ τ, target j τ ↔ halts e τ = true)
    (ha : Set.ExtendsOraclePrefix σ A) (hd : Decides j σ) :
    halts e σ = true ↔ e ∈ A.jump := by
  rw [jump_iff_halts]
  constructor
  · exact fun h ↦ ⟨σ.length, halts_mono (ha.isPrefix_oraclePrefix le_rfl) h⟩
  · rintro ⟨n, hn⟩
    rcases hd with ⟨τ, ht, hm⟩ | h
    · exact halts_mono ht ((he τ).mp hm)
    · let k := max σ.length n
      have hp := (A.extendsOraclePrefix_oraclePrefix n).isPrefix_oraclePrefix
        (show (A.oraclePrefix n).length ≤ k by simp [k])
      exact (h _ (ha.isPrefix_oraclePrefix (le_max_left _ n))
        ((he _).mpr (halts_mono hp hn))).elim

end Extension
end Pi01Tour
