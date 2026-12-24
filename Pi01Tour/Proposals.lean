import Pi01Tour.Generic
import Pi01Tour.Changes

/-!
# Proposing a generic extension

A search examines codes for a suffix and a halting time in numerical
order. Once a witness is found it is never replaced. Before that the
proposed suffix is empty. Append a one to either proposal.
-/

open Filter Encodable Denumerable Nat.Partrec
open Papers.arxiv_2609_13297 PaperLib.Computability

namespace Pi01Tour.Extension

variable {e s t k : ℕ} {σ : Str}

noncomputable def test (e : ℕ) (σ : Str) (k : ℕ) : Bool :=
  (Code.evaln k.unpair.2 (ofNat Code e)
    (toDyadicNat (σ ++ ofDyadicNat k.unpair.1))).isSome

noncomputable def search (s e : ℕ) (σ : Str) : Option ℕ :=
  (List.range s).find? (test e σ)

def extend (σ : Str) (o : Option ℕ) : Str :=
  (σ ++ (o.map (fun k ↦ ofDyadicNat k.unpair.1)).getD []) ++ [true]

noncomputable def propose (s e : ℕ) (σ : Str) := extend σ (search s e σ)

theorem primrec_propose : Primrec (fun q : (ℕ × ℕ) × Str ↦ propose q.1.1 q.1.2 q.2) := by
  have ht : Primrec₂ (fun q : (ℕ × ℕ) × Str ↦ test q.1.2 q.2) := by
    have hu : Primrec (fun p : ((ℕ × ℕ) × Str) × ℕ ↦ p.2.unpair) :=
      Primrec.unpair.comp Primrec.snd
    exact Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (((Primrec.snd.comp hu).pair ((Primrec.ofNat Code).comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
        (primrec_toDyadicNat.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
          (primrec_ofDyadicNat.comp (Primrec.fst.comp hu))))))
  have hf := Primrec.list_find? (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ht
  exact Primrec.list_append.comp (Primrec.list_append.comp Primrec.snd
    (Primrec.option_getD.comp (Primrec.option_map hf
      (primrec_ofDyadicNat.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).to₂) (Primrec.const []))) (Primrec.const [true])

theorem search_stays (h : search s e σ = some k) (hst : s ≤ t) :
    search t e σ = some k := by
  have hp : List.range s <+: List.range t := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [List.range_add]
    exact List.prefix_append _ _
  exact hp.find?_eq_some h

theorem propose_changes (e : ℕ) (σ : Str) :
    ChangesAtMost (fun s ↦ propose s e σ) 1 := by
  suffices ChangesAtMost (fun s ↦ search s e σ) 1 from this.map (extend σ)
  refine ⟨fun s ↦ (search s e σ).isSome.toNat, fun s ↦ ?_⟩
  dsimp only
  cases h : search s e σ with
  | none => cases search (s+1) e σ <;> simp
  | some k => simp [search_stays h (Nat.le_succ s)]

theorem target_extension_iff :
    (∃ τ, σ <+: τ ∧ target e τ) ↔ ∃ k, test e σ k = true := by
  constructor
  · rintro ⟨τ, ⟨ρ, rfl⟩, ht⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (mem_ceSet_iff.mp ht)
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp hy
    refine ⟨Nat.pair (toDyadicNat ρ) s, ?_⟩
    simp only [test, Nat.unpair_pair, ofDyadicNat_toDyadicNat]
    exact Option.isSome_iff_exists.mpr ⟨y, Option.mem_def.mp hs⟩
  · rintro ⟨k, hk⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨σ ++ ofDyadicNat k.unpair.1, List.prefix_append _ _,
      mem_ceSet_iff.mpr (Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound (Option.mem_def.mpr hy)⟩)⟩

def Valid (e : ℕ) (σ τ : Str) : Prop :=
  (∃ ρ, σ <+: ρ ∧ τ = ρ ++ [true]) ∧ Decides e τ

theorem exists_proposal (e : ℕ) (σ : Str) :
    ∃ τ, Valid e σ τ ∧ ∀ᶠ s in atTop, propose s e σ = τ := by
  by_cases h : ∃ k, test e σ k = true
  · obtain ⟨k, hk⟩ := h
    have hn : search (k + 1) e σ ≠ Option.none :=
      fun he ↦ List.find?_eq_none.mp he k (List.mem_range.mpr (Nat.lt_succ_self _)) hk
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hn
    have ht := List.find?_some hm
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
    let ρ := σ ++ ofDyadicNat m.unpair.1
    have hr : target e ρ :=
      mem_ceSet_iff.mpr (Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound (Option.mem_def.mpr hy)⟩)
    refine ⟨ρ ++ [true], ⟨⟨ρ, List.prefix_append _ _, rfl⟩,
      Or.inl ⟨ρ, List.prefix_append _ _, hr⟩⟩, ?_⟩
    filter_upwards [eventually_ge_atTop (k + 1)] with s hs
    simp [propose, search_stays hm hs, extend, ρ]
  · have hd : Decides e σ := Or.inr fun τ hp ht ↦ h (target_extension_iff.mp ⟨τ, hp, ht⟩)
    refine ⟨σ ++ [true], ⟨⟨σ, List.prefix_refl _, rfl⟩, hd.mono (List.prefix_append _ _)⟩,
      Eventually.of_forall fun s ↦ ?_⟩
    have he : search s e σ = Option.none := List.find?_eq_none.mpr fun k _ hk ↦ h ⟨k, hk⟩
    simp [propose, he, extend]

end Pi01Tour.Extension
