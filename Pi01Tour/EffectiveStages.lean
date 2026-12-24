import Pi01Tour.GenericLimit
import TauCeti.Computability.Partrec.List

/-!
# Computing finite approximations to the stages

At precision s use the current guesses for all membership questions,
and allow the extension search to inspect only the first s codes.
The two recursion bounds are fixed independently of all guesses.
-/

namespace Pi01Tour.Extension

def Effective (w : ℕ → Tests) : Prop :=
  Computable (fun q : ℕ × ℕ × ℕ ↦ w q.1 q.2.1 q.2.2)

variable {w : ℕ → Tests} {α : Type} [Primcodable α]

private theorem computable_all {b : α → ℕ} {f : α → ℕ → Bool}
    (hb : Computable b) (hf : Computable₂ f) :
    Computable (fun a ↦ (List.range (b a)).all (f a)) := by
  have h : Primrec (fun l : List Bool ↦ l.all id) := Primrec.list_all Primrec.id Primrec.snd
  simpa using h.to_comp.comp (Computable.list_map (Primrec.list_range.to_comp.comp hb) hf)

theorem computable_any {b : α → ℕ} {f : α → ℕ → Bool}
    (hb : Computable b) (hf : Computable₂ f) :
    Computable (fun a ↦ (List.range (b a)).any (f a)) := by
  have h : Primrec (fun l : List Bool ↦ l.any id) := Primrec.list_any Primrec.id Primrec.snd
  simpa using h.to_comp.comp (Computable.list_map (Primrec.list_range.to_comp.comp hb) hf)

theorem computable_active (hw : Effective w) {s i : α → ℕ} {σ : α → Str}
    (hs : Computable s) (hi : Computable i) (hσ : Computable σ) :
    Computable (fun a ↦ active (w (s a)) (σ a) (i a)) := by
  unfold Effective at hw
  apply computable_all (Primrec.list_length.to_comp.comp hσ)
  exact ((Primrec.dom_bool₂ or).to_comp.comp
    (hw.comp ((hs.comp Computable.fst).pair ((hi.comp Computable.fst).pair Computable.snd)))
    ((Primrec.list_getD false).to_comp.comp (hσ.comp Computable.fst) Computable.snd)).to₂

theorem computable_pad {σ τ : α → Str} (hσ : Computable σ) (hτ : Computable τ) :
    Computable (fun a ↦ pad (σ a) (τ a)) :=
  Computable.list_append.comp hσ (Primrec.list_replicate.to_comp.comp
    (Primrec.nat_sub.to_comp.comp (Primrec.list_length.to_comp.comp hτ)
      (Primrec.list_length.to_comp.comp hσ)) (Computable.const false))

theorem computable_clash (hw : Effective w) {s e : α → ℕ} {σ τ : α → Str}
    (hs : Computable s) (he : Computable e) (hσ : Computable σ) (hτ : Computable τ) :
    Computable (fun a ↦ clash (w (s a)) (e a) (σ a) (τ a)) := by
  apply computable_any (Computable.succ.comp he)
  exact ((Primrec.dom_bool₂ (fun x y ↦ x && !y)).to_comp.comp
    (computable_active hw (hs.comp Computable.fst) Computable.snd (hσ.comp Computable.fst))
    (computable_active hw (hs.comp Computable.fst) Computable.snd
      ((computable_pad hσ hτ).comp Computable.fst))).to₂

theorem computable_step (hw : Effective w) {s e : α → ℕ} {σ : α → Str}
    (hs : Computable s) (he : Computable e) (hσ : Computable σ) :
    Computable (fun a ↦ step (w (s a)) (propose (s a)) (e a) (σ a)) := by
  have ht : Computable (fun a ↦ propose (s a) (e a) (σ a)) :=
    primrec_propose.to_comp.comp ((hs.pair he).pair hσ)
  exact Computable.cond (computable_clash hw hs he hσ ht) (computable_pad hσ ht) ht

theorem computable_attempts (hw : Effective w) {s e n : α → ℕ} {σ : α → Str}
    (hs : Computable s) (he : Computable e) (hn : Computable n) (hσ : Computable σ) :
    Computable (fun a ↦ attempts (w (s a)) (propose (s a)) (e a) (σ a) (n a)) := by
  exact Computable.nat_rec hn hσ (computable_step hw (hs.comp Computable.fst)
    (he.comp Computable.fst) (Computable.snd.comp Computable.snd)).to₂

noncomputable def estimate (w : ℕ → Tests) (s n : ℕ) := stage (w s) (propose s) n

theorem computable_estimate (hw : Effective w) : Computable₂ (estimate w) := by
  have hstep : Computable₂ (fun q : ℕ × ℕ ↦ fun z : ℕ × Str ↦
      attempts (w q.1) (propose q.1) z.1 z.2 (z.1 + 2)) :=
    (computable_attempts hw (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
      (Computable.succ.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)).to₂
  exact Computable.nat_rec Computable.snd (Computable.const []) hstep

noncomputable def jumpGuess (w : ℕ → Tests) (j : ℕ → ℕ) (s e : ℕ) :=
  halts e (estimate w s (j e + 1))

theorem computable_jumpGuess (hw : Effective w) {j : ℕ → ℕ} (hj : Computable j) :
    Computable₂ (jumpGuess w j) :=
  primrec_halts.to_comp.comp Computable.snd ((computable_estimate hw).comp
    Computable.fst (Computable.succ.comp (hj.comp Computable.snd)))

end Pi01Tour.Extension
