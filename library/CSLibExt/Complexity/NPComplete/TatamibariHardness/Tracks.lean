/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Nand

/-!
# Blocks with deterministic input and output lists

To stack operations on several wires, record both lists of contacts as functions of
a common input. Only the top list needs to recover this input. The bottom list may,
for example, carry a NAND of two of the bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- The possible contact pairs of `p` are indexed by the inputs satisfying `P`.
All such inputs use the same positions and are determined by their upper contacts. -/
structure Drives {α : Type} (p : Block) (P : α → Prop) (u v : α → Contacts) : Prop where
  realizes : p.Realizes (fun i o => ∃ a, P a ∧ i = u a ∧ o = v a)
  fixed : ∀ a b, P a → P b → (u a).map Option.isSome = (u b).map Option.isSome
  unique : ∀ a b, P a → P b → u a = u b → a = b

namespace Drives

variable {α β : Type} {p q : Block} {P : α → Prop} {Q : β → Prop}
  {u v : α → Contacts} {i o : β → Contacts}

/-- The two contact lists for any allowed input both have the width of the block. -/
theorem lengths (hp : p.Drives P u v) {a : α} (ha : P a) :
    (u a).length = p.width ∧ (v a).length = p.width :=
  hp.realizes.lengths _ _ ⟨a, ha, rfl, rfl⟩

/-- Stack equal-width blocks when `f` sends each allowed input to an allowed input
of the second block and identifies the two lists of intermediate contacts. -/
theorem stack (hp : p.Drives P u v) (hq : q.Drives Q i o) (hw : p.width = q.width)
    (f : α → β) (hf : ∀ a, P a → Q (f a)) (he : ∀ a, P a → v a = i (f a)) :
    (p.stack q).Drives P u (fun a => o (f a)) where
  fixed := hp.fixed
  unique := hp.unique
  realizes := by
    have h := hp.realizes.stack hq.realizes hw (by
      rintro _ _ _ _ ⟨a, ha, rfl, rfl⟩ ⟨b, hb, rfl, rfl⟩
      rw [he a ha]
      exact hq.fixed _ _ (hf a ha) hb)
    apply h.congr
    intro l r
    constructor
    · rintro ⟨_, ⟨a, ha, rfl, rfl⟩, b, hb, e, rfl⟩
      have eq := hq.unique _ _ (hf a ha) hb ((he a ha).symm.trans e)
      exact ⟨a, ha, rfl, congrArg o eq.symm⟩
    · rintro ⟨a, ha, rfl, rfl⟩
      exact ⟨_, ⟨a, ha, rfl, rfl⟩, f a, hf a ha, he a ha, rfl⟩

/-- Equal-height blocks in parallel take independent inputs. -/
theorem beside (hp : p.Drives P u v) (hq : q.Drives Q i o) (hh : p.height = q.height) :
    (p.beside q).Drives (fun a : α × β => P a.1 ∧ Q a.2)
      (fun a => u a.1 ++ i a.2) (fun a => v a.1 ++ o a.2) where
  fixed := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb⟩ ⟨hc, hd⟩
    simp only [List.map_append, hp.fixed a c ha hc, hq.fixed b d hb hd]
  unique := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb⟩ ⟨hc, hd⟩ e
    have hl := (hp.lengths ha).1.trans (hp.lengths hc).1.symm
    obtain ⟨e₁, e₂⟩ := List.append_inj e hl
    exact Prod.ext (hp.unique a c ha hc e₁) (hq.unique b d hb hd e₂)
  realizes := by
    apply (hp.realizes.beside hq.realizes hh).congr
    intro l r
    constructor
    · rintro ⟨_, _, _, _, ⟨a, ha, rfl, rfl⟩, ⟨b, hb, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨(a, b), ⟨ha, hb⟩, rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩
      exact ⟨_, _, _, _, ⟨a, ha, rfl, rfl⟩, ⟨b, hb, rfl, rfl⟩, rfl, rfl⟩

/-- Change the input representation by a bijection on the allowed inputs preserving
both lists of contacts. -/
theorem reindex (hp : p.Drives P u v) (f : β → α)
    (hf : ∀ b, Q b → P (f b)) (surj : ∀ a, P a → ∃ b, Q b ∧ f b = a)
    (inj : ∀ b c, Q b → Q c → f b = f c → b = c)
    (hi : ∀ b, Q b → u (f b) = i b) (ho : ∀ b, Q b → v (f b) = o b) :
    p.Drives Q i o where
  fixed b c hb hc := by rw [← hi b hb, ← hi c hc]; exact hp.fixed _ _ (hf b hb) (hf c hc)
  unique b c hb hc e := inj _ _ hb hc (hp.unique _ _ (hf b hb) (hf c hc)
    ((hi b hb).trans (e.trans (hi c hc).symm)))
  realizes := by
    apply hp.realizes.congr
    intro l r
    constructor
    · rintro ⟨a, ha, rfl, rfl⟩
      obtain ⟨b, hb, rfl⟩ := surj a ha
      exact ⟨b, hb, hi b hb, ho b hb⟩
    · rintro ⟨b, hb, rfl, rfl⟩
      exact ⟨f b, hf b hb, (hi b hb).symm, (ho b hb).symm⟩

/-- Change only the contact expressions, by equality on allowed inputs. -/
theorem congr (hp : p.Drives P u v) {u' v' : α → Contacts}
    (hu : ∀ a, P a → u a = u' a) (hv : ∀ a, P a → v a = v' a) :
    p.Drives P u' v' :=
  hp.reindex id (fun _ ha => ha) (fun a ha => ⟨a, ha, rfl⟩) (fun _ _ _ _ e => e) hu hv

/-- On a single row, padding with blank columns preserves the allowed inputs. -/
theorem padRow (hp : p.Drives P u v) (hh : p.height = 1) (l r : ℕ) :
    (p.padRow l r).Drives P (fun a => padContacts l r (u a)) (fun a => padContacts l r (v a)) where
  fixed a b ha hb := by simp only [padContacts, List.map_append, hp.fixed _ _ ha hb]
  unique a b ha hb e := by
    apply hp.unique a b ha hb
    simpa [padContacts] using e
  realizes := by
    apply (hp.realizes.padRow hh l r).congr
    intro x y
    constructor
    · rintro ⟨_, _, ⟨a, ha, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨a, ha, rfl, rfl⟩
      exact ⟨_, _, ⟨a, ha, rfl, rfl⟩, rfl, rfl⟩

end Drives

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
