/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortChildrenMachine
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestPrefixFrames

@[expose] public section

/-! # Short children with a preserved immutable context -/

namespace Cslib.Complexity.ClosestShortChildrenWithContext

open Turing MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open ClosestValidityTools
open DepthFirst (frames)
open ClosestShortChildren (children framed)

set_option autoImplicit false

/- The ordinary generator and a context pass sharing its framed-output tape. -/
inductive K | gen (k : ClosestShortChildren.K) | pre (k : ClosestPrefixFrames.K)
  deriving DecidableEq, Fintype

/- Complete the already checked generator, then prefix each pending payload. -/
inductive Lab | gen (l : ClosestShortChildren.Lab) | pre (l : ClosestPrefixFrames.Lab)
  deriving DecidableEq, Fintype

/- The immutable caller context. -/
abbrev contextStack : K := .pre .context
/- The complete outer frame word ready to transfer to the pending worklist. -/
abbrev outputStack : K := .pre .output

/- The initial label of the context-aware generator. -/
abbrev start : Lab := .gen .copy
/- The successful exit of the context-aware generator. -/
abbrev done : Lab := .pre .good

def genEmb : SEmb (fun _ : ClosestShortChildren.K => Bool) (fun _ : K => Bool) where
  e := K.gen
  inj _ _ h := K.gen.inj h
  ι _ := Equiv.refl Bool

def prefixEmb : SEmb (fun _ : ClosestPrefixFrames.K => Bool) (fun _ : K => Bool) where
  e := fun k => if k = .input then .gen .output else .pre k
  inj a b h := by
    by_cases ha : a = .input <;> by_cases hb : b = .input <;> simp_all
  ι _ := Equiv.refl Bool

def genLabel : ClosestShortChildren.Lab → Lab
  | .done => .pre .loop
  | l => .gen l

/- No copy is needed between components: the prefix pass consumes the generator's output tape. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .gen l => mapS genEmb genLabel (ClosestShortChildren.prog l)
  | .pre l => mapS prefixEmb Lab.pre (ClosestPrefixFrames.prog l)

private theorem embeds_gen : Embeds genEmb genLabel ClosestShortChildren.prog prog := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem embeds_prefix : Embeds prefixEmb Lab.pre ClosestPrefixFrames.prog prog :=
  fun _ => Or.inl rfl

/- Layout of the preserved inputs, intermediate child-frame word and final output suffix. -/
def st (m w c p o : List Bool) (r : ℕ) : K → List Bool
  | .gen k => ClosestShortChildren.initial m w r p k
  | .pre k => ClosestPrefixFrames.initial [] c o k

/- The clean call convention; the context may be empty. -/
abbrev initial (m w c : List Bool) (r : ℕ) (o : List Bool) : K → List Bool := st m w c [] o r

/- The exact ordered contextual child payloads before the outer `DepthFirst.frames` framing. -/
def contextualChildren (row : List ℕ) (m c : List Bool) (r : ℕ) : List (List Bool) :=
  (children row m r).map (c ++ ·)

/- Budget for generation plus one pass over the emitted frames. The context cost is charged at
most three times per mask position, once per possible child. -/
def bound (w n r ctx : ℕ) : ℕ :=
  ClosestShortChildren.bound w n r +
    (4 * (3 * n * (4 * w + 2 * r + 3)) + (5 * ctx + 3) * (3 * n) + 2)

/- The checked result is already in the DepthFirst runner's file format: each pending payload is
`ctx ++ delimit (bitEncode movedRow) ++ replicate r true`, with one outer frame per child.
All inputs, including `ctx`, survive, all private tapes end empty, and older output is retained. -/
theorem run (m : List Bool) (row : List ℕ) (c : List Bool) (r : ℕ) (o : List Bool) (v : Bool)
    (hm : m.length = row.length) :
    let w := bitEncode row
    ∃ v', RunLe prog (bound w.length m.length r c.length) ⟨some start, v, initial m w c r o⟩
      ⟨some done, v', initial m w c r (frames (contextualChildren row m c r) ++ o)⟩ := by
  let w := bitEncode row
  let xs := children row m r
  let p := frames xs
  have hp : p = framed row 0 m r := rfl
  have h₁ := ClosestShortChildren.run m row r [] v hm
  simp only [List.append_nil, ← hp] at h₁
  have hg := embed_to (M := prog) embeds_gen h₁
    (s := initial m w c r o) (q := st m w c p o r)
    (by intro k; simp [genEmb, st, w])
    (by intro k; simp [genEmb, st, w])
    (by intro k hk; cases k with | gen j => exact (hk j rfl).elim | pre j => rfl)
  obtain ⟨v', hr⟩ := ClosestPrefixFrames.run xs c o false
  let o' := frames (contextualChildren row m c r) ++ o
  have hf := embed_to (M := prog) embeds_prefix hr
    (s := st m w c p o r) (q := initial m w c r o')
    (by intro k; cases k <;> simp [prefixEmb, st, ClosestShortChildren.st,
      ClosestPrefixFrames.st, p])
    (by intro k; cases k <;> simp [prefixEmb, st, ClosestShortChildren.st,
      ClosestPrefixFrames.st, o', contextualChildren, xs])
    (by
      intro k hk
      cases k with
      | gen j => cases j with | output => exact (hk .input rfl).elim | _ => rfl
      | pre j => cases j with | output => exact (hk .output rfl).elim | _ => rfl)
  refine ⟨v', (hg.trans hf).mono ?_⟩
  have hlen : p.length ≤ 3 * m.length * (4 * w.length + 2 * r + 3) :=
    hp ▸ ClosestShortChildren.framed_length_le row 0 m r
  have hn : xs.length ≤ 3 * m.length := by
    simpa only [xs, children, List.length_map] using ClosestShortChildren.rowsFrom_length_le row 0 m
  have hcost := Nat.mul_le_mul_left (5 * c.length + 3) hn
  unfold bound
  change ClosestShortChildren.bound w.length m.length r +
    (4 * p.length + (5 * c.length + 3) * xs.length + 2) ≤ _
  dsimp only [w] at hlen ⊢
  omega

/- Use the context-aware generator inside any agreeing host workspace. -/
theorem run_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → L) {M : L → TM2.Stmt Γ L Bool}
    (he : Embeds E φ prog M) (m : List Bool) (row : List ℕ) (c : List Bool) (r : ℕ) (o : List Bool)
    (v : Bool) (hm : m.length = row.length) (S : ∀ j, List (Γ j))
    (hs : Agree E (initial m (bitEncode row) c r o) S) :
    let w := bitEncode row
    ∃ v' T, RunLe M (bound w.length m.length r c.length) ⟨some (φ start), v, S⟩
      ⟨some (φ done), v', T⟩ ∧ Frame E S T ∧
      Agree E (initial m w c r (frames (contextualChildren row m c r) ++ o)) T := by
  obtain ⟨v', hr⟩ := run m row c r o v hm
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ he hr hs
  exact ⟨v', T, ht, hf, ha⟩

end Cslib.Complexity.ClosestShortChildrenWithContext
