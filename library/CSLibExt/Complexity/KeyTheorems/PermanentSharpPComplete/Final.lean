/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Assembly
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.QueryPerm
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.PairTop
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.FrameMachine
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Answer
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Stats
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Slice

/-!
# `#P`-completeness of the permanent from its four ingredients

`sharpPComplete_permValue_of`: the permanent function is `#P`-complete given its membership in
`#P`, a parsimonious reduction of every `#P` function to dense CNF formulas, a grid rule whose
0-1 matrix has permanent congruent to `4 ^ numLits φ * satCount V φ` modulo `2 ^ k` for
`k = 2 numLits φ + V + 1`, and a polynomial-time map writing the items of that grid matrix. The
query is written by the three emitter stages; one oracle query suffices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory Cslib.Complexity.DenseSAT Grid
open Cslib.Complexity.CountingCookLevin (satCount)

theorem emitter_spec (G : GridRule) (itemsMap : List Bool → List Bool)
    (hItφ : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      itemsMap (encodeCNF φ) = itemsBits (G.items φ φ.length V (GridRule.ladderLen φ V)))
    (φ : CNF) (V : ℕ) (hφ : φ ≠ []) (hV : ∀ c ∈ φ, c.length = V) :
    (frameMap ∘ (fun x => pairStage G.pairRule (parseItems G.descBound x)) ∘ itemsMap)
      (encodeCNF φ) = G.query φ φ.length V (GridRule.ladderLen φ V) := by
  simp only [Function.comp_apply, hItφ φ V hφ hV,
    parseItems_itemsBits _ _ (G.items_desc_le φ _ _ _), G.pairStage_items,
    frameMap_unary_append, G.frame_pairStage_items]

/-- **$\#P$-completeness of the permanent from its ingredients.** Write $s_V(\varphi)$ for the
number of assignments of $V$ variables that satisfy a dense CNF formula $\varphi$. Suppose that
the permanent function is in $\#P$; that for every $g \in \#P$ some polynomial-time map sends
every bitstring $x$ to the dense encoding of a nonempty CNF formula $\varphi_x$ whose clauses all
have one length $V$ and with $s_V(\varphi_x) = g(x)$; that $G$ is a grid rule such that, for
every nonempty dense CNF formula $\varphi$ with all clauses of length $V$ and $k = 2X + V + 1$,
where $X$ is the number of literal slots of $\varphi$, the permanent of the 0-1 grid matrix of $G$
for $\varphi$, its number of clauses, $V$ and $k$ is congruent to $4^X s_V(\varphi)$ modulo
$2^k$; and that a polynomial-time map sends the dense
encoding of every such $\varphi$ to the bits of the items of that grid matrix. Then the permanent
function is $\#P$-complete. -/
theorem sharpPComplete_permValue_of (hmem : permValue ∈ SharpP)
    (hred : ∀ g ∈ SharpP, ∃ red : List Bool → List Bool, IsPolyTime red ∧ ∀ x,
      ∃ (φ : CNF) (V : ℕ), red x = encodeCNF φ ∧ φ ≠ [] ∧ (∀ c ∈ φ, c.length = V) ∧
        satCount V φ = g x)
    (G : GridRule)
    (hG : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      (∑ σ : Equiv.Perm (Fin (G.size φ.length V (GridRule.ladderLen φ V))),
        ∏ i : Fin (G.size φ.length V (GridRule.ladderLen φ V)),
          (if G.entry φ φ.length V (GridRule.ladderLen φ V) i (σ i) then 1 else 0)) %
            2 ^ GridRule.ladderLen φ V =
              (4 ^ numLits φ * satCount V φ) % 2 ^ GridRule.ladderLen φ V)
    (itemsMap : List Bool → List Bool) (hIt : IsPolyTime itemsMap)
    (hItφ : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      itemsMap (encodeCNF φ) = itemsBits (G.items φ φ.length V (GridRule.ladderLen φ V))) :
    SharpPComplete permValue := by
  refine sharpPComplete_of_parts permValue hmem hred
    (frameMap ∘ (fun x => pairStage G.pairRule (parseItems G.descBound x)) ∘ itemsMap)
    ((hIt.comp (PairMachine.isPolyTime_pairStage G.pairRule)).comp isPolyTime_frameMap) ?_
    Oracle.stats Oracle.isPolyTime_stats Oracle.stats_encodeCNF Oracle.firstAns
    (fun q a => rfl) Oracle.isPolyTime_firstAns Oracle.isPolyTime_historyInput
    Oracle.slice Oracle.isPolyTime_slice Oracle.slice_mask
  intro φ V hφ hV
  rw [emitter_spec G itemsMap hItφ φ V hφ hV, permValue_query]
  have h := hG φ V hφ hV
  rwa [show GridRule.ladderLen φ V = 2 * numLits φ + (V + 1) by
    simp [GridRule.ladderLen]; omega] at h

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
