/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphRowWindows
import Mathlib.Tactic.Linarith

/-!
# Retained switching indices and candidates

A single family of typical candidates works on all retained rows. Values are counted after
accounting for internal edges of the candidate and its cross edges to all earlier petals.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Under the five controls on a half sample, retain indices excluding at most `2h(s+1)`
exceptions and a common candidate family. Each retained index has at least `β√m` distinct
values, and every candidate in the family satisfies both the vertex-union balance and the
translated edge-count window there. The candidate pool starts between `√m/2` and `2√m`. -/
public theorem graph_half_rows {n k m d e : ℕ} (F : InnerFrame n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {δ g μ w : ℝ} (c : InnerConstants k δ g) (hk : 0 < k) (hm : 0 < m)
    (hp : WalkProfile F G k d e μ w (Real.sqrt m) c.u c.A) (D : Finset (Fin n)) (hD : D ⊆ F.U)
    (hgood : F.HalfGood G c m μ D) (hY₁ : Real.sqrt m ≤ 2 * F.Y.card)
    (hY₂ : (F.Y.card : ℝ) ≤ 2 * Real.sqrt m) :
    let z := Real.sqrt m
    let I := range (F.s + 1)
    ∃ J ⊆ I, ∃ T ⊆ F.Y, ((I \ J).card : ℝ) ≤ 2 * c.h * I.card ∧ ∀ i ∈ J,
      c.β * z ≤ (T.image fun x => edgesIn G (F.base D i ∪ x)).card ∧ ∀ x ∈ T,
      |(entries G.Adj ((insert x (F.path.chosen i)).biUnion id) (F.U \ D) : ℝ) -
        (F.s + 1 : ℕ) * (d - μ)| ≤ (c.B₁ + c.B₂) * m ∧
      |(edgesIn G (F.base D i ∪ x) : ℝ) - (F.height G D i + ((e + d + w) - μ))| ≤
        (2 * c.u + c.B₂) * z := by
  classical
  intro z I
  let b i := c.B₁ * m < |(entries G.Adj (F.V i) D : ℝ) - F.s * μ|
  let t := c.H * (10 / Real.sqrt (c.v * m / (8*k)) * (F.Y.card : ℝ)^2)
  let f i := t < ((offCollisions F.Y (F.label G D i)).card : ℝ)
  let a x := c.B₂*z < |(entries G.Adj x D : ℝ) - μ|
  let J := I \ (I.filter b ∪ I.filter f)
  let T := F.Y.filter fun x => ¬a x
  obtain ⟨_,hb,hf,ha,_⟩ := hgood
  change ((I.filter b).card : ℝ) ≤ c.h * I.card at hb
  change ((I.filter f).card : ℝ) ≤ c.h * I.card at hf
  change ((F.Y.filter a).card : ℝ) ≤ 1/2 * F.Y.card at ha
  have hT : T ⊆ F.Y := filter_subset ..
  have hTsize : z/4 ≤ T.card := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := F.Y) a)
    rw [Nat.cast_add] at he
    change ((F.Y.filter a).card : ℝ) + (T.card : ℝ) = _ at he
    linarith only [hY₁, ha, he]
  refine ⟨J,sdiff_subset,T,hT,?_, ?_⟩
  · have h₁ : I \ J ⊆ I.filter b ∪ I.filter f := by
      intro i hi
      obtain ⟨hiI,hn⟩ := mem_sdiff.mp hi
      exact Classical.byContradiction fun h => hn (mem_sdiff.mpr ⟨hiI,h⟩)
    have h₂ := (card_le_card h₁).trans (card_union_le ..)
    have h₃ : ((I \ J).card : ℝ) ≤ (I.filter b).card + ((I.filter f).card : ℝ) := by
      exact_mod_cast h₂
    linarith only [hb,hf,h₃]
  · intro i hi
    obtain ⟨hiI,hn⟩ := mem_sdiff.mp hi
    have his := Nat.le_of_lt_succ (mem_range.mp hiI)
    have hbi : ¬ b i := fun h => hn (mem_union_left _ (mem_filter.mpr ⟨hiI,h⟩))
    have hfi : ¬ f i := fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hiI,h⟩))
    refine ⟨graph_row_labels c hk hm F G D hD his hT hTsize hY₂ (le_of_not_gt hfi), ?_⟩
    intro x hx
    exact graph_augmented_windows F G c hp D hD his (hT hx) hm (le_of_not_gt hbi)
      (le_of_not_gt (mem_filter.mp hx).2)

end MathlibExt.GraphTheory.RamseyInducedSizes
