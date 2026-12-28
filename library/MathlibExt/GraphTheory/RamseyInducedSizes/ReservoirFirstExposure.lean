/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.AugmentEdges
public import MathlibExt.GraphTheory.RamseyInducedSizes.FirstStageScales
import Mathlib.Tactic.Linarith

/-!
# Choosing first-stage petals before sampling the reservoir

The petal families for switches and for final additions are disjoint and chosen independently of
the reservoir sample. Passing to one internal edge count costs only a constant for bounded size.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter Finset

/-- A first-stage sample permits `s` exchanges across a gap of `g √m` in degrees into `R`.
The switching petals are in `P` and the retained candidates in `X`; their degrees are all within
`64 k √(2m)` of the sampled mean. Half of `X` is retained and its pairwise separation on `R`
is at least `δ m`. -/
@[expose] public def HasSwitchGroups {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U R : Finset (Fin n)) (P X : Finset (Finset (Fin n))) (m k d s : ℕ) (δ g : ℝ) : Prop :=
  let f x := entries G.Adj x R
  let good x := |(f x : ℝ) - 2 * m / U.card * d| ≤ 64 * k * Real.sqrt (2 * m)
  ∃ L ⊆ P, ∃ H ⊆ P, ∃ Y ⊆ X, L.card = s ∧ H.card = s ∧ Disjoint L H ∧ X.card ≤ 2 * Y.card ∧
    (∀ x ∈ L ∪ H ∪ Y, good x) ∧ (∀ x ∈ L, ∀ y ∈ H, (f x : ℝ) + g * Real.sqrt m ≤ f y) ∧
    (Y : Set (Finset (Fin n))).Pairwise (fun x y => δ * m ≤ (disagreements G R x y).card)

open Classical in
/-- For fixed `k,δ > 0`, all large `m` admit the following first exposure. With `3m ≤ |U|`,
a family `M` of at least `2 (k²+1) ⌈√m⌉` petals of size at most `k`, common degree `d` into
`U`, and pairwise separation at least `δ |U|` on `U`, contains two disjoint fixed subfamilies
of size `⌈√m⌉` with one common internal edge count. On at least three quarters of the `2m`-samples
from `U` they give `HasSwitchGroups` simultaneously for every `s ≤ g √m`, for a fixed `g > 0`.
-/
public theorem reservoir_first_exposure (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (U : Finset (Fin n)) (M : Finset (Finset (Fin n))) (d : ℕ), 3 * m ≤ U.card →
      2 * ⌈Real.sqrt m⌉₊ * (k ^ 2 + 1) ≤ M.card → (∀ x ∈ M, x.card ≤ k ∧ entries G.Adj x U = d) →
      (M : Set (Finset (Fin n))).Pairwise (fun x y => δ * U.card ≤ (disagreements G U x y).card) →
      ∃ P ⊆ M, ∃ X ⊆ M, ∃ e : ℕ, Disjoint P X ∧ P.card = ⌈Real.sqrt m⌉₊ ∧ X.card = ⌈Real.sqrt m⌉₊ ∧
        (∀ x ∈ P ∪ X, edgesIn G x = e) ∧ 3 * (U.powersetCard (2 * m)).card ≤
          4 * ((U.powersetCard (2 * m)).filter fun R => ∀ s : ℕ, (s : ℝ) ≤ g * Real.sqrt m →
            HasSwitchGroups G U R P X m k d s δ g).card := by
  obtain ⟨g,hg,ht⟩ := first_exposure_scales k hk δ hδ
  refine ⟨g,hg,?_⟩
  filter_upwards [ht, eventually_ge_atTop 1] with m hscale hm n G inst U M d hU hM hpet hsep
  let p := ⌈Real.sqrt m⌉₊
  let t := ⌈2 * g * Real.sqrt m⌉₊
  obtain ⟨ht0, hgap, hdecay, hbudget⟩ := hscale
  obtain ⟨F,hF,e,hFe,hconst⟩ := constant_internal_edges G M (fun x hx => (hpet x hx).1)
  have hsize : 2*p ≤ F.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_succ (k ^ 2))
    exact hM.trans (by rwa [mul_comm (k ^ 2 + 1)] at hFe)
  obtain ⟨P,hP,hPc⟩ := exists_subset_card_eq (show p ≤ F.card by omega)
  obtain ⟨X,hX,hXc⟩ := exists_subset_card_eq (show p ≤ (F \ P).card by
    rw [card_sdiff_of_subset hP, hPc]; omega)
  have hXF := hX.trans sdiff_subset
  have hPM := hP.trans hF
  have hXM := hXF.trans hF
  have hdis : Disjoint P X := disjoint_sdiff_self_right.mono_right hX
  have hprob := first_stage_good_count G U P X hm hk hδ hU
    (fun x hx => hpet x (hPM hx)) (fun x hx => hpet x (hXM hx))
    (fun _ hx _ hy => hsep (hPM hx) (hPM hy)) (fun _ hx _ hy => hsep (hXM hx) (hXM hy))
    (by rw [hXc]; exact hdecay)
  refine ⟨P,hPM,X,hXM,e,hdis,hPc,hXc,fun x hx => hconst x ((union_subset hP hXF) hx), ?_⟩
  apply hprob.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro R hR
  obtain ⟨hRS,hgood⟩ := mem_filter.mp hR
  refine mem_filter.mpr ⟨hRS, fun s hs => ?_⟩
  have hst : s ≤ t := by
    have ht' : g * Real.sqrt m + 1 ≤ (t : ℝ) := hgap
    exact_mod_cast (by linarith only [hs,ht'] : (s : ℝ) ≤ t)
  have hp' : P.Nonempty := card_pos.mp (hPc.symm ▸ Nat.ceil_pos.mpr (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr hm)))
  obtain ⟨L,hL,H,hH,Y,hY,hLc,hHc,hLH,hYc,htyp,hgaps,hsp⟩ := first_stage_groups G U R P X hgood
    (show 0 < t from ht0) hst hp' (by rw [hPc]; exact hbudget)
  refine ⟨L,hL,H,hH,Y,hY,hLc,hHc,hLH,hYc,htyp,?_,hsp⟩
  intro x hx y hy
  have hl : (entries G.Adj x R : ℝ) + t ≤ entries G.Adj y R + 1 := by exact_mod_cast hgaps x hx y hy
  linarith only [hl, (show g * Real.sqrt m + 1 ≤ (t : ℝ) from hgap)]

end MathlibExt.GraphTheory.RamseyInducedSizes
