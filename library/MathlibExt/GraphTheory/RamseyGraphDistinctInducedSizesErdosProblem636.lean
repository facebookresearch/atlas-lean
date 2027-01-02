/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.RamseyInducedSizes.RamseyLargeColumns
import MathlibExt.GraphTheory.RamseyInducedSizes.TwoOrders
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Induced subgraphs of Ramsey graphs with distinct sizes (Erdős Problem 636)

A graph without a clique or independent set larger than a constant times the logarithm of its
order has many different pairs of induced vertex and edge counts. For a linear interval of
indices, at least one of two possible orders has many edge counts. Each of the two maps from
indices to orders is injective, so adding the column sizes costs at most a factor of two.

Statement: T. F. Bloom, [Erdős Problems, Problem 636](https://www.erdosproblems.com/636).
UnsolvedMath record UM-30006961 (`EP-636`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
Proof: [M. Kwan and B. Sudakov, *Proof of a conjecture on induced subgraphs of Ramsey graphs*
(Theorem 1.1)][kwanSudakov2019Induced].
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RamseyGraphDistinctInducedSizesErdosProblem636Wanted

open Classical in
/-- The number of distinct pairs `(|U|, e(G[U]))` over the vertex sets `U` of `G`: the largest
number of induced subgraphs of `G` that pairwise differ in their number of vertices or their number
of edges. -/
noncomputable def distinctInducedSizes {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).image fun U =>
    (U.card, (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ U).card)).card

/-- Erdős Problem 636 (Erdős, Faudree and Sós): for every `C > 0` there is `c > 0` such that for
large `n` every graph on `n` vertices with no clique and no independent set of `C log n` vertices
has at least `c n^{5/2}` induced subgraphs pairwise differing in their number of vertices or of
edges. -/
def ramseyGraphManyInducedSizes : Prop :=
  ∀ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (G.cliqueNum : ℝ) < C * Real.log n → (G.indepNum : ℝ) < C * Real.log n →
      c * (n : ℝ) ^ (5 / 2 : ℝ) ≤ distinctInducedSizes G

open Finset MathlibExt.GraphTheory.RamseyInducedSizes

private theorem column_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    let P := (univ : Finset (Finset (Fin n))).image (fun U => (U.card, edgesIn G U))
    (edgeColumn G j).card ≤ (P.filter fun p => p.1 = j).card := by
  classical
  intro P
  let f := Prod.mk j (β := ℕ)
  have hinj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  rw [← card_image_of_injective (edgeColumn G j) hinj]
  apply card_le_card
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hv
  exact mem_filter.mpr ⟨mem_image.mpr ⟨U,mem_univ _,Prod.ext (mem_powersetCard.mp hU).2 rfl⟩,rfl⟩

/--
Resolved true: Kwan and Sudakov proved the conjecture of Erdős, Faudree and Sós: an `n`-vertex graph
with no clique or independent set of size `C log n` has `Ω_C(n^{5/2})` induced subgraphs, no two
with the same numbers of vertices and edges; erdosproblems.com/636 lists the problem as proved.
Source: T. F. Bloom, Erdős Problems, Problem #636, https://www.erdosproblems.com/636 (status
PROVED); resolution: M. Kwan and B. Sudakov, Proof of a conjecture on induced subgraphs of Ramsey
graphs, Trans. Amer. Math. Soc. (2019), 5571-5594, arXiv:1712.05656, abstract: in any C-Ramsey graph
(no clique or independent set of size C log n) there are Ω(n^{5/2}) induced subgraphs, no pair of
which have the same numbers of vertices and edges, https://arxiv.org/abs/1712.05656.
-/
public theorem ramseyGraphManyInducedSizes_holds : ramseyGraphManyInducedSizes := by
  classical
  intro C hC
  obtain ⟨c,hc,b,hb,hcols⟩ := ramsey_large_columns C hC
  refine ⟨c/2*b/2,by positivity,?_⟩
  filter_upwards [hcols,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4/c),
    Filter.eventually_ge_atTop 1] with n hncol hnlim hn G hcl hin
  obtain ⟨f,h,hcol⟩ := hncol
  let L := Icc ⌈c*n⌉₊ ⌊2*c*n⌋₊
  let P := (univ : Finset (Finset (Fin n))).image (fun U => (U.card,edgesIn G U))
  have hcn : 4 ≤ c*n := by linarith only [(div_le_iff₀ hc).mp (show 4/c ≤ (n : ℝ) from hnlim)]
  have hL : c/2*n ≤ L.card := by
    have hc₀ : 0 ≤ c*(n : ℝ) := by positivity
    have hlo := Nat.ceil_lt_add_one hc₀
    have hhi := Nat.lt_floor_add_one (2*c*(n : ℝ))
    have hle : ⌈c*n⌉₊ ≤ ⌊2*c*n⌋₊+1 := by
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_add_one]
      linarith only [hlo,hhi,hcn]
    dsimp only [L]
    rw [Nat.card_Icc,Nat.cast_sub hle,Nat.cast_add_one]
    linarith only [hlo,hhi,hcn]
  have hr (j : ℕ) (hj : j ∈ L) := hcol G hcl hin j
    (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (mem_Icc.mp hj).1))
    ((Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity)))
  apply count_pairs_five_halves P L (h := h) hn hb.le hL (fun j hj => (hr j hj).1)
  intro j hj
  exact ((hr j hj).2).imp (fun hv => hv.trans (Nat.cast_le.mpr (column_card_le G _)))
    (fun hv => hv.trans (Nat.cast_le.mpr (column_card_le G _)))

end MathlibExt.GraphTheory.RamseyGraphDistinctInducedSizesErdosProblem636Wanted
