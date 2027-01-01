/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BirthDeathMoran
public import MathlibExt.Combinatorics.SimpleGraph.CompleteBipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixation probability on properly two-colored biregular graphs

A connected finite simple graph carries a proper two-coloring, with every green node of degree
`k_G` and every red node of degree `k_R`. Two types `A` and `B` occupy the nodes, and the fitness
of a type depends on the color of its node: `a_G` and `a_R` for `A`, `b_G` and `b_R` for `B`, on
green and red nodes, all positive. Under the birth-death Moran process
(`BirthDeathMoran.transitionMatrix`), a single `A` placed at a uniformly random node fixes with
probability `(1 - (N_G ζ_G + N_R ζ_R) / N) / (1 - ζ_G ^ N_G * ζ_R ^ N_R)` when
`a_G a_R ≠ b_G b_R`, and with probability `1 / N` when `a_G a_R = b_G b_R`, where `N_G` and `N_R`
count the green and red nodes, `N = N_G + N_R`, and `ζ_G` and `ζ_R` are the constants of Kaveh,
McAvoy, Chatterjee and Nowak (2020).

## Main results

* `fixationProb_twoColored_biregular`: **Theorem 1 of Kaveh, McAvoy, Chatterjee and Nowak**, with
  the edge count `N_G k_G = N_R k_R`, the case `a_G a_R = b_G b_R`, the exchange of the two types,
  the dependence on the graph only through `(N_G, N_R, k_G, k_R)`, and the comparison of a regular
  graph on at least two nodes with the complete bipartite graph `K_{N/2,N/2}`.

## Implementation notes

The proof follows the source's Appendix, in the setting above: a connected graph with a proper
coloring, green nodes of degree `k_G`, red nodes of degree `k_R` and positive fitness values. With
`ζ_x = ζ_G` on green and `ζ_x = ζ_R` on red nodes, the product `ζ^S = ∏_{x ∈ S} ζ_x` over the mutant
set `S` solves the first-step equations of the process: by
`BirthDeathMoran.sum_transitionMatrix_mul_eq_of_sum_cut` it is enough that every edge leaving `S`
contributes zero, which is the source's Eq. (17) for the random walk of a biregular graph. By
`BirthDeathMoran.fixationProbFrom_eq_of_harmonic` the fixation probability from `S` is then
`(1 - ζ^S) / (1 - ζ^V)` whenever `ζ^V ≠ 1` (`fixationProbFrom_eq_prod`, the source's Eq. (16)), and
averaging over the singletons gives the formula; `ζ^V = ζ_G ^ N_G * ζ_R ^ N_R ≠ 1` when
`a_G a_R ≠ b_G b_R`. When `a_G a_R = b_G b_R` and `k_G` and `k_R` are positive, `ζ_G = ζ_R = 1` and
the formula reads `0 / 0`; then the sum `∑_{x ∈ S} m_x`, with `m_x = a_G k_R` on green and
`m_x = b_R k_G` on red nodes, solves the first-step equations instead, and the fixation probability
is `1 / N`. For positive fitness values the graph with one node, whose single node has no neighbour,
has fixation probability `1`.

Item 5 of `fixationProb_twoColored_biregular` states that `ρ_A` and `ρ_B` depend on the graph only
through `(N_G, N_R, k_G, k_R)` as their equality to `biregularFixation`, an explicit function of
these parameters and the fitness values; applying the theorem to two graphs with the same
parameters gives them the same `ρ_A` and `ρ_B`.

Undocumented parts of the statement: `NodeColor`, `colorFitness`, `zetaGreen`, `zetaRed`,
`fixationFormula`, `biregularFixation`, `bipartiteColoring` (Mathlib's
`CompleteBipartiteGraph.bicoloring`, with `false` read as green and `true` as red). The comparison
with `K_{N/2,N/2}` uses `MathlibExt.Combinatorics.SimpleGraph.CompleteBipartite` for the decidable
adjacency, the degrees and the connectivity of complete bipartite graphs. Supporting public
results: `card_green_add_card_red`,
`sum_colorFitness` and `prod_colorFitness` (counting nodes by color), and, on a connected graph with
a proper coloring, green nodes of degree `k_G`, red nodes of degree `k_R` and positive fitness
values, `fixationProbFrom_eq_prod` (the fixation probability from any mutant set, when
`ζ_G ^ N_G * ζ_R ^ N_R ≠ 1`), `fixationProb_eq_fixationFormula` (item 2, when `a_G a_R ≠ b_G b_R`)
and `fixationProb_eq_inv_card` (item 3, when `a_G a_R = b_G b_R`).

## References

* K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, *The Moran process on 2-chromatic graphs*,
  PLoS Comput. Biol. 16 (2020) e1008402, Eqs. (1)–(2), Theorem 1, Remark 1 and Appendix,
  Eqs. (11)–(25), <https://doi.org/10.1371/journal.pcbi.1008402>.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.TwoColoredMoran

open BirthDeathMoran

/-! ### The setting -/

/-- **Node colors of a two-colored graph.** The two colors, green and red, of the nodes of a
properly two-colored graph.

Source: as defined on the repository page `fixation-prob-two-colored-biregular.md` in the
folder `evolutionary-dynamics-and-games/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`,
which credits K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402 (Eq. (1) (the color-to-fitness matrix), Theorem 1 and
Eq. (2) (item 2), Remark 1 (item 1), and the Appendix: Eqs. (11)–(24) (the proof), the two sentences
after Eq. (24) (item 4, by swapping the roles of `A` and `B`, and item 6), and the end of the proof
of Theorem 2 (item 3: `ρ_A = 1/N` exactly when `a_G a_R = b_G b_R`, which the source obtains from
Eq. (26) by Rolle's theorem)), and gives no full reference for it (not read; unverified). -/
inductive NodeColor where
  | green
  | red
  deriving DecidableEq

variable {V : Type*}

/-- **Fitness of a type on a two-colored graph.** For a coloring $c$ of the nodes by green and
red, the fitness at the node $v$ of a type with fitness $x_G$ on green and $x_R$ on red nodes: $x_G$
if $c(v)$ is green and $x_R$ if it is red. Allowing any real fitnesses is introduced here; the
page's positive fitnesses are the intended ones.

Source: as defined on the repository page `fixation-prob-two-colored-biregular.md` in the
folder `evolutionary-dynamics-and-games/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`,
which credits K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402 (Eq. (1) (the color-to-fitness matrix), Theorem 1 and
Eq. (2) (item 2), Remark 1 (item 1), and the Appendix: Eqs. (11)–(24) (the proof), the two sentences
after Eq. (24) (item 4, by swapping the roles of `A` and `B`, and item 6), and the end of the proof
of Theorem 2 (item 3: `ρ_A = 1/N` exactly when `a_G a_R = b_G b_R`, which the source obtains from
Eq. (26) by Rolle's theorem)), and gives no full reference for it (not read; unverified). -/
def colorFitness (c : V → NodeColor) (xG xR : ℝ) (v : V) : ℝ :=
  if c v = .green then xG else xR

/-- **Green ratio of the two-colored fixation formula.** For the fitnesses $a_G$, $a_R$ of the
type $A$ and $b_G$, $b_R$ of the type $B$ on green and red nodes and the degrees $k_G$ of the green
and $k_R$ of the red nodes, the quantity
$\zeta_G = b_R (a_R k_G + b_G k_R) / (a_R (a_G k_R + b_R k_G))$, with $x / 0$ read as $0$.
Allowing any real fitnesses is introduced here; the page's positive fitnesses are the intended ones.

Source: as defined on the repository page `fixation-prob-two-colored-biregular.md` in the
folder `evolutionary-dynamics-and-games/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`,
which credits K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402 (Eq. (1) (the color-to-fitness matrix), Theorem 1 and
Eq. (2) (item 2), Remark 1 (item 1), and the Appendix: Eqs. (11)–(24) (the proof), the two sentences
after Eq. (24) (item 4, by swapping the roles of `A` and `B`, and item 6), and the end of the proof
of Theorem 2 (item 3: `ρ_A = 1/N` exactly when `a_G a_R = b_G b_R`, which the source obtains from
Eq. (26) by Rolle's theorem)), and gives no full reference for it (not read; unverified). -/
noncomputable def zetaGreen (aG aR bG bR : ℝ) (kG kR : ℕ) : ℝ :=
  bR * (aR * kG + bG * kR) / (aR * (aG * kR + bR * kG))

/-- **Red ratio of the two-colored fixation formula.** For the fitnesses $a_G$, $a_R$ of the
type $A$ and $b_G$, $b_R$ of the type $B$ on green and red nodes and the degrees $k_G$ of the green
and $k_R$ of the red nodes, the quantity
$\zeta_R = b_G (a_G k_R + b_R k_G) / (a_G (a_R k_G + b_G k_R))$, with $x / 0$ read as $0$.
Allowing any real fitnesses is introduced here; the page's positive fitnesses are the intended ones.

Source: as defined on the repository page `fixation-prob-two-colored-biregular.md` in the
folder `evolutionary-dynamics-and-games/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`,
which credits K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402 (Eq. (1) (the color-to-fitness matrix), Theorem 1 and
Eq. (2) (item 2), Remark 1 (item 1), and the Appendix: Eqs. (11)–(24) (the proof), the two sentences
after Eq. (24) (item 4, by swapping the roles of `A` and `B`, and item 6), and the end of the proof
of Theorem 2 (item 3: `ρ_A = 1/N` exactly when `a_G a_R = b_G b_R`, which the source obtains from
Eq. (26) by Rolle's theorem)), and gives no full reference for it (not read; unverified). -/
noncomputable def zetaRed (aG aR bG bR : ℝ) (kG kR : ℕ) : ℝ :=
  bG * (aG * kR + bR * kG) / (aG * (aR * kG + bG * kR))

-- The right-hand side `(1 - (N_G ζ_G + N_R ζ_R) / N) / (1 - ζ_G ^ N_G * ζ_R ^ N_R)` of the
-- fixation formula, with `N = N_G + N_R` and Lean's convention `x / 0 = 0`.
noncomputable def fixationFormula (aG aR bG bR : ℝ) (NG NR kG kR : ℕ) : ℝ :=
  (1 - (NG * zetaGreen aG aR bG bR kG kR + NR * zetaRed aG aR bG bR kG kR) / (NG + NR)) /
    (1 - zetaGreen aG aR bG bR kG kR ^ NG * zetaRed aG aR bG bR kG kR ^ NR)

-- `fixationFormula aG aR bG bR NG NR kG kR` when `a_G a_R ≠ b_G b_R`, and `1 / (N_G + N_R)`
-- otherwise, with Lean's convention `x / 0 = 0`.
noncomputable def biregularFixation (aG aR bG bR : ℝ) (NG NR kG kR : ℕ) : ℝ :=
  if aG * aR = bG * bR then 1 / ((NG : ℝ) + NR) else fixationFormula aG aR bG bR NG NR kG kR

/-- **Two-coloring of a complete bipartite graph.** The proper two-coloring of the complete
bipartite graph $K_{m,n}$ with its first part green and its second part red. Allowing any part
sizes $m$ and $n$ is introduced here; the page's $K_{N/2,N/2}$ is the intended one.

Source: as defined on the repository page `fixation-prob-two-colored-biregular.md` in the
folder `evolutionary-dynamics-and-games/` of
`graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/`,
which credits K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402 (Eq. (1) (the color-to-fitness matrix), Theorem 1 and
Eq. (2) (item 2), Remark 1 (item 1), and the Appendix: Eqs. (11)–(24) (the proof), the two sentences
after Eq. (24) (item 4, by swapping the roles of `A` and `B`, and item 6), and the end of the proof
of Theorem 2 (item 3: `ρ_A = 1/N` exactly when `a_G a_R = b_G b_R`, which the source obtains from
Eq. (26) by Rolle's theorem)), and gives no full reference for it (not read; unverified). -/
def bipartiteColoring (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).Coloring NodeColor :=
  (completeBipartiteGraph (Fin m) (Fin n)).recolorOfEmbedding
    ⟨fun b => if b then .red else .green, by decide⟩
    (SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin m) (Fin n))

-- The left part of `K_{m,n}` is green and the right part red.
private theorem bipartiteColoring_inl {m n : ℕ} (i : Fin m) :
    bipartiteColoring m n (Sum.inl i) = .green := rfl

private theorem bipartiteColoring_inr {m n : ℕ} (j : Fin n) :
    bipartiteColoring m n (Sum.inr j) = .red := rfl

/-! ### Counting colors -/

section Counting

variable [Fintype V] [DecidableEq V]

-- The green and the red nodes partition the vertices; the sum and the product over the vertices
-- of a value that depends only on the color.
omit [DecidableEq V] in
theorem card_green_add_card_red (c : V → NodeColor) :
    #{v | c v = .green} + #{v | c v = .red} = Fintype.card V := by
  rw [card_filter, card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun v _ => ?_
  cases c v <;> simp

omit [DecidableEq V] in
theorem sum_colorFitness (c : V → NodeColor) (xG xR : ℝ) :
    ∑ v, colorFitness c xG xR v = #{v | c v = .green} * xG + #{v | c v = .red} * xR := by
  have h (v : V) : colorFitness c xG xR v =
      (if c v = .green then xG else 0) + (if c v = .red then xR else 0) := by
    unfold colorFitness
    cases c v <;> simp
  simp only [h, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]

omit [DecidableEq V] in
theorem prod_colorFitness (c : V → NodeColor) (xG xR : ℝ) :
    ∏ v, colorFitness c xG xR v = xG ^ #{v | c v = .green} * xR ^ #{v | c v = .red} := by
  have h (v : V) : colorFitness c xG xR v =
      (if c v = .green then xG else 1) * (if c v = .red then xR else 1) := by
    unfold colorFitness
    cases c v <;> simp
  simp only [h, prod_mul_distrib, ← prod_filter, prod_const]

end Counting

/-! ### The constants `ζ_G` and `ζ_R` -/

section Zeta

variable {aG aR bG bR : ℝ} {kG kR : ℕ}

-- `ζ_G` and `ζ_R` are positive when the fitness values are and `k_G` or `k_R` is.
private theorem zetaGreen_pos (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR)
    (hk : 0 < kG ∨ 0 < kR) : 0 < zetaGreen aG aR bG bR kG kR := by
  unfold zetaGreen
  rcases hk with hk | hk <;> positivity

private theorem zetaRed_pos (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR)
    (hk : 0 < kG ∨ 0 < kR) : 0 < zetaRed aG aR bG bR kG kR := by
  exact zetaGreen_pos haR haG hbR hbG hk.symm

-- For positive `a_G`, `a_R`, `b_R`, and `k_G` or `k_R` positive,
-- `1 - ζ_G = k_R (a_G a_R - b_G b_R) / (a_R (a_G k_R + b_R k_G))` (the source's Eq. (28a)).
private theorem one_sub_zetaGreen (haG : 0 < aG) (haR : 0 < aR) (hbR : 0 < bR)
    (hk : 0 < kG ∨ 0 < kR) :
    1 - zetaGreen aG aR bG bR kG kR = kR * (aG * aR - bG * bR) / (aR * (aG * kR + bR * kG)) := by
  have hY : 0 < aR * (aG * kR + bR * kG) := by rcases hk with hk | hk <;> positivity
  unfold zetaGreen
  rw [eq_div_iff hY.ne', sub_mul, one_mul, div_mul_cancel₀ _ hY.ne']
  ring

-- For positive `a_G`, `a_R`, `b_G`, and `k_G` or `k_R` positive,
-- `1 - ζ_R = k_G (a_G a_R - b_G b_R) / (a_G (a_R k_G + b_G k_R))` (the source's Eq. (28b)).
private theorem one_sub_zetaRed (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG)
    (hk : 0 < kG ∨ 0 < kR) :
    1 - zetaRed aG aR bG bR kG kR = kG * (aG * aR - bG * bR) / (aG * (aR * kG + bG * kR)) := by
  rw [mul_comm aG aR, mul_comm bG bR]
  exact one_sub_zetaGreen haR haG hbG hk.symm

-- At an isolated green vertex the other degree is unrestricted, possibly zero too.
private theorem zetaGreen_ne_one_of_degree_zero (haG : 0 < aG) (haR : 0 < aR)
    (hD : aG * aR ≠ bG * bR) (k : ℕ) : zetaGreen aG aR bG bR 0 k ≠ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [zetaGreen]
  simp only [zetaGreen, Nat.cast_zero, mul_zero, zero_add, add_zero, ← mul_assoc]
  rw [ne_eq, mul_div_mul_right _ _ (show (k : ℝ) ≠ 0 by positivity),
    div_eq_one_iff_eq (mul_pos haR haG).ne', mul_comm bR bG, mul_comm aR aG]
  exact hD.symm

-- For positive fitness values and positive degrees `k_G` and `k_R`, the contribution of an edge
-- from a green node to a red node vanishes: the source's Eq. (17a) for the random walk of a
-- biregular graph, multiplied by `ζ_G`.
private theorem edge_green (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR)
    (hkG : 0 < kG) (hkR : 0 < kR) :
    aG * (kG : ℝ)⁻¹ * zetaGreen aG aR bG bR kG kR * (zetaRed aG aR bG bR kG kR - 1) +
      bR * (kR : ℝ)⁻¹ * (1 - zetaGreen aG aR bG bR kG kR) = 0 := by
  have hX : 0 < aR * kG + bG * kR := by positivity
  have hY : 0 < aG * kR + bR * kG := by positivity
  unfold zetaGreen zetaRed
  field_simp
  ring

-- For positive fitness values and positive degrees `k_G` and `k_R`, the contribution of an edge
-- from a red node to a green node vanishes: the source's Eq. (17b) for the random walk of a
-- biregular graph, multiplied by `ζ_R`.
private theorem edge_red (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR)
    (hkG : 0 < kG) (hkR : 0 < kR) :
    aR * (kR : ℝ)⁻¹ * zetaRed aG aR bG bR kG kR * (zetaGreen aG aR bG bR kG kR - 1) +
      bG * (kG : ℝ)⁻¹ * (1 - zetaRed aG aR bG bR kG kR) = 0 := by
  exact edge_green haR haG hbR hbG hkR hkG

-- With equal degrees `k ≠ 0` the constants do not depend on `k`.
private theorem zetaGreen_diag {k : ℕ} (hk : k ≠ 0) :
    zetaGreen aG aR bG bR k k = zetaGreen aG aR bG bR 1 1 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  unfold zetaGreen
  rw [show bR * (aR * k + bG * k) = k * (bR * (aR + bG)) by ring,
    show aR * (aG * k + bR * k) = k * (aR * (aG + bR)) by ring, mul_div_mul_left _ _ hk']
  norm_num

private theorem zetaRed_diag {k : ℕ} (hk : k ≠ 0) :
    zetaRed aG aR bG bR k k = zetaRed aG aR bG bR 1 1 := by
  exact zetaGreen_diag (aG := aR) (aR := aG) (bG := bR) (bR := bG) hk

end Zeta

/-! ### Fixation probabilities on a properly two-colored biregular graph -/

section Fixation

private theorem colorFitness_pos (c : V → NodeColor) {xG xR : ℝ} (hG : 0 < xG) (hR : 0 < xR)
    (v : V) : 0 < colorFitness c xG xR v := by
  unfold colorFitness
  split_ifs <;> assumption

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {c : G.Coloring NodeColor} {kG kR : ℕ} {aG aR bG bR : ℝ}

-- Under a proper coloring, the neighbours of a green node are red and those of a red node green.
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem red_of_adj_of_green {u v : V} (h : G.Adj u v) (hu : c u = .green) :
    c v = .red := by
  have hne := c.valid h
  cases hv : c v
  · exact absurd (hu.trans hv.symm) hne
  · rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem green_of_adj_of_red {u v : V} (h : G.Adj u v) (hu : c u = .red) :
    c v = .green := by
  have hne := c.valid h
  cases hv : c v
  · rfl
  · exact absurd (hu.trans hv.symm) hne

-- Each edge has one of two orientations, and witnesses positivity of both degrees.
omit [DecidableEq V] in
private theorem edge_colors (hkG : ∀ v, c v = .green → G.degree v = kG)
    (hkR : ∀ v, c v = .red → G.degree v = kR) {u v : V} (h : G.Adj u v) :
    0 < kG ∧ 0 < kR ∧ ((c u = .green ∧ c v = .red) ∨ (c u = .red ∧ c v = .green)) := by
  cases hu : c u
  · have hv := red_of_adj_of_green h hu
    exact ⟨hkG u hu ▸ h.degree_pos_left, hkR v hv ▸ h.degree_pos_right, Or.inl ⟨rfl, hv⟩⟩
  · have hv := green_of_adj_of_red h hu
    exact ⟨hkG v hv ▸ h.degree_pos_right, hkR u hu ▸ h.degree_pos_left, Or.inr ⟨rfl, hv⟩⟩

-- A function is harmonic if the two contributions across every cut edge cancel.
private theorem sum_transitionMatrix_mul_of_edge {a b : V → ℝ} (hG : G.Connected)
    (ha : ∀ v, 0 < a v) (hb : ∀ v, 0 < b v) (S : Finset V) (g : Finset V → ℝ)
    (h : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v →
      a u * (G.degree u : ℝ)⁻¹ * (g (insert v S) - g S) +
        b v * (G.degree v : ℝ)⁻¹ * (g (S.erase u) - g S) = 0) :
    ∑ T, transitionMatrix G a b S T * g T = g S := by
  have : Nonempty V := hG.nonempty
  refine sum_transitionMatrix_mul_eq_of_sum_cut ha hb S g ?_
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
  have hv' := (mem_sdiff.mp hv).2
  by_cases hadj : G.Adj u v
  · rw [dispersal_of_adj hadj, dispersal_of_adj hadj.symm]
    exact h u hu v hv' hadj
  · have huv : u ≠ v := fun e => hv' (e ▸ hu)
    rw [dispersal_eq_zero huv hadj, dispersal_eq_zero huv.symm fun e => hadj e.symm]
    simp

-- On a connected graph with a proper coloring, green nodes of degree `k_G`, red nodes of degree
-- `k_R` and positive fitness values, the product `ζ^S = ∏_{x ∈ S} ζ_x` solves the first-step
-- equations at every mutant set `S` (the source's Eqs. (11)–(14) and (17)).
private theorem sum_transitionMatrix_mul_prod (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR)
    (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR) (S : Finset V) :
    ∑ T, transitionMatrix G (colorFitness c aG aR) (colorFitness c bG bR) S T *
        ∏ x ∈ T, colorFitness c (zetaGreen aG aR bG bR kG kR) (zetaRed aG aR bG bR kG kR) x =
      ∏ x ∈ S, colorFitness c (zetaGreen aG aR bG bR kG kR) (zetaRed aG aR bG bR kG kR) x := by
  refine sum_transitionMatrix_mul_of_edge hG (colorFitness_pos c haG haR)
    (colorFitness_pos c hbG hbR) S _ fun u hu v hv' hadj => ?_
  obtain ⟨hG0, hR0, hcolors⟩ := edge_colors hkG hkR hadj
  rw [prod_insert hv', ← mul_prod_erase S _ hu]
  set P := ∏ x ∈ S.erase u,
    colorFitness c (zetaGreen aG aR bG bR kG kR) (zetaRed aG aR bG bR kG kR) x
  rcases hcolors with ⟨hcu, hcv⟩ | ⟨hcu, hcv⟩
  · rw [hkG u hcu, hkR v hcv]
    simp only [colorFitness, hcu, hcv, ite_true, reduceCtorEq, ite_false]
    linear_combination P * edge_green haG haR hbG hbR hG0 hR0
  · rw [hkR u hcu, hkG v hcv]
    simp only [colorFitness, hcu, hcv, ite_true, reduceCtorEq, ite_false]
    linear_combination P * edge_red haG haR hbG hbR hG0 hR0

-- On a connected graph with a proper coloring, green nodes of degree `k_G`, red nodes of degree
-- `k_R` and positive fitness values with `a_G a_R = b_G b_R`, the sum `∑_{x ∈ S} m_x`, with
-- `m_x = a_G k_R` on green and `m_x = b_R k_G` on red nodes, solves the first-step equations at
-- every mutant set `S`.
private theorem sum_transitionMatrix_mul_sum (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR)
    (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR) (hD : aG * aR = bG * bR)
    (S : Finset V) :
    ∑ T, transitionMatrix G (colorFitness c aG aR) (colorFitness c bG bR) S T *
        ∑ x ∈ T, colorFitness c (aG * kR) (bR * kG) x =
      ∑ x ∈ S, colorFitness c (aG * kR) (bR * kG) x := by
  refine sum_transitionMatrix_mul_of_edge hG (colorFitness_pos c haG haR)
    (colorFitness_pos c hbG hbR) S _ fun u hu v hv' hadj => ?_
  obtain ⟨hG0, hR0, hcolors⟩ := edge_colors hkG hkR hadj
  rw [sum_insert hv', ← add_sum_erase S _ hu]
  rcases hcolors with ⟨hcu, hcv⟩ | ⟨hcu, hcv⟩
  · rw [hkG u hcu, hkR v hcv]
    simp only [colorFitness, hcu, hcv, ite_true, reduceCtorEq, ite_false]
    field_simp
    ring
  · rw [hkR u hcu, hkG v hcv]
    simp only [colorFitness, hcu, hcv, ite_true, reduceCtorEq, ite_false]
    field_simp
    linear_combination (kG : ℝ) * kR * hD

-- On a connected graph with a proper coloring, green nodes of degree `k_G`, red nodes of degree
-- `k_R` and positive fitness values, if `ζ^V ≠ 1` then the fixation probability from a mutant set
-- `S` is `ρ_A(S) = (1 - ζ^S) / (1 - ζ^V)`, the source's Eq. (16).
theorem fixationProbFrom_eq_prod (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR)
    (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR)
    (hZ : ∏ x, colorFitness c (zetaGreen aG aR bG bR kG kR) (zetaRed aG aR bG bR kG kR) x ≠ 1)
    (S : Finset V) :
    fixationProbFrom G (colorFitness c aG aR) (colorFitness c bG bR) S =
      (1 - ∏ x ∈ S, colorFitness c (zetaGreen aG aR bG bR kG kR) (zetaRed aG aR bG bR kG kR) x) /
        (1 - ∏ x, colorFitness c (zetaGreen aG aR bG bR kG kR) (zetaRed aG aR bG bR kG kR) x) := by
  have ha := colorFitness_pos c haG haR
  have hb := colorFitness_pos c hbG hbR
  have hden : 1 - ∏ x, colorFitness c (zetaGreen aG aR bG bR kG kR)
      (zetaRed aG aR bG bR kG kR) x ≠ 0 := sub_ne_zero.mpr (Ne.symm hZ)
  refine fixationProbFrom_eq_of_harmonic hG ha hb
    (φ := fun T => (1 - ∏ x ∈ T, colorFitness c (zetaGreen aG aR bG bR kG kR)
      (zetaRed aG aR bG bR kG kR) x) /
        (1 - ∏ x, colorFitness c (zetaGreen aG aR bG bR kG kR) (zetaRed aG aR bG bR kG kR) x))
    (by simp) (div_self hden) (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div, mul_sub, mul_one, sum_sub_distrib]
  have : Nonempty V := hG.nonempty
  rw [Matrix.sum_row_of_mem_rowStochastic (transitionMatrix_mem_rowStochastic (G := G) ha hb),
    sum_transitionMatrix_mul_prod hG hkG hkR haG haR hbG hbR]

-- On a connected graph with a proper coloring, green nodes of degree `k_G`, red nodes of degree
-- `k_R` and positive fitness values with `a_G a_R = b_G b_R`, if the total weight `∑_x m_x` is
-- nonzero then the fixation probability from a mutant set `S` is `∑_{x ∈ S} m_x / ∑_x m_x`.
private theorem fixationProbFrom_eq_sum_div (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR)
    (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR) (hD : aG * aR = bG * bR)
    (hM : ∑ x, colorFitness c (aG * kR) (bR * kG) x ≠ 0) (S : Finset V) :
    fixationProbFrom G (colorFitness c aG aR) (colorFitness c bG bR) S =
      (∑ x ∈ S, colorFitness c (aG * kR) (bR * kG) x) /
        ∑ x, colorFitness c (aG * kR) (bR * kG) x := by
  have ha := colorFitness_pos c haG haR
  have hb := colorFitness_pos c hbG hbR
  refine fixationProbFrom_eq_of_harmonic hG ha hb
    (φ := fun T => (∑ x ∈ T, colorFitness c (aG * kR) (bR * kG) x) /
      ∑ x, colorFitness c (aG * kR) (bR * kG) x)
    (by simp) (div_self hM) (fun T _ _ => ?_) S
  simp_rw [mul_div_assoc', ← sum_div]
  rw [sum_transitionMatrix_mul_sum hG hkG hkR haG haR hbG hbR hD]

-- On a connected graph with at least two nodes and a proper coloring whose green nodes have
-- degree `k_G` and red nodes degree `k_R`, both colors occur and both degrees are positive.
omit [DecidableEq V] in
private theorem pos_of_nontrivial [Nontrivial V] (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR) :
    0 < kG ∧ 0 < kR ∧ 0 < #{v | c v = .green} ∧ 0 < #{v | c v = .red} := by
  obtain ⟨v⟩ := hG.nonempty
  obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  obtain ⟨hG0, hR0, hcolors⟩ := edge_colors hkG hkR hvw
  refine ⟨hG0, hR0, ?_⟩
  rcases hcolors with ⟨hcv, hcw⟩ | ⟨hcv, hcw⟩
  · exact ⟨card_pos.mpr ⟨v, by simp [hcv]⟩, card_pos.mpr ⟨w, by simp [hcw]⟩⟩
  · exact ⟨card_pos.mpr ⟨w, by simp [hcw]⟩, card_pos.mpr ⟨v, by simp [hcv]⟩⟩

-- On a connected graph with a proper coloring, green nodes of degree `k_G`, red nodes of degree
-- `k_R` and positive fitness values with `a_G a_R ≠ b_G b_R`, the denominator
-- `1 - ζ_G ^ N_G * ζ_R ^ N_R` does not vanish.
omit [DecidableEq V] in
private theorem prod_zeta_ne_one (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR)
    (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR) (hD : aG * aR ≠ bG * bR) :
    zetaGreen aG aR bG bR kG kR ^ #{v | c v = .green} *
      zetaRed aG aR bG bR kG kR ^ #{v | c v = .red} ≠ 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- a single node, of degree `0`
    obtain ⟨v⟩ := hG.nonempty
    have hdeg : G.degree v = 0 := SimpleGraph.degree_eq_zero_of_subsingleton v
    rw [← prod_colorFitness, Fintype.prod_subsingleton _ v, colorFitness]
    cases hcv : c v
    · rw [ite_eq_left rfl, ← hkG v hcv, hdeg]
      exact zetaGreen_ne_one_of_degree_zero haG haR hD kR
    · rw [ite_eq_right (by decide), ← hkR v hcv, hdeg]
      rw [mul_comm aG aR, mul_comm bG bR] at hD
      exact zetaGreen_ne_one_of_degree_zero haR haG hD kG
  · obtain ⟨hkG0, hkR0, hNG, hNR⟩ := pos_of_nontrivial hG hkG hkR
    have hG1 := one_sub_zetaGreen (bG := bG) (kR := kR) haG haR hbR (Or.inl hkG0)
    have hR1 := one_sub_zetaRed (bR := bR) (kR := kR) haG haR hbG (Or.inl hkG0)
    have hzG := zetaGreen_pos (kR := kR) haG haR hbG hbR (Or.inl hkG0)
    have hzR := zetaRed_pos (kR := kR) haG haR hbG hbR (Or.inl hkG0)
    have hY : 0 < aR * (aG * kR + bR * kG) := by positivity
    have hX : 0 < aG * (aR * kG + bG * kR) := by positivity
    rcases lt_or_gt_of_ne hD with hlt | hgt
    · -- `a_G a_R < b_G b_R`: both constants exceed `1`
      have h1 : 1 < zetaGreen aG aR bG bR kG kR := by
        rw [← sub_neg, hG1]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)) hY
      have h2 : 1 < zetaRed aG aR bG bR kG kR := by
        rw [← sub_neg, hR1]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)) hX
      exact (one_lt_mul_of_lt_of_le (one_lt_pow₀ h1 hNG.ne') (one_le_pow₀ h2.le)).ne'
    · -- `a_G a_R > b_G b_R`: both constants lie in `(0, 1)`
      have h1 : zetaGreen aG aR bG bR kG kR < 1 := by
        rw [← sub_pos, hG1]
        exact div_pos (mul_pos (by positivity) (sub_pos.mpr hgt)) hY
      have h2 : zetaRed aG aR bG bR kG kR < 1 := by
        rw [← sub_pos, hR1]
        exact div_pos (mul_pos (by positivity) (sub_pos.mpr hgt)) hX
      exact ((mul_le_of_le_one_right (pow_nonneg hzG.le _) (pow_le_one₀ hzR.le h2.le)).trans_lt
        (pow_lt_one₀ hzG.le h1 hNG.ne')).ne

-- On a connected graph with a proper coloring, green nodes of degree `k_G`, red nodes of degree
-- `k_R` and positive fitness values with `a_G a_R ≠ b_G b_R`, `ρ_A` is given by the formula.
theorem fixationProb_eq_fixationFormula (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR)
    (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR) (hD : aG * aR ≠ bG * bR) :
    fixationProb G (colorFitness c aG aR) (colorFitness c bG bR) =
      fixationFormula aG aR bG bR #{v | c v = .green} #{v | c v = .red} kG kR := by
  have : Nonempty V := hG.nonempty
  have hZ := prod_zeta_ne_one hG hkG hkR haG haR hbG hbR hD
  rw [← prod_colorFitness] at hZ
  have hden : 1 - ∏ x, colorFitness c (zetaGreen aG aR bG bR kG kR)
      (zetaRed aG aR bG bR kG kR) x ≠ 0 := sub_ne_zero.mpr (Ne.symm hZ)
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : ((#{v | c v = .green} : ℕ) : ℝ) + #{v | c v = .red} = Fintype.card V := by
    exact_mod_cast card_green_add_card_red c
  simp only [fixationProb, fixationFormula,
    fixationProbFrom_eq_prod hG hkG hkR haG haR hbG hbR hZ, prod_singleton]
  rw [← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_colorFitness,
    ← prod_colorFitness, hcard]
  field_simp

-- On a connected graph with a proper coloring, green nodes of degree `k_G`, red nodes of degree
-- `k_R` and positive fitness values with `a_G a_R = b_G b_R`, `ρ_A = 1 / N`.
theorem fixationProb_eq_inv_card (hG : G.Connected)
    (hkG : ∀ v, c v = .green → G.degree v = kG) (hkR : ∀ v, c v = .red → G.degree v = kR)
    (haG : 0 < aG) (haR : 0 < aR) (hbG : 0 < bG) (hbR : 0 < bR) (hD : aG * aR = bG * bR) :
    fixationProb G (colorFitness c aG aR) (colorFitness c bG bR) = 1 / Fintype.card V := by
  have ha := colorFitness_pos c haG haR
  have hb := colorFitness_pos c hbG hbR
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨v⟩ := hG.nonempty
    have hu : ({v} : Finset V) = univ := eq_univ_of_forall fun x => by simp [Subsingleton.elim x v]
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun x => Subsingleton.elim x v⟩
    simp only [fixationProb, hc]
    rw [Fintype.sum_subsingleton _ v, hu, fixationProbFrom_univ ha hb]
  · obtain ⟨hkG0, hkR0, hNG, hNR⟩ := pos_of_nontrivial hG hkG hkR
    have hM : 0 < ∑ x, colorFitness c (aG * kR) (bR * kG) x := by
      exact sum_pos (fun x _ => colorFitness_pos c (by positivity) (by positivity) x) univ_nonempty
    simp only [fixationProb,
      fixationProbFrom_eq_sum_div hG hkG hkR haG haR hbG hbR hD hM.ne', sum_singleton]
    rw [← sum_div, div_self hM.ne']

end Fixation

/-! ### The complete bipartite graph -/

section CompleteBipartite

variable (n : ℕ)

-- The coloring of `K_{n,n}` has `n` nodes of each color.
private theorem card_green_bipartiteColoring :
    #{v | bipartiteColoring n n v = .green} = n := by
  have : ({v | bipartiteColoring n n v = .green} : Finset (Fin n ⊕ Fin n)) =
      univ.map Function.Embedding.inl := by
    ext v
    cases v <;> simp [bipartiteColoring_inl, bipartiteColoring_inr]
  rw [this, card_map, card_univ, Fintype.card_fin]

private theorem card_red_bipartiteColoring :
    #{v | bipartiteColoring n n v = .red} = n := by
  have : ({v | bipartiteColoring n n v = .red} : Finset (Fin n ⊕ Fin n)) =
      univ.map Function.Embedding.inr := by
    ext v
    cases v <;> simp [bipartiteColoring_inl, bipartiteColoring_inr]
  rw [this, card_map, card_univ, Fintype.card_fin]

end CompleteBipartite

/-! ### The theorem -/

section Main

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Birth-death fixation formula on properly two-colored biregular graphs** (Kaveh, McAvoy,
Chatterjee and Nowak 2020, Theorem 1). Let `G` be a connected finite simple graph on `N` nodes with
a proper coloring `c` by green and red (adjacent nodes have different colors), `N_G` green and
`N_R` red nodes, every green node of degree `k_G` and every red node of degree `k_R`. A type `A` of
fitness `a_G` on green and `a_R` on red nodes and a type `B` of fitness `b_G` and `b_R`, all
positive, evolve by the birth-death Moran process (`BirthDeathMoran.transitionMatrix`: an
individual is chosen to reproduce with probability proportional to its fitness, and its offspring
replaces a uniformly random neighbour). Let
`ζ_G = b_R (a_R k_G + b_G k_R) / (a_R (a_G k_R + b_R k_G))` and
`ζ_R = b_G (a_G k_R + b_R k_G) / (a_G (a_R k_G + b_G k_R))`, with Lean's convention `x / 0 = 0`
(their denominators vanish only when `k_G = k_R = 0`, which happens only on the graph with one
node), and let `ρ_A` and `ρ_B` be the fixation probabilities (`BirthDeathMoran.fixationProb`) of a
single `A` placed at a uniformly random node among `B` and of a single `B` placed at a uniformly
random node among `A`. Then:

1. counting edges, `N_G k_G = N_R k_R`;
2. if `a_G a_R ≠ b_G b_R`, then
   `ρ_A = (1 - (N_G ζ_G + N_R ζ_R) / N) / (1 - ζ_G ^ N_G * ζ_R ^ N_R)`;
3. if `a_G a_R = b_G b_R`, then `ρ_A = 1 / N`;
4. `ρ_B` is given by items 2 and 3 with the roles of `(a_G, a_R)` and `(b_G, b_R)` exchanged;
5. `ρ_A` and `ρ_B` depend on the graph only through `(N_G, N_R, k_G, k_R)`:
   `ρ_A = F(a_G, a_R, b_G, b_R)` and `ρ_B = F(b_G, b_R, a_G, a_R)` (`biregularFixation`), where
   `F(x_G, x_R, y_G, y_R)` is the right-hand side of item 2, with `N_G + N_R` for `N` and
   `(x_G, x_R, y_G, y_R)` in place of `(a_G, a_R, b_G, b_R)`, when `x_G x_R ≠ y_G y_R`, and
   `1 / (N_G + N_R)` otherwise. So, applied to two graphs as above with the same `N_G`, `N_R`,
   `k_G` and `k_R`, the theorem gives them the same `ρ_A` and the same `ρ_B`;
6. if `k_G = k_R` (`G` is regular) and `G` has at least two nodes, then `N_G = N_R`, and `G` has
   the same `ρ_A` and `ρ_B` as the complete bipartite graph `K_{N/2,N/2}` with its first part
   green and its second part red, whatever the degree.

Source: K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic
graphs", PLoS Comput. Biol. 16 (2020) e1008402: Eq. (1) (the color-to-fitness matrix), Theorem 1
and Eq. (2) (item 2), Remark 1 (item 1), and the Appendix: Eqs. (11)–(24) (the proof), the two
sentences after Eq. (24) (item 4, by swapping the roles of `A` and `B`, and item 6), and the end
of the proof of Theorem 2 (item 3: `ρ_A = 1/N` exactly when `a_G a_R = b_G b_R`, which the
source obtains from Eq. (26) by Rolle's theorem). In the `N_R` term of the numerator of its
Eq. (3) for `ρ_B`, the source prints the denominator `b_G (a_R k_G + a_G k_R)` where the exchange
gives `b_G (b_R k_G + a_G k_R)`; the same factor in the denominator of Eq. (3) is printed
correctly. Derived here: item 5, read off from items 2 and 3; the proof of item 3, from a
martingale that is linear in the state, as the formula of item 2 reads `0 / 0` in that case; and
the restriction of item 6 to graphs with at least two nodes, as the graph with one node is regular
with `N_G ≠ N_R`. -/
theorem fixationProb_twoColored_biregular (hG : G.Connected) (c : G.Coloring NodeColor)
    {kG kR : ℕ} (hkG : ∀ v, c v = .green → G.degree v = kG)
    (hkR : ∀ v, c v = .red → G.degree v = kR) {aG aR bG bR : ℝ} (haG : 0 < aG) (haR : 0 < aR)
    (hbG : 0 < bG) (hbR : 0 < bR) :
    #{v | c v = .green} * kG = #{v | c v = .red} * kR ∧
    (aG * aR ≠ bG * bR →
      fixationProb G (colorFitness c aG aR) (colorFitness c bG bR) =
        (1 - (#{v | c v = .green} * zetaGreen aG aR bG bR kG kR +
            #{v | c v = .red} * zetaRed aG aR bG bR kG kR) / Fintype.card V) /
          (1 - zetaGreen aG aR bG bR kG kR ^ #{v | c v = .green} *
            zetaRed aG aR bG bR kG kR ^ #{v | c v = .red})) ∧
    (aG * aR = bG * bR →
      fixationProb G (colorFitness c aG aR) (colorFitness c bG bR) = 1 / Fintype.card V) ∧
    (bG * bR ≠ aG * aR →
      fixationProb G (colorFitness c bG bR) (colorFitness c aG aR) =
        (1 - (#{v | c v = .green} * zetaGreen bG bR aG aR kG kR +
            #{v | c v = .red} * zetaRed bG bR aG aR kG kR) / Fintype.card V) /
          (1 - zetaGreen bG bR aG aR kG kR ^ #{v | c v = .green} *
            zetaRed bG bR aG aR kG kR ^ #{v | c v = .red})) ∧
    (bG * bR = aG * aR →
      fixationProb G (colorFitness c bG bR) (colorFitness c aG aR) = 1 / Fintype.card V) ∧
    (fixationProb G (colorFitness c aG aR) (colorFitness c bG bR) =
        biregularFixation aG aR bG bR #{v | c v = .green} #{v | c v = .red} kG kR ∧
      fixationProb G (colorFitness c bG bR) (colorFitness c aG aR) =
        biregularFixation bG bR aG aR #{v | c v = .green} #{v | c v = .red} kG kR) ∧
    (kG = kR → 1 < Fintype.card V →
      #{v | c v = .green} = #{v | c v = .red} ∧
      fixationProb G (colorFitness c aG aR) (colorFitness c bG bR) =
        fixationProb (completeBipartiteGraph (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2)))
          (colorFitness (bipartiteColoring _ _) aG aR)
          (colorFitness (bipartiteColoring _ _) bG bR) ∧
      fixationProb G (colorFitness c bG bR) (colorFitness c aG aR) =
        fixationProb (completeBipartiteGraph (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2)))
          (colorFitness (bipartiteColoring _ _) bG bR)
          (colorFitness (bipartiteColoring _ _) aG aR)) := by
  have : Nonempty V := hG.nonempty
  have hcard : ((#{v | c v = .green} : ℕ) : ℝ) + #{v | c v = .red} = Fintype.card V := by
    exact_mod_cast card_green_add_card_red c
  -- counting edges: each edge has one green and one red end
  have hedge : #{v | c v = .green} * kG = #{v | c v = .red} * kR := by
    have hbip : G.IsBipartiteWith ↑({v | c v = .green} : Finset V)
        ↑({v | c v = .red} : Finset V) := by
      refine ⟨?_, fun v w h => ?_⟩
      · rw [Finset.disjoint_coe, disjoint_filter]
        intro v _ h1 h2
        rw [h1] at h2
        exact absurd h2 (by simp)
      · cases hv : c v
        · exact Or.inl ⟨by simp [hv], by simp [red_of_adj_of_green h hv]⟩
        · exact Or.inr ⟨by simp [hv], by simp [green_of_adj_of_red h hv]⟩
    have h := SimpleGraph.isBipartiteWith_sum_degrees_eq hbip
    rw [sum_congr rfl fun v hv => hkG v (mem_filter.mp hv).2,
      sum_congr rfl fun v hv => hkR v (mem_filter.mp hv).2, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul] at h
    exact h
  refine ⟨hedge, fun hD => ?_, fun hD => ?_, fun hD => ?_, fun hD => ?_, ?_, ?_⟩
  · rw [fixationProb_eq_fixationFormula hG hkG hkR haG haR hbG hbR hD, fixationFormula, hcard]
  · exact fixationProb_eq_inv_card hG hkG hkR haG haR hbG hbR hD
  · rw [fixationProb_eq_fixationFormula hG hkG hkR hbG hbR haG haR hD, fixationFormula, hcard]
  · exact fixationProb_eq_inv_card hG hkG hkR hbG hbR haG haR hD
  · -- the fixation probabilities are a function of `(N_G, N_R, k_G, k_R)` and the fitness values
    constructor
    · by_cases hD : aG * aR = bG * bR
      · rw [fixationProb_eq_inv_card hG hkG hkR haG haR hbG hbR hD, biregularFixation,
          ite_eq_left hD, hcard]
      · rw [fixationProb_eq_fixationFormula hG hkG hkR haG haR hbG hbR hD, biregularFixation,
          ite_eq_right hD]
    · by_cases hD : bG * bR = aG * aR
      · rw [fixationProb_eq_inv_card hG hkG hkR hbG hbR haG haR hD, biregularFixation,
          ite_eq_left hD, hcard]
      · rw [fixationProb_eq_fixationFormula hG hkG hkR hbG hbR haG haR hD, biregularFixation,
          ite_eq_right hD]
  · -- a regular graph and the complete bipartite graph `K_{N/2,N/2}`
    intro hk h1
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨hkG0, hkR0, hNG0, -⟩ := pos_of_nontrivial hG hkG hkR
    have hNGR : #{v | c v = .green} = #{v | c v = .red} := by
      rw [hk] at hedge
      exact Nat.eq_of_mul_eq_mul_right hkR0 hedge
    have hn : Fintype.card V / 2 = #{v | c v = .green} := by
      rw [← card_green_add_card_red c, ← hNGR]
      omega
    have hn0 : 0 < Fintype.card V / 2 := hn ▸ hNG0
    set n := Fintype.card V / 2 with hn_def
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hK : (completeBipartiteGraph (Fin n) (Fin n)).Connected :=
      SimpleGraph.connected_completeBipartiteGraph
    have hKG : ∀ v, bipartiteColoring n n v = .green →
        (completeBipartiteGraph (Fin n) (Fin n)).degree v = n := by
      rintro (i | j) h
      · rw [SimpleGraph.degree_completeBipartiteGraph_inl, Fintype.card_fin]
      · simp [bipartiteColoring_inr] at h
    have hKR : ∀ v, bipartiteColoring n n v = .red →
        (completeBipartiteGraph (Fin n) (Fin n)).degree v = n := by
      rintro (i | j) h
      · simp [bipartiteColoring_inl] at h
      · rw [SimpleGraph.degree_completeBipartiteGraph_inr, Fintype.card_fin]
    have hcardK : Fintype.card (Fin n ⊕ Fin n) = Fintype.card V := by
      rw [Fintype.card_sum, Fintype.card_fin, ← card_green_add_card_red c, ← hNGR, hn]
    have hdiag (xG xR yG yR : ℝ) : fixationFormula xG xR yG yR #{v | c v = .green}
        #{v | c v = .red} kG kR =
        fixationFormula xG xR yG yR #{v | bipartiteColoring n n v = .green}
          #{v | bipartiteColoring n n v = .red} n n := by
      rw [card_green_bipartiteColoring, card_red_bipartiteColoring, ← hNGR, ← hn, hk]
      simp only [fixationFormula, zetaGreen_diag hkR0.ne', zetaRed_diag hkR0.ne',
        zetaGreen_diag hn0.ne', zetaRed_diag hn0.ne']
    refine ⟨hNGR, ?_, ?_⟩
    · by_cases hD : aG * aR = bG * bR
      · rw [fixationProb_eq_inv_card hG hkG hkR haG haR hbG hbR hD,
          fixationProb_eq_inv_card hK hKG hKR haG haR hbG hbR hD, hcardK]
      · rw [fixationProb_eq_fixationFormula hG hkG hkR haG haR hbG hbR hD,
          fixationProb_eq_fixationFormula hK hKG hKR haG haR hbG hbR hD, hdiag]
    · by_cases hD : bG * bR = aG * aR
      · rw [fixationProb_eq_inv_card hG hkG hkR hbG hbR haG haR hD,
          fixationProb_eq_inv_card hK hKG hKR hbG hbR haG haR hD, hcardK]
      · rw [fixationProb_eq_fixationFormula hG hkG hkR hbG hbR haG haR hD,
          fixationProb_eq_fixationFormula hK hKG hKR hbG hbR haG haR hD, hdiag]

end Main

end Domains.Biology.Ecology.TwoColoredMoran
