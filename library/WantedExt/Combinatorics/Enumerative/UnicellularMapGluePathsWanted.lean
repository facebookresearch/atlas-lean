/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.UnicellularMapGluePaths

/-!
# The generating function of unicellular maps of genus `g` in glue-path form

For `g ≥ 1`, the generating function `C_g(z) = ∑ₙ ε_g(n) zⁿ` of rooted unicellular maps of genus
`g` by number of edges is the glue-path series
`∑_{t=0}^{g-1} a_t^{(g)} Cat(2g + t) z^{2g+t} / (1 - 4z)^{2g+t+1/2}`
(`MetaMathlibExt.UnicellularMap.gluePathFormula g`), whose coefficients `a_t^{(g)}` are sums over
label sequences starting at `t₁ = 1`. Here `C_g` is the generating function of linear chord
diagrams of genus `g` by number of chords, `MetaMathlibExt.HarerZagier.chordSeries g`: a rooted
unicellular map with `n` edges is encoded as such a diagram by the pairing of its `2n` half-edges,
labelled in the order of its face from the root.

Sources: the ATLAS roadmap page *Generating function of unicellular maps of genus g* (its setting
and its theorem), after [F. W. D. Huang and C. M. Reidys, *Shapes of topological RNA structures*
(Section 3, Theorem 2, equations (3.5) and (3.6), for the identity; Section 2.2, Definition 2,
equation (2.3) and the Poincaré dual, p. 6, for the encoding)][huang2014shapes], which writes the
inner sum of (3.6) over the integer sequences with `0 = t₀ = t₁ ≤ t₂ ≤ ⋯ ≤ t_r = r - t`.
-/

public section

namespace WantedExt.Combinatorics.Enumerative.UnicellularMapGluePathsWanted

open MetaMathlibExt.HarerZagier MetaMathlibExt.UnicellularMap

/-- **Unicellular maps of genus $g$ are counted by the glue-path series.** For every $g \ge 1$,

$$C_g(z) = \sum_{t=0}^{g-1} a^{(g)}_t \, \mathrm{Cat}(2g + t) \,
\frac{z^{2g+t}}{(1 - 4z)^{2g+t+1/2}}$$

in $\mathbb{Q}[[z]]$. Here $C_g(z) = \sum_{n \ge 0} \epsilon_g(n) z^n$, where $\epsilon_g(n)$ is the
number of fixed-point-free involutions $\sigma$ of $\{0, \dots, 2n - 1\}$ with
$(n + 1 - b)/2 = g$, the quotient taken in the natural numbers, $b$ being the number of cycles of
$\gamma \circ \sigma$ and $\gamma$ the map that sends $i$ to $i + 1$ for $i < 2n - 1$ and $2n - 1$
to $0$; these involutions are the linear chord diagrams of genus $g$ with $n$ chords. They encode
the rooted unicellular maps of genus $g$ with $n$ edges, and $\epsilon_g(n)$ is the number of
these maps: labelling the $2n$ half-edges of such a map $0, \dots, 2n - 1$ in the order of its
single face, starting at the root, the map is the involution $\sigma$ that pairs its half-edges
into edges, and $b$ is its number of vertices.
Further, $\mathrm{Cat}(m) = \frac{1}{m+1}\binom{2m}{m}$ is the $m$-th Catalan number,
$(1 - 4z)^{-(m + 1/2)}$ is read as the $(2m + 1)$-st power of the central binomial series
$\sum_{k \ge 0} \binom{2k}{k} z^k$, and, for $0 \le t \le g - 1$,

$$a^{(g)}_t = \sum_{r=1}^{g} \sum_{(g_i)} \sum_{(t_i)} \prod_{i=1}^{r} \frac{1}{2 g_i}
\binom{2g + t + t_i - (2 g_{i-1} + (i - 1))}{2 (g_i - g_{i-1}) + 1},$$

where, for each $r$, the middle sum runs over the integer sequences
$0 = g_0 < g_1 < \dots < g_r = g$, the inner sum over the integer sequences $t_1, \dots, t_r$
with $t_1 = 1$, $t_r = r - t$ and $t_{i+1} - t_i \in \{0, 1\}$ for $1 \le i < r$, and the
differences $2g + t + t_i - (2 g_{i-1} + (i - 1))$ and $r - t$ are taken in the natural numbers.

Source: the ATLAS roadmap page *Generating function of unicellular maps of genus g*, after
[F. W. D. Huang and C. M. Reidys, *Shapes of topological RNA structures* (Section 3, Theorem 2,
equations (3.5) and (3.6))][huang2014shapes], which states the identity with the inner sum of
(3.6) over the integer sequences with $0 = t_0 = t_1 \le t_2 \le \dots \le t_r = r - t$, and whose
Section 2.2 (Definition 2, equation (2.3) and the Poincaré dual, p. 6) gives the duality between
unicellular maps and diagrams with the backbone collapsed, with $2 - 2g = 1 - n + b$ for $n$ arcs
and $b$ boundary components. -/
theorem_wanted chordSeries_eq_gluePathFormula {g : ℕ} (hg : 1 ≤ g) :
    chordSeries g = gluePathFormula g

end WantedExt.Combinatorics.Enumerative.UnicellularMapGluePathsWanted
