/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Caccetta–Häggkvist directed triangle conjecture

Records the girth-3 case of the Caccetta–Häggkvist conjecture (optimization constant `96a`,
implying $C_{96} = 1/3$) as a `theorem_wanted` target on Mathlib's `Digraph`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.CaccettaHaggkvistTriangleConjectureWanted

/-- **Caccetta–Häggkvist directed triangle conjecture.** Let $D$ be a finite simple oriented graph
on $n \ge 1$ vertices, represented as a Mathlib `Digraph (Fin n)` satisfying the asymmetry
condition `∀ u v, D.Adj u v → ¬ D.Adj v u` (which rules out both self-loops, by taking $u = v$,
and directed $2$-cycles). If every vertex $v$ has out-degree at least $n / 3$ (written in exact
integer form as $n \le 3 d^+(v)$), then $D$ contains a directed triangle: vertices $u, v, w$ with
arcs $u \to v$, $v \to w$, and $w \to u$ (necessarily pairwise distinct by asymmetry).

The circulant oriented graphs $C_{3r+1}(1, \dots, r)$ on $n = 3r + 1$ vertices have out-degree
$r$ and no directed triangle, giving the lower bound $C_{96} \ge 1/3$; this conjecture implies
$C_{96} = 1/3$. As of 13 December 2026, *Optimization Constants in Mathematics* (constant 96a,
commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) records the best peer-reviewed
upper bound $C_{96} \le 0.3465$ (Hladký, Král' and Norin, 2017), the 2018 thesis bound
$0.3390$ (de Joannis de Verclos), and 2026 unrefereed flag-algebra preprints down to $0.3385$,
while the Caccetta–Häggkvist conjecture remains open; this `theorem_wanted` target neither proves
nor assumes it.

Source: L. Caccetta and R. Häggkvist, *On minimal digraphs with given girth*, Proc. 9th
Southeastern Conf. on Combinatorics, Graph Theory and Computing, Congr. Numer. **XXI** (1978),
181–187; J. Hladký, D. Král' and S. Norin, *Counting flags in triangle-free digraphs*,
Combinatorica **37** (2017), 49–76; D. Davis, P. Ivanisvili, T. Tao and contributors,
*Optimization Constants in Mathematics* (2026), constant 96a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/96a.md. -/
public theorem_wanted caccettaHaggkvistTriangleConjecture {n : ℕ} (hn : 1 ≤ n)
    (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (hasymm : ∀ u v : Fin n, D.Adj u v → ¬ D.Adj v u)
    (hdeg : ∀ v : Fin n, n ≤ 3 * (Finset.univ.filter fun w => D.Adj v w).card) :
    ∃ u v w : Fin n, D.Adj u v ∧ D.Adj v w ∧ D.Adj w u

end MathlibExt.GraphTheory.CaccettaHaggkvistTriangleConjectureWanted
