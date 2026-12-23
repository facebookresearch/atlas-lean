/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bipartite Turán exponent `3/2` and `2`-degeneracy (Erdős Problem 113)

Erdős Problem 113 (Erdős and Simonovits): if `G` is bipartite then `ex(n; G) ≪ n^{3/2}` if and only
if `G` is `2`-degenerate, that is, `G` contains no induced subgraph with minimal degree at least
`3`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.Combinatorics.ErdosProblem146

@[expose] public section

namespace MathlibExt.GraphTheory.BipartiteTuranDegenerateErdosProblem113Wanted

open Asymptotics Filter
open MathlibExt.Combinatorics.ErdosProblem146Wanted.DegenerateExtremalClaim_refuted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #113, https://www.erdosproblems.com/113 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006727 (`EP-113`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Graphs are finite; bipartite is `G.Colorable 2`; `ex(n; G)` is Mathlib's
`SimpleGraph.extremalNumber`; `2`-degenerate is `MathlibExt`'s `SimpleGraph.IsDegenerate G 2`
(every nonempty vertex set contains a vertex with at most two neighbours in it, i.e. no induced
subgraph has minimum degree at least `3`). Compared with the formal-conjectures statement
`ErdosProblems/113.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 113 (Erdős and Simonovits): a finite bipartite graph `G` has
`ex(n; G) = O(n^{3/2})` if and only if it is `2`-degenerate. -/
def bipartiteTuranThreeHalvesIffDegenerate : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Colorable 2 →
    (Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) ↔ G.IsDegenerate 2)

/--
Resolved false: Janzer constructed, for every `ε > 0`, a `3`-regular bipartite graph `H` with `ex(n;
H) ≪ n^{4/3 + ε}`; `H` is not `2`-degenerate, which refutes the "only if" direction.
erdosproblems.com/113 lists the problem as disproved, with a formal proof in plby/lean-proofs
(`Erdos113.lean`). Source: T. F. Bloom, Erdős Problems, Problem #113,
https://www.erdosproblems.com/113 (status DISPROVED (LEAN)); resolution: O. Janzer, Disproof of a
conjecture of Erdős and Simonovits on the Turán number of graphs with minimum degree 3, Int. Math.
Res. Not. IMRN (2023), 8478-8494, for every ε > 0 a 3-regular bipartite H with ex(n; H) ≪ n^{4/3 +
ε} (erdosproblems.com/113).
-/
public theorem bipartiteTuranThreeHalvesIffDegenerate_refuted :
    ¬ bipartiteTuranThreeHalvesIffDegenerate := by
  intro h
  -- The pair-layer graph from Problem 146 contradicts the converse implication.
  obtain ⟨b, k, -, -, -, hlower⟩ :=
    eventually_manuscriptVertexCount_power_le_extremalNumber
  have hupper := (h _ _ (pairGraphOverFin_isBipartite b k)).mpr
    (pairGraphOverFin_isTwoDegenerate b k)
  have hpow : (fun x : ℝ => x ^ ((3 : ℝ) / 2)) =o[atTop] fun x => x ^ manuscriptExtremalPower := by
    refine (isLittleO_iff_tendsto' ?_).mpr ((tendsto_rpow_neg_atTop exponentGain_pos).congr' ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp [(Real.rpow_pos_of_pos hx manuscriptExtremalPower).ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_sub hx, manuscriptExtremalPower, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hsmall := hupper.trans_isLittleO (hpow.comp_tendsto tendsto_natCast_atTop_atTop)
  have hlt := hsmall.eventuallyLT_norm_of_eventually_pos (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Function.comp_apply, norm_pos_iff]
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')
  obtain ⟨d, hd, hlt⟩ := (hlower.and (manuscriptVertexCount_tendsto_atTop.eventually hlt)).exists
  simp only [Function.comp_apply, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hlt
  exact hlt.not_ge hd

end MathlibExt.GraphTheory.BipartiteTuranDegenerateErdosProblem113Wanted
