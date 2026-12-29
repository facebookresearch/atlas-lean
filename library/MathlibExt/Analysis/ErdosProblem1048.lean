/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1048.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Normed.Module.Connected
import MathlibExt.Analysis.ErdosProblem1048.Components

/-!
# Two proved cases of Erdős problem 1048

For `n ≥ 1` the component of the closed unit sublevel set of `zⁿ` containing `0` has diameter
`2`. For `r > 1` and `n ≥ 1` the closed unit sublevel set of `zⁿ - rⁿ` has exactly `n` connected
components: by `MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece_decomposition` they are
the `n` rotated copies of the image of the closed unit disc around `rⁿ` under the principal `n`-th
root.
-/

@[expose] public section

open Polynomial

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-- The sublevel set `{z : |f(z)| ≤ 1}` (cf. Erdos1043, inlined). -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/-- **Sublevel component of 0 for zⁿ has diameter 2.**
The statement that, for every natural number $n \ge 1$, the connected component containing $0$ of
$\{ z \in \mathbb{C} : |z^n| \le 1 \}$ has diameter exactly $2$ (in $[0, \infty]$).

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when all roots $z$ of a monic
polynomial $f$ satisfy $|z| \le r$ with $0 \le r \le 1/2$, the component of
$\{ z : |f(z)| \le 1 \}$ containing $0$ has diameter at least $2$, which $f(z) = z^n$ shows is
best possible. -/
def monomialDiameter : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2

/-- **Unit sublevel component of zⁿ at the origin has diameter 2.**
For every natural number $n \ge 1$, the connected component containing $0$ of
$\{ z \in \mathbb{C} : |z^n| \le 1 \}$ has diameter exactly $2$ (in $[0, \infty]$).

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when all roots $z$ of a monic
polynomial $f$ satisfy $|z| \le r$ with $0 \le r \le 1/2$, the component of
$\{ z : |f(z)| \le 1 \}$ containing $0$ has diameter at least $2$, which $f(z) = z^n$ shows is
best possible. -/
public theorem monomialDiameter_holds : monomialDiameter := by
  intro n hn
  have hdisc : levelSet ((X : ℂ[X]) ^ n) = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [levelSet, Set.mem_ofPred_eq, eval_pow, eval_X, Complex.norm_pow,
      pow_le_one_iff_of_nonneg (norm_nonneg z) (Nat.ne_of_gt hn), mem_closedBall_zero_iff]
  rw [hdisc, Metric.isPreconnected_closedBall.connectedComponentIn
    (Metric.mem_closedBall_self zero_le_one)]
  apply (ENNReal.toReal_eq_toReal_iff' Metric.isBounded_closedBall.ediam_ne_top (by simp)).mp
  rw [← Metric.diam, Metric.diam_closedBall_eq _ zero_le_one, mul_one, ENNReal.toReal_ofNat]

/-- **Sublevel sets of zⁿ - rⁿ have n components.**
The statement that, for every real $r > 1$ and every natural number $n \ge 1$, the closed sublevel
set $\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has exactly $n$ connected components.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
def componentCount : Prop :=
  ∀ (r : ℝ) (_hr : 1 < r) (n : ℕ) (_hn : 1 ≤ n)
    (f : ℂ[X]) (_hf : f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)),
    {C : Set ℂ | ∃ z ∈ levelSet f, C = connectedComponentIn (levelSet f) z}.ncard = n

/-- **Sublevel sets of zⁿ - rⁿ with r > 1 have n components.**
For every real $r > 1$ and every natural number $n \ge 1$, the closed sublevel set
$\{ z \in \mathbb{C} : |z^n - r^n| \le 1 \}$ has exactly $n$ connected components.

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, for $r > 1$ and $f(z) = z^n - r^n$,
the set $\{ z : |f(z)| \le 1 \}$ has $n$ connected components, all with diameter tending to $0$
as $n \to \infty$. -/
public theorem componentCount_holds : componentCount := by
  intro r hr n hn f hf
  subst hf
  obtain ⟨hcover, hpiece, hcomp, hdisj⟩ :=
    MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece_decomposition hr hn
  have hS : levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) =
      {z : ℂ | ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1} := by
    ext z
    simp [levelSet]
  rw [hS]
  have hset : {S : Set ℂ | ∃ z ∈ {z : ℂ | ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1},
      S = connectedComponentIn {z : ℂ | ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1} z} =
      Set.range (fun k : Fin n =>
        MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece r n k) := by
    ext S
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk, hzk⟩ := hcover z hz
      exact ⟨⟨k, hk⟩, (hcomp k hk z hzk).symm⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨z, hz⟩ := (hpiece k).1
      exact ⟨z, (hpiece k).2 hz, (hcomp k hk z hz).symm⟩
  rw [hset, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  rintro ⟨j, hj⟩ ⟨k, hk⟩ hjk
  have hjk' : MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece r n j =
      MathlibExt.Analysis.ErdosProblem1048.Components.rootPiece r n k := hjk
  obtain ⟨z, hz⟩ := (hpiece j).1
  by_contra hne
  exact Set.disjoint_left.1 (hdisj j hj k hk fun h => hne (Fin.ext h)) hz (hjk' ▸ hz)

end MathlibExt.Analysis.ErdosProblem1048Wanted
