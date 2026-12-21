/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Defs.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

namespace WantedExt.MeasureTheory.ConstOneCompactSupportWanted

/-- **Constant one obstructs compact-support approximation in $L^\infty$.** For Lebesgue measure
on $\mathbb R^n$ with $n \ge 1$, every function $f$ in $L^\infty(\mathbb R^n)$ of compact support
(the closure of $\{x : f(x) \ne 0\}$ is compact) satisfies $\|1 - f\|_\infty \ge 1$; so the
constant function $1$ cannot be approximated in the $L^\infty$ norm by functions of compact
support. In particular, the continuous functions of compact support are not dense in
$L^\infty(\mathbb R^n)$.

Source: Juha Kinnunen, _Real Analysis_, Aalto University, 2026, §1.6 warning after Theorem 1.57
(the constant-function obstruction) and Definition 1.54 (compact support); §1.5 Definition 1.40
(the essential supremum norm). -/
theorem_wanted const_one_essSup_compactSupport {n : ℕ} (hn : 1 ≤ n) :
    (∀ f : (Fin n → ℝ) → ℝ, MemLp f ∞ volume →
      IsCompact (closure {x | f x ≠ 0}) →
      1 ≤ eLpNorm (fun x => (1 : ℝ) - f x) ∞ volume) ∧
    ¬ DenseRange (fun f : {f : C(Fin n → ℝ, ℝ) //
      MemLp f ∞ volume ∧ IsCompact (closure {x | f x ≠ 0})} =>
        (f.2.1).toLp f.1)

end WantedExt.MeasureTheory.ConstOneCompactSupportWanted
