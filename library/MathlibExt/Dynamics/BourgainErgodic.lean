/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Bourgain's polynomial ergodic theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Dynamics.BourgainErgodic` —
bourgain_polynomial_ergodic (manifest `manifests/problems/bourgain_polynomial_ergodic.toml`, rev 1,
submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Dynamics.BourgainErgodicWanted` namespace.
Mathematical statements are unchanged. This file replaces the wanted theorem with a proof.
Source: J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*,
Publ. Math. IHÉS 69 (1989). Knill, *Some fundamental theorems in mathematics*, §173.
-/
module

public import Mathlib
import MathlibExt.Dynamics.BourgainErgodic.Limits

@[expose] public section

namespace MathlibExt.Dynamics.BourgainErgodicWanted
namespace Dynamics.BourgainErgodic

/-!
# Bourgain's polynomial ergodic theorem

We first prove convergence along `scale m i = ⌊2^(i/(m+1))⌋`. On a block of these indices,
compare the polynomial averages with decreasing weights on progressions. The error is small
in the first moment by cyclic Fourier estimates and transference. The comparison periods are
nested. The successive changes have summable tails, and each fixed period gives almost-everywhere
convergence by Birkhoff. For nonnegative inputs, interpolation between adjacent indices gives
the full sequence because the grids share the powers of two. Subtraction handles signed inputs.
-/

open Filter Finset Function MeasureTheory
open scoped BigOperators ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Integer polynomial sequences.** A sequence $a : \mathbb{N} \to \mathbb{N}$ is an integer
polynomial sequence if there is a polynomial $P$ with integer coefficients such that
$P(n) \ge 0$ and $a(n) = P(n)$ for every $n \in \mathbb{N}$. -/
def IsIntegerPolynomialSequence (a : ℕ → ℕ) : Prop :=
  ∃ P : Polynomial ℤ,
    ∀ n : ℕ, 0 ≤ P.eval (n : ℤ) ∧ a n = Int.toNat (P.eval (n : ℤ))

/-- **Polynomial ergodic averages.** Given a sequence $a : \mathbb{N} \to \mathbb{N}$, a map
$T : X \to X$, a function $f : X \to \mathbb{R}$, $n \in \mathbb{N}$ and $x \in X$, the $n$-th
polynomial ergodic average of $f$ at $x$ is

$$\frac{1}{n} \sum_{k=0}^{n-1} f\bigl(T^{a(k)}(x)\bigr),$$

where $T^{a(k)}$ is the $a(k)$-fold iterate of $T$; for $n = 0$ the average is $0$. -/
noncomputable def polynomialErgodicAverage (a : ℕ → ℕ) (T : X → X) (f : X → ℝ)
    (n : ℕ) (x : X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ range n, f (T^[a k] x)

open PolynomialAverages in
/-- **Bourgain's polynomial ergodic theorem.** Let $(X, \mu)$ be a probability space, let
$T : X \to X$ be a measure-preserving map, let $a : \mathbb{N} \to \mathbb{N}$ be an integer
polynomial sequence, and let $f : X \to \mathbb{R}$ be a function in $L^p(\mu)$ for some
$p$ with $1 < p < \infty$. Then there is a function $F : X \to \mathbb{R}$ such that for
$\mu$-almost every $x \in X$ the polynomial ergodic averages
$\frac{1}{n} \sum_{k=0}^{n-1} f(T^{a(k)}(x))$, $n \ge 1$, where $T^{a(k)}$ is the $a(k)$-fold
iterate of $T$, converge to $F(x)$ as $n \to \infty$.

Source: J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69
(1989). Knill, *Some fundamental theorems in mathematics*, §173. Via leanprover/lean-eval@38361be,
problem `bourgain_polynomial_ergodic`. -/
public theorem bourgain_polynomial_ergodic
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 < p) (hp_ne_top : p ≠ ∞)
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {a : ℕ → ℕ} (ha : IsIntegerPolynomialSequence a)
    {f : X → ℝ} (hf : MemLp f p μ) :
    ∃ F : X → ℝ,
      ∀ᵐ x ∂μ,
        Tendsto (fun n : ℕ => polynomialErgodicAverage a T f (n + 1) x) atTop (𝓝 (F x)) := by
  obtain ⟨P, hP⟩ := ha
  by_cases h : P.natDegree = 0
  · have hc : ∀ i, a i = a 0 := by
      intro i
      rw [(hP i).2, (hP 0).2, Polynomial.eq_C_of_natDegree_eq_zero h]
      simp
    refine ⟨fun x => f (T^[a 0] x), ae_of_all _ fun x => ?_⟩
    have heq (n : ℕ) : polynomialErgodicAverage a T f (n + 1) x = f (T^[a 0] x) := by
      simp only [polynomialErgodicAverage, hc, sum_const, card_range, nsmul_eq_mul]
      field_simp
    simp_rw [heq]
    exact tendsto_const_nhds
  let b : Poly := ⟨P, fun i => (hP i).1, Nat.pos_of_ne_zero h⟩
  have hab : a = b.seq := funext fun i => (hP i).2
  have hpos (g : X → ℝ) (hg : MemLp g p μ) (hg' : ∀ x, 0 ≤ g x) :
      ∀ᵐ x ∂μ, ∃ c : ℝ, Tendsto (fun n : ℕ => polynomialErgodicAverage a T g (n + 1) x)
        atTop (𝓝 c) := by
    filter_upwards [ae_all_iff.mpr (fun m => geometric_limit_ae b m hT hp hp_ne_top hg)] with x hx
    simp only [orbit_avg, ← hab] at hx
    exact squeeze_averages (fun j => g (T^[a j] x)) (fun j => hg' _) hx
  let v (x : X) (n : ℕ) := polynomialErgodicAverage a T f (n + 1) x
  refine ⟨fun x => limUnder atTop (v x), ?_⟩
  filter_upwards [hpos _ (hf.norm.add hf) (fun x => by
    change 0 ≤ ‖f x‖ + f x
    rw [Real.norm_eq_abs]; linarith [neg_le_abs (f x)]), hpos _ hf.norm (fun x => norm_nonneg _)]
    with x hx hy
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  have hv : Tendsto (v x) atTop (𝓝 (c - d)) := by
    convert hc.sub hd using 1
    ext n
    simp [v, polynomialErgodicAverage, sum_add_distrib, mul_add]
  exact hv.limUnder_eq.symm ▸ hv

end Dynamics.BourgainErgodic

end MathlibExt.Dynamics.BourgainErgodicWanted
