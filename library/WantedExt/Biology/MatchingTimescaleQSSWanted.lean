/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-!
# Matching timescale for the onset of quasi-steady state

For the Michaelis–Menten mechanism `E + S ⇌ C → E + P` with initial substrate `s₀` and enzyme
`e₀`, Michaelis constant `K_M = (k₋₁ + k₂)/k₁` and limiting rate `V = k₂ e₀`, the *fast
(characteristic) timescale* of complex build-up and the *slow timescale* of substrate depletion
are

  `t_c = 1 / (k₁ (K_M + s₀))`,   `t_s = s₀ / max |s'| = (K_M + s₀) / V`,

with small parameter `ε = t_c / t_s`. The *matching timescale* `t_c* = -t_c log ε` is the time
after which the complex has settled onto its quasi-steady-state value to within a relative `ε`;
the characteristic timescale `t_c` itself leaves an `O(1)` relative error.

This module states three things, as the page does.

* **Theorem 1 of the source, convergence towards the slow manifold.** For a fast–slow system
  `x' = f x y`, `ε y' = g x y` whose critical manifold `y = h x`, `x ∈ D`, is uniformly
  asymptotically stable, with `f`, `g` and their first two derivatives uniformly bounded on a
  neighbourhood of the manifold, the deviation `y - h x` obeys
  `‖y t - h (x t)‖ ≤ M ‖y 0 - h (x 0)‖ exp (-Λ t / ε) + b₁ ε` while `x t` stays in `D`, so it is
  `O(ε)` once `t ≥ Λ⁻¹ ε |log ε|`.
* **The timescale identities** of the Michaelis–Menten mechanism, including
  `ε = V / (k₁ (K_M + s₀)²)` and `t_c* = t_c log (t_s / t_c)`.
* **The matching timescale is exact for the inner solution.** With the substrate frozen at `s₀`
  and no complex initially, the boundary-layer solution `c = c_max (1 - exp (-t / t_c))` of
  `Domains.Biology.Dynamics.MichaelisMenten` is below its quasi-steady-state value `c_max` by
  exactly the relative amount `ε` at `t = t_c*`, and by the relative amount `exp (-1)`, which does
  not depend on the rate constants, at `t = t_c`.

The hypotheses of Theorem 1 are spelled out here, since the source states them in words.
`UniformlyAsymptoticallyStable` is uniform *exponential* stability of the layer equation
`y' = g x y` with the slow variable frozen, with one rate, constant and basin radius for every
`x ∈ D`, together with continuity of `h` on `D`. Plain Lyapunov uniform asymptotic stability is
too weak: for `g x y = -y ^ 3` the layer solutions decay like `t ^ (-1 / 2)` and no exponential
bound of the theorem's shape holds. Continuity of `h` is the source's own restriction, `D` being
"the domain over which `h` is continuous"; without it two exponentially stable branches with a
jump between them refute the conclusion. `BoundedToSecondOrder` asks the joint fields to be twice
continuously differentiable on the neighbourhood with one constant bounding them and their first
two derivatives there. The spaces are finite-dimensional, as the source's `ℝⁿ` are. The
conclusion holds while the slow variable stays in `D`, as the source's "provided `x(t) ∈ D`",
and the constants are the source's `ε₀, b₀, b₁, Λ, M`. Nothing is asserted about existence of
solutions, about an invariant (Fenichel) slow manifold, or at `ε = 0`.

Source: Justin Eilertsen, Wylie Stroberg and Santiago Schnell, "Characteristic, completion or
matching timescales? An analysis of temporary boundaries in enzyme kinetics", *Journal of
Theoretical Biology* 481 (2019), 28–43, https://doi.org/10.1016/j.jtbi.2019.01.005; read in the
preprint arXiv:1809.03961v2, https://arxiv.org/abs/1809.03961v2, whose numbering is used
throughout (v1 numbers its equations differently): Section 3.1 (the inner
solution (16) and the characteristic timescale (17)), Section 3.2 (the slow timescale (21) and
`ε₂ = t_c/t_s`), Section 3.5 (that `t_c` is not a matching timescale, and the matching timescale
(39)), and Theorem 1, which the source takes from Berglund and Gentz (2006), after Gradšteĭn
(1953) and Tikhonov (1952).
-/

namespace WantedExt.Biology.MatchingTimescaleQSSWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

section FastSlow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A solution on `[0, ∞)` of the **layer equation** `y' = g x y`: the fast subsystem of
`x' = f x y`, `ε y' = g x y` with the slow variable frozen at `x`.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, equations (40a)-(40b). -/
def IsLayerSolution (g : E → F → F) (x : E) (y : ℝ → F) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt y (g x (y t)) t

/-- A solution on `[0, ∞)` of the **fast–slow system** `x' = f x y`, `ε y' = g x y`.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, equations (40a)-(40b). -/
structure IsFastSlowSolution (f : E → F → E) (g : E → F → F) (ε : ℝ) (x : ℝ → E) (y : ℝ → F) :
    Prop where
  /-- The slow equation `x' = f x y`. -/
  slow : ∀ t, 0 ≤ t → HasDerivAt x (f (x t) (y t)) t
  /-- The fast equation `ε y' = g x y`. -/
  fast : ∀ t, 0 ≤ t → HasDerivAt y (ε⁻¹ • g (x t) (y t)) t

/-- **Uniform asymptotic stability of the critical manifold** `y = h x`, `x ∈ D`, in the sense
Berglund and Gentz use: each `h x` is an equilibrium of the layer equation, `h` is continuous on
`D`, and the equilibria are *uniformly exponentially stable*, with one rate `λ`, one constant `K`
and one basin radius `δ₀` serving every `x ∈ D`.

Plain Lyapunov uniform asymptotic stability is weaker and does not support the theorem: for
`g x y = -y ^ 3` the layer solutions decay like `t ^ (-1 / 2)`, beating no exponential. Continuity
of `h` is needed too: with two exponentially stable branches and a jump between them the
conclusion fails, which is why the source takes `D` to be "the domain over which `h` is
continuous".

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, Theorem 1, whose "uniformly asymptotically stable" is read
here as uniform exponential stability, the hypothesis of Berglund and Gentz that the source
takes the theorem from. -/
structure UniformlyAsymptoticallyStable (g : E → F → F) (h : E → F) (D : Set E) : Prop where
  /-- `h x` is an equilibrium of the layer equation at `x`. -/
  equilibrium : ∀ x ∈ D, g x (h x) = 0
  /-- The critical manifold is continuous over `D`. -/
  continuousOn : ContinuousOn h D
  /-- Uniform exponential stability of the layer equation, with constants independent of
  `x ∈ D`. -/
  uniformly_exponentially_stable : ∃ δ₀ K lam : ℝ, 0 < δ₀ ∧ 0 < K ∧ 0 < lam ∧
    ∀ x ∈ D, ∀ y : ℝ → F, IsLayerSolution g x y → ‖y 0 - h x‖ < δ₀ →
      ∀ t, 0 ≤ t → ‖y t - h x‖ ≤ K * ‖y 0 - h x‖ * Real.exp (-lam * t)

/-- **`f`, `g` and their first two derivatives are uniformly bounded on `N`**: both joint fields
are twice continuously differentiable on `N`, and one constant bounds them and their first two
derivatives there.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, Theorem 1. -/
structure BoundedToSecondOrder (f : E → F → E) (g : E → F → F) (N : Set (E × F)) : Prop where
  /-- The slow field is twice continuously differentiable on `N`. -/
  contDiffOn_slow : ContDiffOn ℝ 2 (fun z : E × F => f z.1 z.2) N
  /-- The fast field is twice continuously differentiable on `N`. -/
  contDiffOn_fast : ContDiffOn ℝ 2 (fun z : E × F => g z.1 z.2) N
  /-- One constant bounds both fields and their derivatives of order at most two on `N`. -/
  bounded : ∃ K : ℝ, ∀ i ≤ 2, ∀ z ∈ N,
    ‖iteratedFDerivWithin ℝ i (fun z : E × F => f z.1 z.2) N z‖ ≤ K ∧
    ‖iteratedFDerivWithin ℝ i (fun z : E × F => g z.1 z.2) N z‖ ≤ K

/-- **`N` contains a uniform tube around the critical manifold**: one radius `r` serves every
`x ∈ D`.

An arbitrary open `N ⊇ M₀` is not enough. It may narrow along the manifold, leaving the fields
unconstrained just outside it, and then the slow variable can drive the solution out of `N` and
away from the manifold whatever `ε` is. Berglund and Gentz's neighbourhood is a tube of this
kind.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, Theorem 1. -/
def IsUniformTube (h : E → F) (D : Set E) (N : Set (E × F)) : Prop :=
  ∃ r > 0, {z : E × F | z.1 ∈ D ∧ ‖z.2 - h z.1‖ < r} ⊆ N

/-- The critical manifold `M₀ = {(x, h x) : x ∈ D}`, the nullcline of the fast variable.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, Theorem 1. -/
def criticalManifold (h : E → F) (D : Set E) : Set (E × F) :=
  {z : E × F | z.1 ∈ D ∧ z.2 = h z.1}

end FastSlow

section Timescales

/-- The **fast (characteristic) timescale** `t_c = 1 / (k₁ (K_M + s₀))` of complex build-up.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, equation (17). -/
noncomputable def fastTimescale (k₁ kb k₂ s₀ : ℝ) : ℝ :=
  1 / (k₁ * (michaelisConstant k₁ kb k₂ + s₀))

/-- The **slow timescale** `t_s = (K_M + s₀) / V` of substrate depletion, `V = k₂ e₀`.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, equation (21). -/
noncomputable def slowTimescale (k₁ kb k₂ e₀ s₀ : ℝ) : ℝ :=
  (michaelisConstant k₁ kb k₂ + s₀) / (k₂ * e₀)

/-- The small parameter `ε = t_c / t_s`.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, the paragraph after equation (22). -/
noncomputable def timescaleRatio (k₁ kb k₂ e₀ s₀ : ℝ) : ℝ :=
  fastTimescale k₁ kb k₂ s₀ / slowTimescale k₁ kb k₂ e₀ s₀

/-- The **matching timescale** `t_c* = t_c log (t_s / t_c) = -t_c log ε`.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019),
28-43, read in arXiv:1809.03961v2, equation (39). -/
noncomputable def matchingTimescale (k₁ kb k₂ e₀ s₀ : ℝ) : ℝ :=
  fastTimescale k₁ kb k₂ s₀ *
    Real.log (slowTimescale k₁ kb k₂ e₀ s₀ / fastTimescale k₁ kb k₂ s₀)

end Timescales

/-- **Matching timescale for the onset of quasi-steady state.**

The first clause is Theorem 1 of the source, the convergence of a fast–slow system towards its
critical manifold, with the `O(ε)` bound that holds from the time `Λ⁻¹ ε |log ε|` onwards. The
remaining clauses are the Michaelis–Menten timescales: the ratio `ε` in closed form, the two
forms `t_c log (t_s / t_c)` and `-t_c log ε` of the matching timescale, and the exact statement
that the inner solution, the boundary-layer solution with the substrate frozen at `s₀` and no
complex initially, is short of its quasi-steady-state value by the relative amount `ε` at the
matching timescale, and by the relative amount `exp (-1)`, whatever the rate constants, at the
characteristic timescale.

Source: Eilertsen, Stroberg and Schnell, *Journal of Theoretical Biology* 481 (2019), 28–43,
read in arXiv:1809.03961v2: equations (16), (17), (21), (39) and Theorem 1. -/
theorem_wanted matchingTimescale_onset_of_quasiSteadyState
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    (∀ (f : E → F → E) (g : E → F → F) (h : E → F) (D : Set E) (N : Set (E × F)),
      IsOpen N → criticalManifold h D ⊆ N → IsUniformTube h D N →
      UniformlyAsymptoticallyStable g h D → BoundedToSecondOrder f g N →
      ∃ ε₀ b₀ b₁ Λ M : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < b₀ ∧ 0 < b₁ ∧ 0 < Λ ∧ 0 < M ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (x : ℝ → E) (y : ℝ → F),
          IsFastSlowSolution f g ε x y → (x 0, y 0) ∈ N → ‖y 0 - h (x 0)‖ ≤ b₀ →
          ∀ t, 0 ≤ t → (∀ u ∈ Set.Icc 0 t, x u ∈ D) →
            ‖y t - h (x t)‖ ≤ M * ‖y 0 - h (x 0)‖ * Real.exp (-Λ * t / ε) + b₁ * ε ∧
            (Λ⁻¹ * ε * |Real.log ε| ≤ t → ‖y t - h (x t)‖ ≤ (M * b₀ + b₁) * ε)) ∧
    (∀ k₁ kb k₂ e₀ s₀ : ℝ, 0 < k₁ → 0 < kb → 0 < k₂ → 0 < e₀ → 0 < s₀ →
      slowTimescale k₁ kb k₂ e₀ s₀ =
        s₀ / mmRate (k₂ * e₀) (michaelisConstant k₁ kb k₂) s₀ ∧
      timescaleRatio k₁ kb k₂ e₀ s₀ =
        k₂ * e₀ / (k₁ * (michaelisConstant k₁ kb k₂ + s₀) ^ 2) ∧
      0 < timescaleRatio k₁ kb k₂ e₀ s₀ ∧
      matchingTimescale k₁ kb k₂ e₀ s₀ =
        -(fastTimescale k₁ kb k₂ s₀ * Real.log (timescaleRatio k₁ kb k₂ e₀ s₀))) ∧
    (∀ k₁ kb k₂ e₀ s₀ : ℝ, 0 < k₁ → 0 < kb → 0 < k₂ → 0 < e₀ → 0 < s₀ →
      (∀ t : ℝ, fastTransient k₁ kb k₂ e₀ s₀ 0 t =
          qssComplex k₁ kb k₂ e₀ s₀ *
            (1 - Real.exp (-(t / fastTimescale k₁ kb k₂ s₀)))) ∧
        qssComplex k₁ kb k₂ e₀ s₀ -
            fastTransient k₁ kb k₂ e₀ s₀ 0 (matchingTimescale k₁ kb k₂ e₀ s₀) =
          timescaleRatio k₁ kb k₂ e₀ s₀ * qssComplex k₁ kb k₂ e₀ s₀ ∧
        qssComplex k₁ kb k₂ e₀ s₀ -
            fastTransient k₁ kb k₂ e₀ s₀ 0 (fastTimescale k₁ kb k₂ s₀) =
          Real.exp (-1) * qssComplex k₁ kb k₂ e₀ s₀)

end WantedExt.Biology.MatchingTimescaleQSSWanted
