/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Numerical.IsotropicDifferences
import MathlibExt.Analysis.Numerical.FivePointLaplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp

open Filter Set IsotropicDifferences
open scoped Topology

private abbrev P := ℝ × ℝ
local notation "e" => ((1, 0) : P)
local notation "u" => ((0, 1) : P)
private noncomputable abbrev D (f : P → ℝ) (p v : P) (t : ℝ) :=
  (f (p + t • v) + f (p - t • v) - 2 * f p) / t ^ 2

-- Along an affine coordinate line its ordinary second derivative is the diagonal Hessian entry.
private theorem along {f : P → ℝ} (hf : ContDiff ℝ 2 f) (p : P) (v : P) :
    deriv (deriv (fun t : ℝ => f (p + t • v))) 0 = fderiv ℝ (fderiv ℝ f) p v v := by
  let γ := fun t : ℝ => p + t • v
  have hg (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using (((hasDerivAt_id t).smul_const v).const_add p)
  have h1 : deriv (fun t => f (γ t)) = fun t => fderiv ℝ f (γ t) v := by
    funext t
    exact ((hf.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t (hg t)).deriv
  change deriv (deriv (fun t => f (γ t))) 0 = _; rw [h1]
  have hF := (hf.fderiv_right (show 1 + 1 ≤ (2 : WithTop ℕ∞) by decide)).differentiable
    (by decide : (1 : WithTop ℕ∞) ≠ 0) (γ 0)
  have H := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
    (hF.hasFDerivAt.comp_hasDerivAt 0 (hg 0))).deriv
  simpa [γ, Function.comp_def] using H

-- Jiří Lebl, Basic Analysis II, v6.3, §8.6, Exercise 8.6.5, p. 62, https://www.jirka.org/ra/.
-- Use the four shifted coordinates and identify the two ordinary pure second partials.
example {f : P → ℝ} (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    Tendsto (fun t => (f (x + t, y) + f (x - t, y) + f (x, y + t) + f (x, y - t) -
      4 * f (x, y)) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (deriv (deriv (fun t : ℝ => f (x + t, y))) 0 +
        deriv (deriv (fun t : ℝ => f (x, y + t))) 0)) := by
  let v : Fin 2 → P := ![e, u]
  have H := weighted_limit (p := (x, y)) hf.contDiffAt v (fun _ => 1)
  simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, ← along hf (x, y)] at H
  convert H using 1
  · funext t; simp [Prod.smul_def, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul]; ring
  · simp [Prod.smul_def, Prod.mk_add_mk, smul_eq_mul]

-- The two diagonal directions with weight one half are isotropic. One diagonal alone with
-- unit weight passes each pure-square test but misses the xy cross term.
private abbrev diag : Fin 2 → P := ![(1, 1), (1, -1)]
example {f : P → ℝ} {p : P} (hf : ContDiffAt ℝ 2 f p) :
    Tendsto (fun t => (∑ i, (1/2 : ℝ) * D f p (diag i) t) - (D f p e t + D f p u t))
      (𝓝[≠] 0) (𝓝 0) := by
  apply (isotropic_iff diag (fun _ => 1 / 2)).mpr _ f p hf
  norm_num [Fin.sum_univ_two, diag]

example : ¬ (∀ (f : P → ℝ) (p : P), ContDiffAt ℝ 2 f p →
    Tendsto (fun t => (∑ _i : Fin 1, (1 : ℝ) * D f p (1, 1) t) - (D f p e t + D f p u t))
      (𝓝[≠] 0) (𝓝 0)) := by
  intro h
  have H := (isotropic_iff (fun _ : Fin 1 => ((1, 1) : P)) (fun _ => 1)).mp h
  simpa using H.2.2

-- On an actual discrete Dirichlet mesh, the same four-neighbor numerator annihilates xy
-- at every interior index, not just at the mesh center.
open MathlibExt.Analysis.Numerical.FivePointLaplacian in
example (N : ℕ) (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun q => (q.val.1 : ℝ) * q.val.2) p = 0 := by
  rw [fivePointLaplacian_apply_restrict N (fun z => (z.1 : ℝ) * z.2)]; push_cast; ring
