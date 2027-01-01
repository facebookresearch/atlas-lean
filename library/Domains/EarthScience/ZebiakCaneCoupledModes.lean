/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Unstable coupled modes of a Zebiak–Cane linearization

At a fixed mean state, a Zebiak–Cane model at a resolution with $899$ ocean wave amplitudes and
$540$ sea surface temperature anomalies is linearized to $\dot X = L X$, where the state
$X = (q, T)$ lies in $\mathbb{R}^{899} \times \mathbb{R}^{540}$: $q$ holds the ocean wave
amplitudes and $T$ the sea surface temperature anomalies, and $L$ is the real Jacobian matrix of
the coupled tendencies at the mean state. An unstable coupled mode of the linearization is an
eigenpair $(\lambda, v)$ of $L$, with $\lambda$ complex and $v$ a nonzero complex vector, such
that the real part of $\lambda$ is positive. The state is written as one vector of
$\mathbb{R}^{899 + 540}$, $q$ first.
-/

public section

namespace Domains.EarthScience.ZebiakCane

open MetaMathlibExt

/-- **Unstable coupled modes of a Zebiak–Cane linearization.** The state of the linearized
model is $X = (q, T) \in \mathbb{R}^{899} \times \mathbb{R}^{540}$, written as one vector of
$\mathbb{R}^{899 + 540}$ whose first $899$ coordinates are the ocean wave amplitudes $q$ and whose
last $540$ coordinates are the sea surface temperature anomalies $T$. Let $F$ be the coupled
tendencies, $\bar X$ a mean state, and $L$ the real Jacobian matrix of $F$ at $\bar X$, in which a
partial derivative that does not exist is taken to be $0$, so that the linear system is
$\dot X = L X$. An unstable coupled mode of this linearization is a pair
$(\lambda, v)$ (the arguments `lam` and `v`) with $\lambda \in \mathbb{C}$ and
$v = (v_q, v_T) \in \mathbb{C}^{899} \times \mathbb{C}^{540}$ such that $v \ne 0$, $L v = \lambda v$
for $L$ acting on complex vectors, and $\operatorname{Re} \lambda > 0$.

Source: R. Xie and F.-F. Jin, *Two Leading ENSO Modes and El Niño Types in the Zebiak–Cane Model*,
Journal of Climate 31 (2018), §§2a–2b, pp. 1944–1946, and §3, Eq. (2) and the paragraphs
following it, pp. 1946–1947 (not read; unverified). -/
def IsUnstableCoupledMode (F : (Fin (899 + 540) → ℝ) → Fin (899 + 540) → ℝ)
    (Xbar : Fin (899 + 540) → ℝ) (lam : ℂ) (v : (Fin 899 → ℂ) × (Fin 540 → ℂ)) : Prop :=
  Module.End.HasEigenvector ((jacobianMatrix F Xbar).map Complex.ofReal).mulVecLin lam
      (Fin.append v.1 v.2) ∧ 0 < lam.re

end Domains.EarthScience.ZebiakCane
