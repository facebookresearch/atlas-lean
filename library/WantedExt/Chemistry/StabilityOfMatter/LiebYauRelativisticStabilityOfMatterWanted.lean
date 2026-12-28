/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.RelativisticEnergy

/-! # Lieb–Yau relativistic stability of matter and critical nuclear charge -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Lieb–Yau theorem.** Hartree atomic units, with fine-structure constant $\alpha > 0$ and
speed of light $c = 1/\alpha$. The relativistic kinetic energy of one electron is
$T = \sqrt{-c^2\Delta + c^4} - c^2$ and its massless version is $T_0 = c\sqrt{-\Delta}$, both
defined by Fourier multiplication. For $q \ge 1$ spin states, $N$ electrons and $K$ clamped
nuclei with charges $Z_k > 0$ at pairwise distinct positions $R_k$, let $V_c$ be the full
Coulomb energy (electron–electron, electron–nucleus and nucleus–nucleus terms), and let
$\mathcal{E}^{\mathrm{rel}}(\psi)$ and $\mathcal{E}^{0}(\psi)$ be the quadratic forms of
$\sum_i T_i + V_c$ and $\sum_i T_{0,i} + V_c$ at a smooth compactly supported $\psi$.

1. If $q \ge 1$, $\alpha < 1/(47q)$ and $Z_k \alpha \le 2/\pi$ for every $k$, then for all
$N, K \ge 1$, all pairwise distinct positions and every smooth compactly supported $\psi$
antisymmetric under the joint exchange of the positions and spin labels of two electrons,
$\mathcal{E}^{0}(\psi) \ge 0$ and $\mathcal{E}^{\mathrm{rel}}(\psi) \ge -N c^2 \|\psi\|^2$.
2. If $K = 1$ and $Z_1 \alpha > 2/\pi$, then for $N = 1$ and every $q \ge 1$, both forms are
unbounded below on the smooth compactly supported $\psi$ with $\|\psi\| = 1$.

Sources: E. H. Lieb and H.-T. Yau, The stability and instability of relativistic matter, Comm.
Math. Phys. 118 (1988), 177–213, abstract (stability for $z\alpha \le 2/\pi$ and
$\alpha < 1/(47q)$, and instability for one electron and one nucleus when $z\alpha > 2/\pi$),
https://doi.org/10.1007/bf01218577; E. H. Lieb and R. Seiringer, The Stability of Matter in
Quantum Mechanics, Cambridge University Press, 2009, Chapter 8, pp. 139–163
(not read; unverified), https://doi.org/10.1017/cbo9780511819681. The abstract does not say which
forms the stability and instability concern. -/
public theorem_wanted liebYau_relativisticStability :
    (∀ (q : ℕ) (α : ℝ), 1 ≤ q → 0 < α → α < 1 / (47 * (q : ℝ)) →
      ∀ (N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ N → 1 ≤ K →
        (∀ k, 0 < Z k ∧ Z k * α ≤ 2 / Real.pi) → Function.Injective R →
        ∀ φ : SpinWaveFn N q, electronicAdmissible .fermionic φ →
          0 ≤ relativisticForm (masslessSymbol (1 / α)) Z R φ ∧
          -(N : ℝ) * (1 / α) ^ 2 * waveNormSq φ ≤ relativisticForm (massiveSymbol (1 / α)) Z R φ) ∧
    (∀ (q : ℕ) (α : ℝ), 1 ≤ q → 0 < α → ∀ (Z : Fin 1 → ℝ) (R : Fin 1 → Fin 3 → ℝ),
      2 / Real.pi < Z 0 * α → ∀ B : ℝ,
        (∃ φ : SpinWaveFn 1 q, IsSmoothCompactWave φ ∧ waveNormSq φ = 1 ∧
          relativisticForm (masslessSymbol (1 / α)) Z R φ < -B) ∧
        (∃ φ : SpinWaveFn 1 q, IsSmoothCompactWave φ ∧ waveNormSq φ = 1 ∧
          relativisticForm (massiveSymbol (1 / α)) Z R φ < -B))

end WantedExt.Chemistry.StabilityOfMatter
