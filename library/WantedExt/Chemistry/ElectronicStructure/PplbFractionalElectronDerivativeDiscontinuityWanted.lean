/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Domains.Chemistry.ElectronicStructure.DensityFunctional

/-! # Perdew–Parr–Levy–Balduz piecewise linearity and derivative discontinuity -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- The Perdew–Parr–Levy–Balduz theorem, part 1. Let $q \ge 1$ be the number of spin states,
let $K \ge 1$ clamped nuclei have charges $Z_k > 0$ at distinct positions $R_k$, and let
$E_n$ be the clamped-nuclei ground-state energy of $n$ electrons, nuclear repulsion included.
Then for every $M \ge 0$ the ensemble energy $\mathcal E(M)$ equals the lower convex envelope of
$n \mapsto E_n$ at $M$, and $\mathcal E$ is convex and nonincreasing on $[0, \infty)$. Here an
infimum of a set of reals that is empty or not bounded below, an integral of a function that is
not integrable, the sum of a series that does not converge, and a quotient by $0$ are $0$.

Source: J. P. Perdew, R. G. Parr, M. Levy and J. L. Balduz, *Density-Functional Theory for
Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters 49
(1982), 1691–1694, abstract (the lowest average energy is a series of straight line segments with
slope discontinuities at integers); https://doi.org/10.1103/physrevlett.49.1691. The lower convex
envelope: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.3, Eq. (17), second equality
(the grand-canonical energy at mean particle number $\lambda$ is the infimum of $\sum_n\alpha_nE_n$
over $\alpha_n \ge 0$ with $\sum_n\alpha_n = 1$ and $\sum_n n\alpha_n = \lambda$), and the paragraph
on the case where Eq. (18) fails (it is the convex hull of $n \mapsto E_n$); numbers from
arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. -/
public theorem_wanted ensembleEnergy_eq_lowerConvexEnvelope (q : ℕ) (hq : 1 ≤ q) (K : ℕ)
    (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace)
    (hR : Function.Injective R) :
    (∀ M : ℝ, 0 ≤ M →
      ensembleEnergy q Z R M = lowerConvexEnvelope (fun n => clampedNucleiEnergy q n Z R) M) ∧
    ConvexOn ℝ (Set.Ici 0) (ensembleEnergy q Z R) ∧
    AntitoneOn (ensembleEnergy q Z R) (Set.Ici 0)

/-- The Perdew–Parr–Levy–Balduz theorem, part 2. With the hypotheses of part 1, let $N \ge 1$
and suppose $\mathcal E(n) = E_n$ for $n \in \{N - 1, N, N + 1\}$. Then for $0 \le \omega \le 1$,
$\mathcal E(N - 1 + \omega) = (1 - \omega)E_{N-1} + \omega E_N$ and
$\mathcal E(N + \omega) = (1 - \omega)E_N + \omega E_{N+1}$; the derivative of $\mathcal E$ at
$N$ from the left is $E_N - E_{N-1}$ and from the right is $E_{N+1} - E_N$; and
$(E_{N-1} - E_N) - (E_N - E_{N+1}) \ge 0$.

Source: J. P. Perdew, R. G. Parr, M. Levy and J. L. Balduz, *Density-Functional Theory for
Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters
49 (1982), 1691–1694, abstract (straight line segments between integers, with the chemical
potential jumping from $E_M - E_{M-1}$ to $E_{M+1} - E_M$);
https://doi.org/10.1103/physrevlett.49.1691. -/
public theorem_wanted pplb_piecewise_linear (q : ℕ) (hq : 1 ≤ q) (K : ℕ) (hK : 1 ≤ K)
    (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace) (hR : Function.Injective R)
    (N : ℕ) (hN : 1 ≤ N)
    (hm : ensembleEnergy q Z R ((N : ℝ) - 1) = clampedNucleiEnergy q (N - 1) Z R)
    (h0 : ensembleEnergy q Z R N = clampedNucleiEnergy q N Z R)
    (hp : ensembleEnergy q Z R ((N : ℝ) + 1) = clampedNucleiEnergy q (N + 1) Z R) :
    (∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
      ensembleEnergy q Z R ((N : ℝ) - 1 + ω) =
        (1 - ω) * clampedNucleiEnergy q (N - 1) Z R + ω * clampedNucleiEnergy q N Z R ∧
      ensembleEnergy q Z R ((N : ℝ) + ω) =
        (1 - ω) * clampedNucleiEnergy q N Z R + ω * clampedNucleiEnergy q (N + 1) Z R) ∧
    HasDerivWithinAt (ensembleEnergy q Z R)
      (clampedNucleiEnergy q N Z R - clampedNucleiEnergy q (N - 1) Z R) (Set.Iic (N : ℝ)) N ∧
    HasDerivWithinAt (ensembleEnergy q Z R)
      (clampedNucleiEnergy q (N + 1) Z R - clampedNucleiEnergy q N Z R) (Set.Ici (N : ℝ)) N ∧
    0 ≤ (clampedNucleiEnergy q (N - 1) Z R - clampedNucleiEnergy q N Z R) -
      (clampedNucleiEnergy q N Z R - clampedNucleiEnergy q (N + 1) Z R)

/-- The Perdew–Parr–Levy–Balduz theorem, the convex case. With the hypotheses of part 1, if
$E_{n+1} - E_n \le E_{n+2} - E_{n+1}$ for every $n \ge 0$, then $\mathcal E(n) = E_n$ for
every $n \ge 0$.

Source: J. P. Perdew, R. G. Parr, M. Levy and J. L. Balduz, *Density-Functional Theory for
Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters 49
(1982), 1691–1694, abstract (the curve of lowest average energy through the integer energies);
https://doi.org/10.1103/physrevlett.49.1691. The convex case: M. Lewin, E. H. Lieb and R. Seiringer,
*Universal Functionals in Density Functional Theory*, in *Density Functional Theory*, Springer
(2023), 115–182, §2.3, Eq. (18) and the sentence after it (if $E_n - E_{n-1} \le E_{n+1} - E_n$ for
all $n \ge 1$, the grand-canonical energy is $(1 - \theta)E_N + \theta E_{N+1}$ at $N + \theta$, so
it equals $E_N$ at every integer $N$); numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
public theorem_wanted ensembleEnergy_natCast_of_convex (q : ℕ) (hq : 1 ≤ q) (K : ℕ)
    (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace)
    (hR : Function.Injective R)
    (hconv : ∀ n : ℕ, clampedNucleiEnergy q (n + 1) Z R - clampedNucleiEnergy q n Z R ≤
      clampedNucleiEnergy q (n + 2) Z R - clampedNucleiEnergy q (n + 1) Z R) :
    ∀ n : ℕ, ensembleEnergy q Z R n = clampedNucleiEnergy q n Z R

end WantedExt.Chemistry.ElectronicStructure
