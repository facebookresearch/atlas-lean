/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.HarmonicDecay
public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv

public section

namespace WantedExt.Analysis.OptimalHarnackBoundsWanted

open MathlibExt.Analysis.AMR22Problem3027Wanted
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted

/-- **Optimal two-sided Harnack bounds on concentric discs.** Let $u$ be a nonnegative
real harmonic function on the open disc $|z-p|<R$, with $R>0$. If $0<r<R$ and
$|z-p|\le r$, then
$$\frac{R-r}{R+r}u(p)\le u(z)\le\frac{R+r}{R-r}u(p).$$
Harmonicity is expressed in the standard real coordinates $z\mapsto(\operatorname{Re}z,
\operatorname{Im}z)$ of the complex plane.

Both constants are optimal: on the open unit disc, the function
$v(z)=\operatorname{Re}((1+z)/(1-z))$ is positive and harmonic, satisfies $v(0)=1$, and,
for every $0<r<1$, satisfies
$$v(r)=\frac{1+r}{1-r},\qquad v(-r)=\frac{1-r}{1+r}.$$

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*,
version 1.10 (November 5, 2026), §7.2.3, Theorem 7.2.7 and its proof, pp. 179–180,
with the equality examples on p. 180, https://www.jirka.org/ca/ca.pdf. -/
theorem_wanted optimal_two_sided_harnack_bounds :
    let e := Complex.orthonormalBasisOneI.repr
    (∀ (u : ℂ → ℝ) (p : ℂ) (R r : ℝ)
      (hR : 0 < R)
      (hu : IsHarmonicOn (Metric.ball (e p) R) (fun x ↦ u (e.symm x)))
      (hu_nonneg : ∀ w ∈ Metric.ball p R, 0 ≤ u w)
      (hr : 0 < r) (hrR : r < R) (z : ℂ) (hz : ‖z - p‖ ≤ r),
      (R - r) / (R + r) * u p ≤ u z ∧
        u z ≤ (R + r) / (R - r) * u p) ∧
    (let v : ℂ → ℝ := fun z ↦ ((1 + z) / (1 - z)).re;
      IsHarmonicOn (e '' unitDisk) (fun x ↦ v (e.symm x)) ∧
      (∀ z ∈ unitDisk, 0 < v z) ∧
      v 0 = 1 ∧
      ∀ (r : ℝ) (hr : 0 < r) (hr1 : r < 1),
        v (r : ℂ) = (1 + r) / (1 - r) ∧
          v (-(r : ℂ)) = (1 - r) / (1 + r))

end WantedExt.Analysis.OptimalHarnackBoundsWanted
