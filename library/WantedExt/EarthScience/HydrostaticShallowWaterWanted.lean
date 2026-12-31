/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.KelvinCirculation
public import PhyslibExt.EarthScience.HydrostaticColumn
public import PhyslibExt.EarthScience.ShallowWaterCharacteristics
public import PhyslibExt.EarthScience.ShallowWaterNonlinear

@[expose] public section

open Set Matrix
open EarthScience (shallowWaterPrimitiveMatrix)

namespace WantedExt.EarthScience.HydrostaticShallowWaterWanted

/-- **Hydrostatic derivation of the nonlinear shallow-water equations.**
Let $I$ and $J$ be nonempty open intervals of time and horizontal position. In a flat
rectangular channel, let the depth $h>0$ and horizontal speed field $u$ be $C^1$ on
$I\times J$. Let the velocity components $U,w$ and pressure $p$ be $C^1$ up to the bed
$z=0$ and the surface $z=h(t,x)$. Assume constant density $\rho>0$ and constant downward
gravity of magnitude $g>0$. In the liquid interior assume incompressibility $U_x+w_z=0$
and inviscid horizontal momentum balance $\rho(U_t+U U_x+w U_z)=-p_x$.
At the bed assume $w(t,x,0)=0$, and at the surface assume
$w(t,x,h(t,x))=h_t(t,x)+U(t,x,h(t,x))h_x(t,x)$.

If throughout each closed column $U(t,x,z)=u(t,x)$ and
$p(t,x,z)=p_0+\rho g(h(t,x)-z)$ for a constant surface pressure $p_0$, then at every
$(t,x)\in I\times J$ the depth and velocity satisfy the primitive equations
$h_t+u h_x+h u_x=0$ and $u_t+u u_x+g h_x=0$, in the state order $(h,u)$.

Sources: H. Lamb, *Hydrodynamics*, 6th ed. (1932), Dover printing (1945), Art. 169,
pp. 254–255; Art. 172, (21), pp. 258–259; Art. 187, (1)–(3) and (5)–(13), pp. 278–280.
D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes,
§4.3, (4.28), and §4.3.1, (4.30)–(4.33). -/
theorem_wanted shallow_water_primitive_of_hydrostatic_column
    {I J : Set ℝ}
    (_hI : I.Nonempty ∧ IsOpen I ∧ I.OrdConnected)
    (_hJ : J.Nonempty ∧ IsOpen J ∧ J.OrdConnected)
    {ρ g p₀ : ℝ} (_hρ : 0 < ρ) (_hg : 0 < g)
    {h u : ℝ → ℝ → ℝ}
    (_hDepth : ∀ t ∈ I, ∀ x ∈ J, 0 < h t x)
    (_hhC1 : ContDiffOn ℝ 1 (Function.uncurry h) (I ×ˢ J))
    (_huC1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ J))
    {U w p : ℝ × ℝ × ℝ → ℝ}
    (_hFields :
      let Ω : Set (ℝ × ℝ × ℝ) :=
        {q | q.1 ∈ I ∧ q.2.1 ∈ J ∧ q.2.2 ∈ Icc 0 (h q.1 q.2.1)}
      ContDiffOn ℝ 1 U Ω ∧ ContDiffOn ℝ 1 w Ω ∧ ContDiffOn ℝ 1 p Ω)
    (_hIncompressible : ∀ t ∈ I, ∀ x ∈ J, ∀ z ∈ Ioo 0 (h t x),
      deriv (fun y => U (t, y, z)) x + deriv (fun r => w (t, x, r)) z = 0)
    (_hMomentum : ∀ t ∈ I, ∀ x ∈ J, ∀ z ∈ Ioo 0 (h t x),
      ρ * (deriv (fun s => U (s, x, z)) t +
        U (t, x, z) * deriv (fun y => U (t, y, z)) x +
        w (t, x, z) * deriv (fun r => U (t, x, r)) z) =
        -(deriv (fun y => p (t, y, z)) x))
    (_hBed : ∀ t ∈ I, ∀ x ∈ J, w (t, x, 0) = 0)
    (_hSurface : ∀ t ∈ I, ∀ x ∈ J,
      w (t, x, h t x) =
        deriv (fun s => h s x) t + U (t, x, h t x) * deriv (h t) x)
    (_hUniform : ∀ t ∈ I, ∀ x ∈ J, ∀ z ∈ Icc 0 (h t x),
      U (t, x, z) = u t x)
    (_hHydrostatic : ∀ t ∈ I, ∀ x ∈ J, ∀ z ∈ Icc 0 (h t x),
      p (t, x, z) = p₀ + ρ * g * (h t x - z)) :
    ∀ t ∈ I, ∀ x ∈ J,
      ![deriv (fun s => h s x) t, deriv (fun s => u s x) t] +
        shallowWaterPrimitiveMatrix g (h t x) (u t x) *ᵥ
          ![deriv (h t) x, deriv (u t) x] = 0

end WantedExt.EarthScience.HydrostaticShallowWaterWanted
