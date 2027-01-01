/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MassConservationFreeEnergyDissipation

/-!
# Subcritical signed-entropy bound assuming log-HLS: wishlist

For a subcritical solution of the whole-plane parabolic–elliptic Keller–Segel system with the
integrability and boundedness properties of the source's weak solutions, this module states that a
logarithmic Hardy–Littlewood–Sobolev lower bound, assumed at almost every time, bounds the signed
entropy $\int u \log u$ above by an expression in the initial free energy.

## References

* [A. Blanchet, J. Dolbeault, and B. Perthame, *Two-dimensional Keller–Segel model: Optimal
  critical mass and qualitative properties of the solutions*][blanchet2006kellersegel]
  (Lemma 2.5(i), upper-bound proof applying (2.6), p. 8) (not read; unverified)
-/

@[expose] public section

namespace WantedExt.Biology.SubcriticalSignedEntropyBoundWanted

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
open WantedExt.Biology.MassConservationFreeEnergyDissipationWanted

/-- **Subcritical signed-entropy bound assuming log-HLS.** Let $T>0$ and $\chi>0$. Let
$u\in C([0,T];L^1(\mathbb R^2))$ be a nonnegative solution of the whole-plane
parabolic–elliptic Keller–Segel system with conserved mass $M$, initial density
$u_0=u(0,\cdot)$, and chemoattractant $c$ given by the logarithmic Newton potential of $u$.
Assume $0<M<8\pi/\chi$ and $\int_{\mathbb R^2}(1+|x|^2+|\log u_0|)u_0\,dx<\infty$. Suppose
$u(1+|x|^2)$ and $u\log u$ belong to $L^\infty(0,T;L^1(\mathbb R^2))$,
$\nabla\sqrt u\in L^1(0,T;L^2(\mathbb R^2))$, and both $\nabla c$ and
$(t,x)\mapsto\int_{\mathbb R^2}\frac{1+|x|}{|x-y|}u(t,y)\,dy$ are essentially bounded on
$(0,T)\times\mathbb R^2$. Use natural logarithms and set $0\log 0=0$ and $0|\log 0|=0$. Write
$\theta=\chi M/(8\pi)$ and $C(M)=M(1+\log\pi-\log M)$. Assume explicitly that for almost every
$t\in(0,T)$ the logarithmic interaction integral is finite and the density satisfies

$$
\int_{\mathbb R^2}u(t,x)\log u(t,x)\,dx+
\frac{2}{M}\iint_{\mathbb R^2\times\mathbb R^2}u(t,x)u(t,y)\log|x-y|\,dx\,dy\ge -C(M).
$$

The repository page states that, with $\mathcal F$ denoting the Keller–Segel free energy, for
almost every $t\in(0,T)$,

$$
\int_{\mathbb R^2}u(t,x)\log u(t,x)\,dx\le\frac{\mathcal F[u_0]+\theta C(M)}{1-\theta}.
$$

Here a solution is a classical solution in the sense of `IsPKSSolution`, with $c$ its second
component; $u(x, t)$ is written with the space variable first; membership in
$C([0,T];L^1(\mathbb R^2))$ means integrable slices that vary continuously in $L^1$ on $[0, T]$;
membership in $L^\infty(0,T;L^1(\mathbb R^2))$ means integrable slices with essentially bounded
$L^1$ norms; $\nabla\sqrt u\in L^1(0,T;L^2(\mathbb R^2))$ means a finite time integral of the
$L^2$ norms; double integrals are iterated integrals, as in `freeEnergy`, and the finiteness of the
interaction integral is integrability on $\mathbb R^2\times\mathbb R^2$; the convention
$0\log 0=0$ is Lean's $\log 0 = 0$.

Source: as stated on the repository page `subcritical-signed-entropy-upper-bound.md` in the
folder `keller-segel-critical-mass-and-blow-up/` of
`graph/roadmap/Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/`, which credits
[A. Blanchet, J. Dolbeault, and B. Perthame, *Two-dimensional Keller–Segel model: Optimal critical
mass and qualitative properties of the solutions*][blanchet2006kellersegel] (Lemma 2.5(i),
upper-bound proof applying (2.6), p. 8) (not read; unverified). -/
theorem_wanted subcritical_signed_entropy_upper_bound
    (T : ℝ) (_hT : 0 < T) (χ : ℝ) (_hχ : 0 < χ)
    (u₀ : Plane → ℝ) (u v : Plane → ℝ → ℝ) (M : ℝ)
    (_hsol : IsPKSSolution χ u₀ T u v)
    (_hnonneg : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u x t)
    (_hC : ∀ t ∈ Set.Icc 0 T, Integrable (fun x => u x t) volume)
    (_hcont : ∀ t₀ ∈ Set.Icc 0 T, Filter.Tendsto
      (fun t => eLpNorm (fun x => u x t - u x t₀) 1 volume)
      (nhdsWithin t₀ (Set.Icc 0 T)) (nhds 0))
    (_hmass : ∀ t ∈ Set.Icc 0 T, mass (fun x => u x t) = M)
    (_hM : 0 < M) (_hMc : M < 8 * Real.pi / χ)
    (_hu₀ : Integrable (fun x => (1 + ‖x‖ ^ 2 + |Real.log (u₀ x)|) * u₀ x) volume)
    (_hmoment : ∃ K : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x => u x t * (1 + ‖x‖ ^ 2)) volume ∧
        ∫ x, |u x t * (1 + ‖x‖ ^ 2)| ∂volume ≤ K)
    (_hentropy : ∃ K : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x => u x t * Real.log (u x t)) volume ∧
        ∫ x, |u x t * Real.log (u x t)| ∂volume ≤ K)
    (_hsqrt : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (grad (fun y => Real.sqrt (u y t))) 2 volume < ⊤)
    (_hgradc : ∃ K : ℝ, ∀ᵐ p ∂((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure Plane)),
      ‖grad (fun y => v y p.1) p.2‖ ≤ K)
    (_hkernel : ∃ K : ℝ, ∀ᵐ p ∂((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure Plane)),
      |∫ y, (1 + ‖p.2‖) / ‖p.2 - y‖ * u y p.1 ∂volume| ≤ K)
    (_hlogHLS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun z : Plane × Plane => u z.1 t * u z.2 t * Real.log ‖z.1 - z.2‖)
          (volume.prod volume) ∧
        (∫ x, u x t * Real.log (u x t) ∂volume) +
            2 / M * ∫ x, ∫ y, u x t * u y t * Real.log ‖x - y‖ ∂volume ∂volume ≥
          -(M * (1 + Real.log Real.pi - Real.log M))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∫ x, u x t * Real.log (u x t) ∂volume ≤
        (freeEnergy χ u₀ + χ * M / (8 * Real.pi) * (M * (1 + Real.log Real.pi - Real.log M))) /
          (1 - χ * M / (8 * Real.pi))

end WantedExt.Biology.SubcriticalSignedEntropyBoundWanted
