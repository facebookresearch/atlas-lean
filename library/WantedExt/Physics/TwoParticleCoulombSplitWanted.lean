/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.L2Space
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Center and relative motion of a Coulomb pair

The two triples of spatial coordinates occupy consecutive blocks in `Fin 6`. We describe
operator values by their graphs so that no choice of a weak derivative is needed.
-/

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E IsWeakDeriv MemSobolevWk)

namespace WantedExt.Physics

local notation "L²₆" => Lp ℂ 2 (volume : Measure (E 6))

/-- **Orthogonal separation of a two-particle Coulomb Hamiltonian.** Write a point of
$\mathbb R^6$ as two triples $x_1,x_2$. The orthogonal map
$T x = ((x_1+x_2)/\sqrt2,(x_2-x_1)/\sqrt2)$ has inverse
$T^{-1} y = ((y_1-y_2)/\sqrt2,(y_1+y_2)/\sqrt2)$. Pullback by this inverse gives a unitary
$U$ on complex $L^2(\mathbb R^6)$ taking $H^2$ onto $H^2$. A function belongs to $H^2$ when
its real and imaginary parts belong to $W^{2,2}$.

For every real $\gamma$, let $H=-\Delta_{x_1}-\Delta_{x_2}-\gamma/|x_1-x_2|$.
Every $\psi\in H^2$ has an output $H\psi\in L^2$, so $H$ is defined on all of $H^2$. For any
$\psi\in H^2$ and $f\in L^2$, $H\psi=f$ if and only if
$(-\Delta_{y_1}+(-\Delta_{y_2}-\gamma/(\sqrt2|y_2|)))U\psi=Uf$: the center is free and only
the relative coordinate enters the potential. Each block Laplacian sums three weak second
partials. Function identities hold almost everywhere for Lebesgue measure, with division by
zero assigned zero.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (§11.1, (11.2)–(11.4),
pp. 275–276; §7.3, (7.28)–(7.32), pp. 197–198)][teschl2014mathematical]. The source displays the
coordinate and Hamiltonian formulas but does not prove the pullback's unitarity or its
preservation of the full weak Sobolev domain in these passages. -/
public theorem_wanted two_particle_coulomb_orthogonal_split :
    let first : E 6 → E 3 := fun x => WithLp.toLp 2 fun i : Fin 3 => x (Fin.castAdd 3 i)
    let second : E 6 → E 3 := fun x => WithLp.toLp 2 fun i : Fin 3 => x (Fin.natAdd 3 i)
    let hTwo := fun ψ : L²₆ =>
      MemSobolevWk 2 2 (fun x => (ψ x).re) ∧ MemSobolevWk 2 2 (fun x => (ψ x).im)
    let acts := fun (V : E 6 → ℝ) (ψ f : L²₆) =>
      ∃ d : Fin 6 → L²₆,
        (∀ i, IsWeakDeriv (fun x => (ψ x).re) (fun x => (d i x).re) (Pi.single i 2) ∧
          IsWeakDeriv (fun x => (ψ x).im) (fun x => (d i x).im) (Pi.single i 2)) ∧
        ∀ᵐ x ∂volume, f x = -(∑ i : Fin 3, d (Fin.castAdd 3 i) x) +
          (-(∑ i : Fin 3, d (Fin.natAdd 3 i) x) - (V x : ℂ) * ψ x)
    ∃ T : E 6 ≃ₗᵢ[ℝ] E 6,
      (∀ x, first (T x) = (√2)⁻¹ • (first x + second x) ∧
        second (T x) = (√2)⁻¹ • (second x - first x)) ∧
      (∀ y, first (T.symm y) = (√2)⁻¹ • (first y - second y) ∧
        second (T.symm y) = (√2)⁻¹ • (first y + second y)) ∧
      ∃ U : L²₆ ≃ₗᵢ[ℂ] L²₆,
        (∀ ψ : L²₆, ∀ᵐ y ∂volume, U ψ y = ψ (T.symm y)) ∧
        (∀ ψ : L²₆, hTwo (U ψ) ↔ hTwo ψ) ∧
        ∀ (γ : ℝ) (ψ : L²₆), hTwo ψ →
          let pair := fun x => γ / ‖first x - second x‖
          let relative := fun y => γ / (√2 * ‖second y‖)
          (∃ f, acts pair ψ f) ∧ ∀ f, acts pair ψ f ↔ acts relative (U ψ) (U f)

end WantedExt.Physics
