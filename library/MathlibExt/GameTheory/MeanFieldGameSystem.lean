/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient

/-!
# The second-order mean field game system

The mean field game system of Lasry and Lions (their finite-horizon system (1)–(2), stated on the
torus for a general Hamiltonian in C. R. Acad. Sci. Paris, Sér. I 343 (2006) 679–684), in the
form of Lions' Collège de France lectures as written up by Cardaliaguet, on `ℝᵈ` (here
`Fin d → ℝ`) and the time interval `[0, T]`:

* (i) `-∂ₜu - Δu + |Du|²/2 = F(x, m(t))` (Hamilton–Jacobi–Bellman, backward);
* (ii) `∂ₜm - Δm - div(m Du) = 0` (Fokker–Planck, forward);
* (iii) `m(0) = m₀`, `u(x, T) = G(x, m(T))`.

`u` is the value function of a typical player, who controls the drift of
`dXₜ = αₜ dt + √2 dWₜ` to minimise `E[∫ (|αₜ|²/2 + F(Xₜ, m(t))) dt + G(X_T, m(T))]`; its optimal
feedback is `α = -Du`, and `m(t)` is the law of the players under that feedback (Cardaliaguet,
Lemma 3.7). The Fokker–Planck equation is written with the repository's `fokkerPlanckOp` with
diffusion `1` and drift `-Du`, and `Δu = div(∇u)` with its `divergence` and `grad`.

Classical solutions are those of Cardaliaguet's definition before his Theorem 3.1, "of class `C²`
in space and `C¹` in time", read jointly in `(x, t)` as in the regularity classes of his §3.2:
the derivatives `∂ₜ`, `D` and `D²` of `u` and `m` are continuous in `(x, t)`. This regularity is
required only for `0 < t < T`, where the equations are imposed, rather than on `[0, T]` as in his
definition, so that the Hölder initial densities and Lipschitz terminal costs of his Theorem 3.1
are admissible data.

## Main definitions

* `IsMFGClassicalSolution F G m₀ T u m μ`: `(u, m)` is a classical solution of the system, `μ t`
  being the probability measure with density `m(·, t)`.

## References

* J.-M. Lasry and P.-L. Lions, *Jeux à champ moyen. II – Horizon fini et contrôle optimal*,
  C. R. Acad. Sci. Paris, Sér. I 343 (2006) 679–684, system (1)–(2) (p. 680).
* P. Cardaliaguet, *Notes on Mean Field Games (from P.-L. Lions' lectures at Collège de France)*,
  version of 27 September 2013, §3 (system (8) and the definition before Theorem 3.1).
* J.-M. Lasry and P.-L. Lions, *Mean field games*, Japan. J. Math. 2 (2007) 229–260.
-/

@[expose] public section

open _root_.MeasureTheory Set
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MeanFieldGameSystem

variable {d : ℕ}

/-- **Classical solution of the mean field game system** (Lasry and Lions, C. R. Acad. Sci.
Paris, Sér. I 343 (2006), system (1)–(2); Cardaliaguet, *Notes on Mean Field Games*, system (8)).
For functions `u(x, t)` and `m(x, t)` of `x ∈ ℝᵈ` and `t ∈ ℝ`,
the pair `(u, m)` is a classical solution on `[0, T]`, with `μ(t)` the probability measure of
density `m(·, t)`, when:
* `u` and `m` are continuous on `ℝᵈ × [0, T]`;
* for `0 < t < T`, `u(·, t)` and `m(·, t)` are `C²` on `ℝᵈ`; for every `x`, `u(x, ·)` and
  `m(x, ·)` are `C¹` on `(0, T)`; and `∂ₜu`, `Du`, `D²u`, `∂ₜm`, `Dm`, `D²m` are continuous in
  `(x, t)` on `ℝᵈ × (0, T)`;
* for `0 ≤ t ≤ T`, `m(·, t) ≥ 0`, `μ(t) = m(·, t) dx` and `∫ ‖x‖ dμ(t)(x) < ∞`;
* `-∂ₜu - Δu + |Du|²/2 = F(x, μ(t))` and `∂ₜm - Δm - div(m Du) = 0` on `ℝᵈ × (0, T)`, with
  `Δ = div ∇` and `|Du|² = ∑ᵢ (∂ᵢu)²`;
* `m(x, 0) = m₀(x)` and `u(x, T) = G(x, μ(T))` for every `x`.

Cardaliaguet's definition (before his Theorem 3.1): `u, m : ℝᵈ × [0, T] → ℝ` are continuous, of
class `C²` in space and `C¹` in time, and solve (8) in the classical sense. Here the `C²`/`C¹`
regularity is required only for `0 < t < T`.

Source: J.-M. Lasry and P.-L. Lions, *Jeux à champ moyen. II – Horizon fini et contrôle
optimal*, C. R. Acad. Sci. Paris, Sér. I 343 (2006) 679–684, system (1)–(2) (p. 680), stated
there on the torus for a general Hamiltonian; P. Cardaliaguet, *Notes on Mean Field Games*,
version of 27 September 2013, system (8) and the definition of classical solution before
Theorem 3.1 (p. 10), with "of class `C²` in space and `C¹` in time" read jointly in `(x, t)`, as
in the classes `C^{s+α}` of his §3.2 (p. 12). -/
def IsMFGClassicalSolution (F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ)
    (m₀ : (Fin d → ℝ) → ℝ) (T : ℝ) (u m : (Fin d → ℝ) → ℝ → ℝ)
    (μ : ℝ → ProbabilityMeasure (Fin d → ℝ)) : Prop :=
  ContinuousOn (fun q : (Fin d → ℝ) × ℝ => u q.1 q.2) (univ ×ˢ Icc 0 T) ∧
  ContinuousOn (fun q : (Fin d → ℝ) × ℝ => m q.1 q.2) (univ ×ˢ Icc 0 T) ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x => u x t) ∧ ContDiff ℝ 2 (fun x => m x t)) ∧
  (∀ x, ContDiffOn ℝ 1 (u x) (Ioo 0 T) ∧ ContDiffOn ℝ 1 (m x) (Ioo 0 T)) ∧
  (ContinuousOn (fun q : (Fin d → ℝ) × ℝ => deriv (u q.1) q.2) (univ ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => fderiv ℝ (fun y => u y q.2) q.1)
      (univ ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => fderiv ℝ (fderiv ℝ fun y => u y q.2) q.1)
      (univ ×ˢ Ioo 0 T)) ∧
  (ContinuousOn (fun q : (Fin d → ℝ) × ℝ => deriv (m q.1) q.2) (univ ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => fderiv ℝ (fun y => m y q.2) q.1)
      (univ ×ˢ Ioo 0 T) ∧
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => fderiv ℝ (fderiv ℝ fun y => m y q.2) q.1)
      (univ ×ˢ Ioo 0 T)) ∧
  (∀ t ∈ Icc 0 T, (∀ x, 0 ≤ m x t) ∧ (μ t : Measure (Fin d → ℝ)) =
      volume.withDensity (fun x => ENNReal.ofReal (m x t)) ∧
    Integrable (fun x => ‖x‖) (μ t : Measure (Fin d → ℝ))) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, -deriv (u x) t - divergence (grad fun y => u y t) x +
      (∑ i, grad (fun y => u y t) x i ^ 2) / 2 = F x (μ t)) ∧
  (∀ t ∈ Ioo 0 T, ∀ x,
      deriv (m x) t = fokkerPlanckOp 1 (fun y => -grad (fun z => u z t) y) (fun y => m y t) x) ∧
  (∀ x, m x 0 = m₀ x) ∧ (∀ x, u x T = G x (μ T))

end MathlibExt.GameTheory.MeanFieldGameSystem
