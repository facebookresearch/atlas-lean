/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Debye screening in a dilute hard-core Coulomb plasma (Brydges–Federbush) -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology

/-- **The Coulomb kernel of a grounded cube.** For $L > 0$ let
$\Lambda_L = (-L, L)^3 \subseteq \mathbb{R}^3$. A function
$V : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$ is the Coulomb kernel of $\Lambda_L$ with
grounded walls when, for every $y \in \Lambda_L$:

* $V(x, y) = 0$ for every $x$ on the boundary of $\Lambda_L$ (the closed cube minus the open one);
* $x \mapsto V(x, y)$ is continuous on the closed cube minus the point $y$; and
* $h(x) = V(x, y) - |x - y|^{-1}$ is $C^2$ and harmonic on $\Lambda_L$:
  $\sum_{i=1}^3 \partial_i \partial_i h = 0$ there, where $\partial_i$ is the Fréchet derivative
  applied to the $i$-th standard basis vector.

So $V(\cdot, y)$ is the potential of a unit charge at $y$ (normalized as $|x - y|^{-1}$) inside a
conducting cube held at potential $0$; the $x$ with $x = y$ is excluded from the continuity
condition only, and the value of $h$ at $y$ is that of the real functions ($|0|^{-1} = 0$).

Source: D. C. Brydges and P. A. Martin, *Coulomb systems at low density: a review*, Journal of
Statistical Physics 96 (1999), no. 5–6, 1163–1330, https://doi.org/10.1023/a:1004600603161,
arXiv:cond-mat/9904122v1, Sec. II.B, p. II–3, which describes the boundary condition behind
Theorem II.1 as a conducting box held at zero potential: every Coulomb potential is required to be
$0$ on the boundary of the box. The cited source does not state the encoding through a harmonic
correction; it is a choice of this definition. -/
def IsGroundedCubeCoulombKernel (L : ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  let Λ : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, -L < x i ∧ x i < L}
  let Λc : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, -L ≤ x i ∧ x i ≤ L}
  ∀ y ∈ Λ,
    (∀ x ∈ Λc \ Λ, V x y = 0) ∧ ContinuousOn (fun x => V x y) (Λc \ {y}) ∧
    let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => V x y - ‖x - y‖⁻¹
    ContDiffOn ℝ 2 h Λ ∧
    ∀ x ∈ Λ, ∑ i : Fin 3, fderiv ℝ (fun w => fderiv ℝ h w (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = 0

/-- **Debye screening in a dilute two-species hard-core plasma.** Consider classical particles
of two species $\alpha \in \{+, -\}$ with charges $e_\pm = \pm 1$, equal activities
$z_+ = z_- = z > 0$ (so $\sum_\alpha z_\alpha e_\alpha = 0$), inverse temperature $\beta > 0$ (in
these units $\beta$ is a length), and a hard core of length $\lambda > 0$: configurations with
two particles at distance less than $\lambda$ have weight $0$. Let
$\ell_D = (8 \pi \beta z)^{-1/2}$ be the Debye length, so that
$4 \pi \sum_\alpha e_\alpha^2 z_\alpha \ell_D^3 = \ell_D / \beta$. For each $L > 0$ let $V_L$ be
the Coulomb kernel of the cube $\Lambda_L = (-L, L)^3$ with grounded walls, let the energy of
particles at $x_1, \dots, x_n$ with species $\alpha_1, \dots, \alpha_n$ be
$U = \sum_{i<j} e_{\alpha_i} e_{\alpha_j} V_L(x_i, x_j)$, and let

$$\rho_{L,n}(\alpha, x) = \Xi_L^{-1} \sum_{m \ge 0} \frac{z^{n+m}}{m!}
  \sum_{\alpha' \in \{\pm\}^m} \int_{\Lambda_L^m} w\bigl((x, y), (\alpha, \alpha')\bigr)\, dy,
  \qquad \Xi_L = \sum_{m \ge 0} \frac{z^m}{m!} \sum_{\alpha' \in \{\pm\}^m}
  \int_{\Lambda_L^m} w(y, \alpha')\, dy,$$

for $x \in \Lambda_L^n$ and $\rho_{L,n}(\alpha, x) = 0$ otherwise, where the weight $w$ of a
configuration is $0$ if two of its particles are at distance less than $\lambda$ and $e^{-\beta U}$
otherwise. An infinite sum of a series that does not converge (unconditionally) and an integral of
a function that is not integrable are taken to be $0$.

Then there are $\delta > 0$ and $c > 0$ such that whenever $z \lambda^3 < \delta$ and
$z \ell_D^3 e^{-\beta / (2\lambda)} > \delta^{-1}$ (the Debye sphere assumptions), for every family
of grounded Coulomb kernels $V_L$, $L > 0$:

1. every correlation function converges as $L \to \infty$:
   $\rho_{L,n}(\alpha, x) \to \rho_n(\alpha, x)$ for all $n$, $\alpha$ and $x$; and
2. the truncated two-point correlations decay exponentially on the scale of the Debye length:
   there are $m > 0$ with $m \ell_D \ge c$ and $C$ such that for all species $\alpha, \alpha'$
   and all $x, y \in \mathbb{R}^3$

    $$\bigl|\rho_2((\alpha, \alpha'), (x, y)) - \rho_1(\alpha, x)\, \rho_1(\alpha', y)\bigr|
    \le C e^{-m |x - y|} .$$

Source: D. C. Brydges and P. A. Martin, *Coulomb systems at low density: a review*, Journal of
Statistical Physics 96 (1999), no. 5–6, 1163–1330, https://doi.org/10.1023/a:1004600603161,
arXiv:cond-mat/9904122v1, Sec. II.B, Theorem II.1 with (2.10)–(2.13), pp. II–3 and II–4. The survey
refers to D. C. Brydges and P. Federbush, *Debye screening*, Communications in Mathematical Physics
73 (1980), no. 3, 197–246, https://doi.org/10.1007/bf01197700, p. 199, for the boundary conditions
(not read; unverified), and on p. II–4 it attributes Theorem II.1 to a combination of results of
Brydges (1978), Brydges–Federbush (1980), Imbrie (1983) and Brydges–Kennedy (1987) (none read;
unverified). The statement below is the claim of Theorem II.1 as reported there, to be proved here.
The cited sources do not state the Debye sphere assumptions through one constant $\delta$ (they
write $z \lambda^3 \ll 1$ and $z \ell_D^3 e^{-\beta / (2\lambda)} \gg 1$), the lower bound
$m \ell_D \ge c$ on the decay rate (they state decay on a length scale comparable to $\ell_D$), or
the energy without self-energy terms; they are part of the statement to prove. -/
public theorem_wanted brydgesFederbush_debye_screening :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ β lam z : ℝ, 0 < β → 0 < lam → 0 < z →
        let ℓD := (8 * Real.pi * β * z) ^ (-(1 / 2 : ℝ))
        z * lam ^ 3 < δ → δ⁻¹ < z * ℓD ^ 3 * Real.exp (-β / (2 * lam)) →
        ∀ V : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ,
          (∀ L, 0 < L → IsGroundedCubeCoulombKernel L (V L)) →
          let charge : Bool → ℝ := fun α => if α then 1 else -1
          let w : ℝ → (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin 3)) → (Fin n → Bool) → ℝ :=
            fun L _ x α =>
              (∏ i, ∏ j, if i < j ∧ dist (x i) (x j) < lam then (0 : ℝ) else 1) *
                Real.exp (-β * ∑ i, ∑ j,
                  if i < j then charge (α i) * charge (α j) * V L (x i) (x j) else 0)
          let box : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun L => {x | ∀ i, -L < x i ∧ x i < L}
          let Ξ : ℝ → ℝ := fun L => ∑' m : ℕ, z ^ m / m.factorial * ∑ α' : Fin m → Bool,
            ∫ y in Set.pi Set.univ (fun _ : Fin m => box L), w L m y α'
          let corr : ℝ → (n : ℕ) → (Fin n → Bool) → (Fin n → EuclideanSpace ℝ (Fin 3)) → ℝ :=
            fun L n α => (Set.pi Set.univ fun _ : Fin n => box L).indicator fun x =>
              (∑' m : ℕ, z ^ (n + m) / m.factorial * ∑ α' : Fin m → Bool,
                ∫ y in Set.pi Set.univ (fun _ : Fin m => box L),
                  w L (n + m) (Fin.append x y) (Fin.append α α')) / Ξ L
          ∃ ρ : (n : ℕ) → (Fin n → Bool) → (Fin n → EuclideanSpace ℝ (Fin 3)) → ℝ,
            (∀ (n : ℕ) (α : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin 3)),
              Tendsto (fun L : ℝ => corr L n α x) atTop (𝓝 (ρ n α x))) ∧
            ∃ m C : ℝ, 0 < m ∧ c ≤ m * ℓD ∧
              ∀ (α α' : Bool) (x y : EuclideanSpace ℝ (Fin 3)),
                |ρ 2 ![α, α'] ![x, y] - ρ 1 ![α] ![x] * ρ 1 ![α'] ![y]| ≤
                  C * Real.exp (-m * ‖x - y‖)

end WantedExt.Chemistry.ThermodynamicsCoagulation
