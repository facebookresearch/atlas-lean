/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec

/-!
# SIS with vaccination among random walkers with heterogeneous interaction radii

Individuals of finitely many classes $j$, with interaction radii $r_j$ and class probabilities
$P(r_j)$, are susceptible, infected or vaccinated. In the mean-field model an individual of radius
$r$ is infected at rate $\beta \rho \pi r^2$ times the mean infected fraction
$\sum_k P(r_k) i(r_k)$, infecteds recover at rate $\lambda$, susceptibles of radius $r$ are
vaccinated at rate $\theta(r)$ and vaccinated individuals lose protection at rate $\varphi$. This
file defines the parameters of the model, its vector field on the infected and susceptible
fractions, the region $\Omega$, the disease-free equilibrium and the basic reproduction number
$\mathcal R_0$. It shows that forward solutions starting in $\Omega$ stay in $\Omega$,
identifies $\mathcal R_0$ with the spectral radius of the next-generation matrix, shows that an
endemic equilibrium exists, and is then unique, exactly when $\mathcal R_0 > 1$, and writes
$\mathcal R_0$ for a constant vaccination rate through the mean and the variance of the radius.
-/

public section

namespace Domains.Biology.Epidemiology.SISVaccinationRadii

open MathlibExt.Analysis.ODE MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open Matrix Real Set

/-- **Parameters of the SIS model with vaccination and heterogeneous interaction radii.** For $m$
classes of individuals: the interaction radius $r_j > 0$, the probability $P(r_j) \ge 0$ of class
$j$ (the probabilities sum to $1$) and the vaccination rate $\theta(r_j) \ge 0$ of its
susceptibles, together with the infection rate $\beta > 0$ per contact, the recovery rate
$\lambda > 0$, the rate $\varphi > 0$ at which vaccinated individuals lose protection and the
density $\rho > 0$ of individuals. The strict positivity of $\beta$, $\lambda$, $\varphi$,
$\rho$ and of the radii is the reading introduced here.

Source: as defined on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
structure Params (m : ℕ) where
  /-- The interaction radius $r_j$ of class $j$. -/
  r : Fin m → ℝ
  /-- The probability $P(r_j)$ of class $j$. -/
  P : Fin m → ℝ
  /-- The vaccination rate $\theta(r_j)$ of the susceptibles of class $j$. -/
  θ : Fin m → ℝ
  /-- The infection rate $\beta$ per contact. -/
  β : ℝ
  /-- The recovery rate $\lambda$. -/
  lam : ℝ
  /-- The rate $\varphi$ at which vaccinated individuals lose protection. -/
  φ : ℝ
  /-- The density $\rho$ of individuals. -/
  ρ : ℝ
  r_pos : ∀ j, 0 < r j
  P_nonneg : ∀ j, 0 ≤ P j
  P_sum : ∑ j, P j = 1
  θ_nonneg : ∀ j, 0 ≤ θ j
  β_pos : 0 < β
  lam_pos : 0 < lam
  φ_pos : 0 < φ
  ρ_pos : 0 < ρ

variable {m : ℕ}

/-- **Vector field of the SIS model with vaccination and heterogeneous interaction radii.** A state
$x$ gives for each class $j$ the infected fraction $i_j = x(\mathrm{inl}\,j)$ and the susceptible
fraction $s_j = x(\mathrm{inr}\,j)$; the vaccinated fraction is $1 - s_j - i_j$. With
$I = \sum_k P(r_k)\, i_k$, the model has the vector field

$$
\dot i_j = -\lambda i_j + s_j \beta \rho \pi r_j^2 I, \qquad
\dot s_j = \lambda i_j - s_j \beta \rho \pi r_j^2 I - \theta(r_j) s_j +
  \varphi (1 - s_j - i_j).
$$

Source: as defined on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
noncomputable def field (p : Params m) (x : Fin m ⊕ Fin m → ℝ) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim
    (fun j => -p.lam * x (.inl j) +
      x (.inr j) * (p.β * p.ρ * π * p.r j ^ 2) * ∑ k, p.P k * x (.inl k))
    (fun j => p.lam * x (.inl j) - x (.inr j) * (p.β * p.ρ * π * p.r j ^ 2) *
      ∑ k, p.P k * x (.inl k) - p.θ j * x (.inr j) + p.φ * (1 - x (.inr j) - x (.inl j)))

/-- **The region of the SIS model with vaccination.** The states with $s_j, i_j \ge 0$ and
$s_j + i_j \le 1$ for every class $j$.

Source: as defined on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
def region (m : ℕ) : Set (Fin m ⊕ Fin m → ℝ) :=
  {x | ∀ j, 0 ≤ x (.inr j) ∧ 0 ≤ x (.inl j) ∧ x (.inr j) + x (.inl j) ≤ 1}

/-- **Disease-free equilibrium of the SIS model with vaccination.** The state with $i_j = 0$ and
$s_j = \varphi / (\varphi + \theta(r_j))$ for every class $j$.

Source: as defined on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
noncomputable def diseaseFree (p : Params m) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim 0 fun j => p.φ / (p.φ + p.θ j)

/-- **Basic reproduction number of the SIS model with vaccination.** For the parameters of the
model,

$$
\mathcal R_0 = \frac{\beta \varphi \rho \pi}{\lambda} \sum_{j=1}^m P(r_j)
  \frac{r_j^2}{\varphi + \theta(r_j)}.
$$

Source: as defined on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
noncomputable def reproductionNumber (p : Params m) : ℝ :=
  p.β * p.φ * p.ρ * π / p.lam * ∑ j, p.P j * (p.r j ^ 2 / (p.φ + p.θ j))

/-- **Endemic infected fractions of the SIS model with vaccination.** For a mean infected fraction
$I$, the infected fraction of class $j$ at an endemic equilibrium,

$$
i_j(I) = \frac{\beta \varphi \rho \pi r_j^2 I}{\lambda (\varphi + \theta(r_j)) +
  \beta \varphi \rho \pi r_j^2 I}.
$$

Taking $I$ as a variable, rather than the equilibrium value $I^\ast$, is introduced here.

Source: as defined on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
noncomputable def endemicInfected (p : Params m) (I : ℝ) (j : Fin m) : ℝ :=
  p.β * p.φ * p.ρ * π * p.r j ^ 2 * I /
    (p.lam * (p.φ + p.θ j) + p.β * p.φ * p.ρ * π * p.r j ^ 2 * I)

-- The components of the field, for use outside this module.
theorem field_inl (p : Params m) (x : Fin m ⊕ Fin m → ℝ) (j : Fin m) :
    field p x (.inl j) = -p.lam * x (.inl j) +
      x (.inr j) * (p.β * p.ρ * π * p.r j ^ 2) * ∑ k, p.P k * x (.inl k) := by
  simp [field]

theorem field_inr (p : Params m) (x : Fin m ⊕ Fin m → ℝ) (j : Fin m) :
    field p x (.inr j) = p.lam * x (.inl j) - x (.inr j) * (p.β * p.ρ * π * p.r j ^ 2) *
      ∑ k, p.P k * x (.inl k) - p.θ j * x (.inr j) + p.φ * (1 - x (.inr j) - x (.inl j)) := by
  simp [field]

-- Membership in the region and the disease-free equilibrium, for use outside this module.
theorem mem_region {x : Fin m ⊕ Fin m → ℝ} :
    x ∈ region m ↔ ∀ j, 0 ≤ x (.inr j) ∧ 0 ≤ x (.inl j) ∧ x (.inr j) + x (.inl j) ≤ 1 :=
  Iff.rfl

theorem diseaseFree_inl (p : Params m) (j : Fin m) : diseaseFree p (.inl j) = 0 := by
  simp [diseaseFree]

theorem diseaseFree_inr (p : Params m) (j : Fin m) :
    diseaseFree p (.inr j) = p.φ / (p.φ + p.θ j) := by
  simp [diseaseFree]

-- The basic reproduction number and the endemic fractions, for use outside this module.
theorem reproductionNumber_eq (p : Params m) :
    reproductionNumber p =
      p.β * p.φ * p.ρ * π / p.lam * ∑ j, p.P j * (p.r j ^ 2 / (p.φ + p.θ j)) := by
  rw [reproductionNumber]

theorem endemicInfected_eq (p : Params m) (I : ℝ) (j : Fin m) :
    endemicInfected p I j = p.β * p.φ * p.ρ * π * p.r j ^ 2 * I /
      (p.lam * (p.φ + p.θ j) + p.β * p.φ * p.ρ * π * p.r j ^ 2 * I) := by
  rw [endemicInfected]

/-- **The disease-free equilibrium.** For the parameters of the model, the disease-free state
$s_j^0 = \varphi / (\varphi + \theta(r_j))$, $i_j^0 = 0$ lies in $\Omega$ and is an
equilibrium, and it is the only equilibrium with $i_j = 0$ for every class $j$.

Source: as stated on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem diseaseFree_spec (p : Params m) :
    diseaseFree p ∈ region m ∧ field p (diseaseFree p) = 0 ∧
      ∀ x, field p x = 0 → (∀ j, x (.inl j) = 0) → x = diseaseFree p := by
  have hφ := p.φ_pos
  refine ⟨fun j => ?_, ?_, fun x hx h0 => ?_⟩
  · have hθ := p.θ_nonneg j
    simp only [diseaseFree_inl, diseaseFree_inr, add_zero, le_refl]
    exact ⟨by positivity, trivial,
      (div_le_one (by positivity : (0 : ℝ) < p.φ + p.θ j)).2 (by linarith)⟩
  · funext k
    cases k with
    | inl j => simp [field_inl, diseaseFree_inl]
    | inr j =>
      have hθ := p.θ_nonneg j
      have : p.φ + p.θ j ≠ 0 := by positivity
      simp only [field_inr, diseaseFree_inl, diseaseFree_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, sub_zero]
      field_simp
      ring
  · have hs : ∑ k, p.P k * x (.inl k) = 0 := by simp [h0]
    funext k
    cases k with
    | inl j => rw [h0 j, diseaseFree_inl]
    | inr j =>
      have hθ := p.θ_nonneg j
      have h := congrFun hx (.inr j)
      rw [field_inr, Pi.zero_apply, h0 j, hs] at h
      rw [diseaseFree_inr, eq_div_iff (by positivity)]
      linarith

-- `MathlibExt.Analysis.ODE.IsForwardInvariant` is not used: it also asks for a forward solution
-- through every point of the region, which is not proved here.

/-- **Positive invariance of the region.** For the parameters of the model, every forward solution
of the model that starts in $\Omega = \{0 \le s_j, i_j,\ s_j + i_j \le 1\}$ stays in $\Omega$.

Source: as stated on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem region_invariant (p : Params m) {x : ℝ → Fin m ⊕ Fin m → ℝ}
    (hx : IsForwardSolution (field p) x) (h0 : x 0 ∈ region m) (t : ℝ) (ht : 0 ≤ t) :
    x t ∈ region m := by
  have hκ : ∀ j, 0 ≤ p.β * p.ρ * π * p.r j ^ 2 := fun j => by
    have := p.β_pos; have := p.ρ_pos; positivity
  -- the field on the infected, susceptible and vaccinated fractions
  obtain ⟨g, hg⟩ : ∃ g : ((Fin m ⊕ Fin m) ⊕ Fin m → ℝ) → (Fin m ⊕ Fin m) ⊕ Fin m → ℝ,
      g = fun y => Sum.elim
        (Sum.elim
          (fun j => -p.lam * y (.inl (.inl j)) +
            y (.inl (.inr j)) * (p.β * p.ρ * π * p.r j ^ 2) * ∑ k, p.P k * y (.inl (.inl k)))
          (fun j => p.lam * y (.inl (.inl j)) - y (.inl (.inr j)) *
            (p.β * p.ρ * π * p.r j ^ 2) * ∑ k, p.P k * y (.inl (.inl k)) -
            p.θ j * y (.inl (.inr j)) + p.φ * y (.inr j)))
        (fun j => p.θ j * y (.inl (.inr j)) - p.φ * y (.inr j)) := ⟨_, rfl⟩
  set y : ℝ → (Fin m ⊕ Fin m) ⊕ Fin m → ℝ :=
    fun t => Sum.elim (x t) fun j => 1 - x t (.inr j) - x t (.inl j) with hy
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (g (y t)) (Ici 0) t := by
    intro t ht
    have hk := fun k => hasDerivAt_pi.1 (hx t ht) k
    refine (hasDerivAt_pi.2 fun k => ?_).hasDerivWithinAt
    rcases k with (j | j) | j
    · have e : g (y t) (.inl (.inl j)) = field p (x t) (.inl j) := by
        simp only [hg, hy, Sum.elim_inl, field_inl]
      rw [e]
      exact hk (.inl j)
    · have e : g (y t) (.inl (.inr j)) = field p (x t) (.inr j) := by
        simp only [hg, hy, Sum.elim_inl, Sum.elim_inr, field_inr]
      rw [e]
      exact hk (.inr j)
    · have e : g (y t) (.inr j) = 0 - field p (x t) (.inr j) - field p (x t) (.inl j) := by
        simp only [hg, hy, Sum.elim_inl, Sum.elim_inr, field_inl, field_inr]
        ring
      rw [e]
      exact ((hasDerivAt_const t (1 : ℝ)).sub (hk (.inr j))).sub (hk (.inl j))
  have hC1 : ContDiff ℝ 1 g := by
    rw [hg]
    refine contDiff_pi.2 fun k => ?_
    rcases k with (j | j) | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hnon := preserves_nonnegative_of_lipschitzOnWith_of_inward (f := fun _ => g)
    (I := Ici 0) ordConnected_Ici
    (fun _ _ _ _ _ R => by
      obtain ⟨L, hL⟩ := hC1.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
        (isCompact_closedBall 0 R)
      exact ⟨L, fun _ _ => hL⟩)
    (fun _ _ z hz k hk => by
      rcases k with (j | j) | j
      · simp only [hg, Sum.elim_inl, hk, mul_zero, zero_add]
        exact mul_nonneg (mul_nonneg (hz _) (hκ j))
          (Finset.sum_nonneg fun k _ => mul_nonneg (p.P_nonneg k) (hz _))
      · simp only [hg, Sum.elim_inl, Sum.elim_inr, hk, zero_mul, mul_zero, sub_zero]
        exact add_nonneg (mul_nonneg p.lam_pos.le (hz _)) (mul_nonneg p.φ_pos.le (hz _))
      · simp only [hg, Sum.elim_inr, hk, mul_zero, sub_zero]
        exact mul_nonneg (p.θ_nonneg j) (hz _))
    hderiv (mem_Ici.2 le_rfl) (fun k => by
      rcases k with k | j
      · rcases k with j | j
        exacts [(h0 j).2.1, (h0 j).1]
      · simp only [y, Sum.elim_inr]
        linarith [(h0 j).2.2]) t ht ht
  intro j
  have h1 := hnon (.inl (.inl j))
  have h2 := hnon (.inl (.inr j))
  have h3 := hnon (.inr j)
  simp only [y, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3
  exact ⟨h2, h1, by linarith⟩

/-- **The basic reproduction number from the next-generation matrix.** For the parameters of the
model, write $\kappa_j = \beta \rho \pi r_j^2$ and $s_j^0 = \varphi / (\varphi + \theta(r_j))$.
At the disease-free equilibrium new infections in class $j$ caused by infecteds of class $k$ appear
at rate $F_{jk} = s_j^0 \kappa_j P(r_k)$, and infecteds leave at rate $\lambda$, so that $V$ is
$\lambda$ times the identity matrix. The
next-generation matrix $F V^{-1}$ has rank one, and its spectral radius is

$$
\rho(F V^{-1}) = \frac{1}{\lambda} \sum_{j=1}^m P(r_j)\, s_j^0 \kappa_j = \mathcal R_0.
$$

Source: derived here, for the basic reproduction number that the repository page [Reproduction
number of SIS with vaccination among random walkers with heterogeneous interaction
radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md) defines,
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem reproductionNumber_eq_R0 (p : Params m) :
    R0 (vecMulVec (fun j => p.φ / (p.φ + p.θ j) * (p.β * p.ρ * π * p.r j ^ 2)) p.P)
      (p.lam • 1) = reproductionNumber p := by
  have hlam := p.lam_pos
  set u : Fin m → ℝ := fun j => p.φ / (p.φ + p.θ j) * (p.β * p.ρ * π * p.r j ^ 2) with hu
  have hinv : (p.lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = p.lam⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul, mul_one, inv_mul_cancel₀ hlam.ne', one_smul]
  have hK : (vecMulVec u p.P * (p.lam • 1)⁻¹).map (algebraMap ℝ ℂ) =
      vecMulVec (fun j => ((p.lam⁻¹ * u j : ℝ) : ℂ)) (fun j => ((p.P j : ℝ) : ℂ)) := by
    rw [hinv]
    ext i j
    simp [vecMulVec_apply]
    ring
  have hnn : 0 ≤ ∑ j, p.P j * (p.lam⁻¹ * u j) := Finset.sum_nonneg fun j _ => by
    have := p.θ_nonneg j; have := p.φ_pos; have := p.β_pos; have := p.ρ_pos
    have := p.P_nonneg j
    simp only [hu]
    positivity
  rw [R0, hK, spectralRadius_vecMulVec, ENNReal.coe_toReal, coe_nnNorm]
  have hdot : ((fun j => ((p.P j : ℝ) : ℂ)) ⬝ᵥ fun j => ((p.lam⁻¹ * u j : ℝ) : ℂ)) =
      ((∑ j, p.P j * (p.lam⁻¹ * u j) : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hdot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, reproductionNumber,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := p.θ_nonneg j; have := p.φ_pos
  have : p.φ + p.θ j ≠ 0 := by positivity
  simp only [hu]
  field_simp

-- At an equilibrium with a nonnegative mean infected fraction `I`, `i_j = i_j(I)` and
-- `s_j = φ (1 - i_j) / (φ + θ_j)`.
private theorem eq_of_field_eq_zero (p : Params m) {x : Fin m ⊕ Fin m → ℝ} (hx : field p x = 0)
    (hI : 0 ≤ ∑ k, p.P k * x (.inl k)) (j : Fin m) :
    x (.inl j) = endemicInfected p (∑ k, p.P k * x (.inl k)) j ∧
      x (.inr j) = p.φ * (1 - x (.inl j)) / (p.φ + p.θ j) := by
  set I := ∑ k, p.P k * x (.inl k) with hIdef
  have hθ := p.θ_nonneg j
  have hφ := p.φ_pos
  have hlam := p.lam_pos
  have h1 := congrFun hx (.inl j)
  have h2 := congrFun hx (.inr j)
  rw [field_inl, ← hIdef, Pi.zero_apply] at h1
  rw [field_inr, ← hIdef, Pi.zero_apply] at h2
  have hs : x (.inr j) * (p.φ + p.θ j) - p.φ * (1 - x (.inl j)) = 0 := by
    linear_combination -h1 - h2
  have ha : 0 ≤ p.β * p.φ * p.ρ * π * p.r j ^ 2 * I := by
    have := p.β_pos; have := p.ρ_pos; positivity
  refine ⟨?_, by rw [eq_div_iff (by positivity)]; linarith⟩
  rw [endemicInfected, eq_div_iff (by positivity)]
  linear_combination (-(p.φ + p.θ j)) * h1 + (p.β * p.ρ * π * p.r j ^ 2 * I) * hs

-- The positive roots of the fixed-point equation `I = ∑ P_j i_j(I)`: one exists iff `R₀ > 1`; it
-- is then unique and below `1`.
private theorem root_spec (p : Params m) :
    ((∃ I, 0 < I ∧ ∑ j, p.P j * endemicInfected p I j = I) ↔ 1 < reproductionNumber p) ∧
    ∀ I, 0 < I → ∑ j, p.P j * endemicInfected p I j = I →
      I < 1 ∧ ∀ J, 0 < J → ∑ j, p.P j * endemicInfected p J j = J → J = I := by
  have hlam := p.lam_pos
  set a : Fin m → ℝ := fun j => p.β * p.φ * p.ρ * π * p.r j ^ 2 with hadef
  set b : Fin m → ℝ := fun j => p.lam * (p.φ + p.θ j) with hbdef
  have ha : ∀ j, 0 < a j := fun j => by
    have := p.β_pos; have := p.ρ_pos; have := p.φ_pos; have := p.r_pos j; simp only [hadef]
    positivity
  have hb : ∀ j, 0 < b j := fun j => by
    have := p.θ_nonneg j; have := p.φ_pos; simp only [hbdef]; positivity
  set h : ℝ → ℝ := fun I => ∑ j, p.P j * (a j / (b j + a j * I)) with hhdef
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := p.P) (by simp [p.P_sum])
  have hden : ∀ j {I : ℝ}, 0 ≤ I → 0 < b j + a j * I := fun j I hI => by
    have := ha j; have := hb j; positivity
  have hroot : ∀ I, 0 < I → (∑ j, p.P j * endemicInfected p I j = I ↔ h I = 1) := by
    intro I hI
    have he : ∑ j, p.P j * endemicInfected p I j = I * h I := by
      rw [hhdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hden j hI.le
      rw [endemicInfected]
      simp only [hadef, hbdef] at this ⊢
      field_simp
    rw [he]
    constructor
    · intro h'
      exact (mul_eq_left₀ hI.ne').1 h'
    · intro h'
      rw [h', mul_one]
  have h0 : h 0 = reproductionNumber p := by
    rw [hhdef, reproductionNumber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hb j
    simp only [hadef, hbdef, mul_zero, add_zero] at this ⊢
    have : p.φ + p.θ j ≠ 0 := by have := p.θ_nonneg j; have := p.φ_pos; positivity
    field_simp
  have hanti : ∀ I J, 0 ≤ I → I < J → h J < h I := by
    intro I J hI hIJ
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (p.P_nonneg j)
      exact div_le_div_of_nonneg_left (ha j).le (hden j hI)
        (by nlinarith [ha j])
    · refine mul_lt_mul_of_pos_left ?_ hj₀
      exact div_lt_div_of_pos_left (ha j₀) (hden j₀ hI) (by nlinarith [ha j₀])
  have h1 : h 1 < 1 := by
    calc h 1 < ∑ j, p.P j := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, ?_⟩
          · refine mul_le_of_le_one_right (p.P_nonneg j) ?_
            rw [mul_one, div_le_one (by linarith [ha j, hb j])]
            linarith [hb j]
          · refine mul_lt_of_lt_one_right hj₀ ?_
            rw [mul_one, div_lt_one (by linarith [ha j₀, hb j₀])]
            linarith [hb j₀]
      _ = 1 := p.P_sum
  have hcont : ContinuousOn h (Icc 0 1) := by
    refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
    exact continuousOn_const.div (by fun_prop) fun I hI => (hden j hI.1).ne'
  refine ⟨⟨fun ⟨I, hI, hr⟩ => ?_, fun hR => ?_⟩, fun I hI hr => ⟨?_, fun J hJ hrJ => ?_⟩⟩
  · rw [← h0, ← (hroot I hI).1 hr]
    exact hanti 0 I le_rfl hI
  · obtain ⟨I, ⟨hI0, hI1⟩, hI⟩ : 1 ∈ h '' Icc 0 1 :=
      intermediate_value_Icc' zero_le_one hcont ⟨h1.le, by rw [h0]; exact hR.le⟩
    have hIpos : 0 < I := lt_of_le_of_ne hI0 (by rintro rfl; rw [h0] at hI; linarith)
    exact ⟨I, hIpos, (hroot I hIpos).2 hI⟩
  · by_contra hge
    push Not at hge
    have := (hroot I hI).1 hr
    rcases hge.eq_or_lt with heq | hlt
    · rw [← heq] at this; linarith
    · linarith [hanti 1 I zero_le_one hlt]
  · have e1 := (hroot I hI).1 hr
    have e2 := (hroot J hJ).1 hrJ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [hanti J I hJ.le hlt]
    · linarith [hanti I J hI.le hlt]

/-- **Existence and uniqueness of the endemic equilibrium.** For the parameters of the model, an
equilibrium in $\Omega$ other than the disease-free equilibrium exists iff $\mathcal R_0 > 1$, and
it is then unique. At such an equilibrium the mean infected fraction
$I^\ast = \sum_j P(r_j)\, i_j^\ast$ lies in $(0, 1)$, each infected fraction is

$$
i_j^\ast = \frac{\beta \varphi \rho \pi r_j^2 I^\ast}{\lambda (\varphi + \theta(r_j)) +
  \beta \varphi \rho \pi r_j^2 I^\ast},
$$

and $I^\ast$ is the unique positive root of the fixed-point equation
$I = \sum_j P(r_j)\, i_j(I)$. Reading an endemic equilibrium as an equilibrium in $\Omega$ other
than the disease-free equilibrium is introduced here.

Source: as stated on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem endemic_equilibrium (p : Params m) :
    ((∃ x ∈ region m, field p x = 0 ∧ x ≠ diseaseFree p) ↔ 1 < reproductionNumber p) ∧
    ∀ x ∈ region m, field p x = 0 → x ≠ diseaseFree p →
      (∀ y ∈ region m, field p y = 0 → y ≠ diseaseFree p → y = x) ∧
      0 < ∑ k, p.P k * x (.inl k) ∧ ∑ k, p.P k * x (.inl k) < 1 ∧
      (∀ j, x (.inl j) = endemicInfected p (∑ k, p.P k * x (.inl k)) j) ∧
      ∑ j, p.P j * endemicInfected p (∑ k, p.P k * x (.inl k)) j = ∑ k, p.P k * x (.inl k) ∧
      ∀ J, 0 < J → ∑ j, p.P j * endemicInfected p J j = J → J = ∑ k, p.P k * x (.inl k) := by
  have hφ := p.φ_pos
  have hlam := p.lam_pos
  have hapos : ∀ j, 0 < p.β * p.φ * p.ρ * π * p.r j ^ 2 := fun j => by
    have := p.β_pos; have := p.ρ_pos; have := p.r_pos j; positivity
  -- the mean infected fraction of an equilibrium in the region other than the disease-free one
  have hpos : ∀ x ∈ region m, field p x = 0 → x ≠ diseaseFree p →
      0 < ∑ k, p.P k * x (.inl k) := by
    intro x hx hf hne
    have hI : 0 ≤ ∑ k, p.P k * x (.inl k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (p.P_nonneg k) (hx k).2.1
    refine lt_of_le_of_ne hI fun h0 => hne ((diseaseFree_spec p).2.2 x hf fun j => ?_)
    rw [(eq_of_field_eq_zero p hf hI j).1, ← h0, endemicInfected]
    simp
  have hroot : ∀ x ∈ region m, field p x = 0 → x ≠ diseaseFree p →
      ∑ j, p.P j * endemicInfected p (∑ k, p.P k * x (.inl k)) j = ∑ k, p.P k * x (.inl k) := by
    intro x hx hf hne
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (eq_of_field_eq_zero p hf (hpos x hx hf hne).le j).1]
  refine ⟨⟨fun ⟨x, hx, hf, hne⟩ => (root_spec p).1.1 ⟨_, hpos x hx hf hne, hroot x hx hf hne⟩,
    fun hR => ?_⟩, fun x hx hf hne => ?_⟩
  · obtain ⟨I, hI, hr⟩ := (root_spec p).1.2 hR
    set i : Fin m → ℝ := fun j => endemicInfected p I j with hidef
    have hi : ∀ j, 0 ≤ i j ∧ i j < 1 := fun j => by
      have := p.θ_nonneg j
      have hb : 0 < p.lam * (p.φ + p.θ j) := by positivity
      have := hapos j
      simp only [hidef, endemicInfected]
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    set x : Fin m ⊕ Fin m → ℝ := Sum.elim i fun j => p.φ * (1 - i j) / (p.φ + p.θ j) with hxdef
    have hsum : ∑ k, p.P k * x (.inl k) = I := by simpa [hxdef, hidef] using hr
    obtain ⟨j₀, -, -⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := p.P) (by simp [p.P_sum])
    refine ⟨x, fun j => ?_, ?_, fun he => ?_⟩
    · have := p.θ_nonneg j
      obtain ⟨hi0, hi1⟩ := hi j
      simp only [hxdef, Sum.elim_inl, Sum.elim_inr]
      refine ⟨by apply div_nonneg <;> nlinarith, hi0, ?_⟩
      rw [div_add' _ _ _ (by positivity), div_le_one (by positivity)]
      nlinarith
    · funext k
      cases k with
      | inl j =>
        have := p.θ_nonneg j
        have hb : 0 < p.lam * (p.φ + p.θ j) := by positivity
        have := hapos j
        rw [field_inl, hsum]
        simp only [hxdef, hidef, Sum.elim_inl, Sum.elim_inr, endemicInfected, Pi.zero_apply]
        have : p.lam * (p.φ + p.θ j) + p.β * p.φ * p.ρ * π * p.r j ^ 2 * I ≠ 0 := by positivity
        have : p.φ + p.θ j ≠ 0 := by positivity
        field_simp
        ring
      | inr j =>
        have := p.θ_nonneg j
        have hb : 0 < p.lam * (p.φ + p.θ j) := by positivity
        have := hapos j
        rw [field_inr, hsum]
        simp only [hxdef, hidef, Sum.elim_inl, Sum.elim_inr, endemicInfected, Pi.zero_apply]
        have : p.lam * (p.φ + p.θ j) + p.β * p.φ * p.ρ * π * p.r j ^ 2 * I ≠ 0 := by positivity
        have : p.φ + p.θ j ≠ 0 := by positivity
        field_simp
        ring
    · have h1 := congrFun he (.inl j₀)
      simp only [hxdef, Sum.elim_inl, diseaseFree_inl, hidef, endemicInfected] at h1
      have := p.θ_nonneg j₀
      have hb : 0 < p.lam * (p.φ + p.θ j₀) := by positivity
      have := hapos j₀
      have : 0 < p.β * p.φ * p.ρ * π * p.r j₀ ^ 2 * I /
          (p.lam * (p.φ + p.θ j₀) + p.β * p.φ * p.ρ * π * p.r j₀ ^ 2 * I) := by positivity
      linarith
  · set I := ∑ k, p.P k * x (.inl k) with hIdef
    have hIpos := hpos x hx hf hne
    have hr := hroot x hx hf hne
    obtain ⟨hI1, huniq⟩ := (root_spec p).2 I hIpos hr
    refine ⟨fun y hy hfy hney => ?_, hIpos, hI1, fun j => (eq_of_field_eq_zero p hf hIpos.le j).1,
      hr, huniq⟩
    have hJ := huniq _ (hpos y hy hfy hney) (hroot y hy hfy hney)
    have hJpos := hpos y hy hfy hney
    funext k
    have hinl : ∀ j, y (.inl j) = x (.inl j) := fun j => by
      rw [(eq_of_field_eq_zero p hfy hJpos.le j).1, (eq_of_field_eq_zero p hf hIpos.le j).1, hJ]
    cases k with
    | inl j => exact hinl j
    | inr j =>
      rw [(eq_of_field_eq_zero p hfy hJpos.le j).2, (eq_of_field_eq_zero p hf hIpos.le j).2,
        hinl j]

/-- **Constant vaccination rate.** For the parameters of the model with $\theta(r_j) = \theta$ for
every class $j$,

$$
\mathcal R_0 = \frac{\beta \varphi \rho \pi}{\lambda (\varphi + \theta)} \langle r^2 \rangle,
\qquad \langle r^2 \rangle = \langle r \rangle^2 + \sum_{j=1}^m P(r_j) (r_j - \langle r \rangle)^2,
$$

where $\langle r \rangle = \sum_j P(r_j) r_j$ and $\langle r^2 \rangle = \sum_j P(r_j) r_j^2$, so
at a fixed mean radius $\mathcal R_0$ increases with the variance of the radius. Reading the page's
greater heterogeneity of contact ranges as a larger variance of the radius is introduced here.

Source: as stated on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem reproductionNumber_of_const (p : Params m) {θ₀ : ℝ} (hθ : ∀ j, p.θ j = θ₀) :
    reproductionNumber p =
        p.β * p.φ * p.ρ * π / (p.lam * (p.φ + θ₀)) * ∑ j, p.P j * p.r j ^ 2 ∧
      ∑ j, p.P j * p.r j ^ 2 =
        (∑ j, p.P j * p.r j) ^ 2 + ∑ j, p.P j * (p.r j - ∑ k, p.P k * p.r k) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [reproductionNumber, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hθ j]
    have := p.lam_pos
    have : p.φ + θ₀ ≠ 0 := by have := p.θ_nonneg j; rw [hθ j] at this; have := p.φ_pos; positivity
    field_simp
  · set μ := ∑ k, p.P k * p.r k with hμ
    have e : ∀ j, p.P j * (p.r j - μ) ^ 2 = p.P j * p.r j ^ 2 - 2 * μ * (p.P j * p.r j) +
        μ ^ 2 * p.P j := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, p.P_sum, ← hμ]
    ring

end Domains.Biology.Epidemiology.SISVaccinationRadii
