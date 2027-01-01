/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz

/-!
# Threshold dynamics of the k-stage malaria intrahost model

Healthy red blood cells $x$, parasitized red blood cells $y_1, \dots, y_k$ in $k \ge 1$ successive
age classes and free merozoites $m$ evolve by
$\dot x = \varphi(x) - \beta x m$, $\dot y_1 = \beta x m - \alpha_1 y_1$,
$\dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j$ and
$\dot m = r\gamma_k y_k - \mu_m m - u\beta x m$, with positive rates, $u \ge 0$, and a net
red-cell production $\varphi$ that is positive below a homeostatic level $x^*$ and negative above
it. Taking the classes and the merozoites as the
infected compartments, the next-generation construction at the disease-free equilibrium
$(x^*, 0, \dots, 0)$ has the basic reproduction number
$\mathcal R_0 = r\beta x^* \gamma_1\cdots\gamma_k / ((\mu_m + u\beta x^*)\alpha_1\cdots\alpha_k)$.
The linearized infected subsystem there is stable exactly when $\mathcal R_0 < 1$ and has an
unstable mode exactly when $\mathcal R_0 > 1$; an equilibrium in the positive orthant exists
exactly when $\mathcal R_0 > 1$, it is then unique, and its healthy-cell level is
$\bar x = \mu_m/(\beta[r\gamma_1\cdots\gamma_k/(\alpha_1\cdots\alpha_k) - u])$; and
$\mathcal T_0 = x^*/\bar x$ exceeds $1$ exactly when $\mathcal R_0 > 1$. Adding a gametocyte
compartment fed by the last class changes none of this, since it does not feed back. Stability is
taken relative to the nonnegative orthant, for forward solutions. With or without the gametocyte
compartment, global asymptotic stability of the disease-free equilibrium on the nonnegative orthant
forces $\mathcal R_0 \le 1$. The converse, the instability of the disease-free equilibrium itself
for $\mathcal R_0 > 1$ (proved here only for the linearized subsystem) and the other global
stability statements of the page are stated in the companion module of wanted theorems.
-/

public section

open Matrix Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.MalariaIntrahost

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open MathlibExt.Analysis.ODE (IsForwardSolution)

variable {k : ℕ}

/-- **Parameters of the $k$-stage malaria intrahost model.** The net production $\varphi$ of healthy
red blood cells, the page's $\varphi(x) = f(x) - \mu_x x$, which is $C^1$ with a level $x^* > 0$
such that $\varphi > 0$ on $[0, x^*)$ and $\varphi < 0$ on $(x^*, \infty)$ (homeostatic production);
the infection rate $\beta$; the number $r$ of merozoites released by a bursting cell; the mean
number $u \ge 0$ of merozoites lost per invasion; the death rate $\mu_m$ of free merozoites; and
the exit rates and passage rates of the $k$ age classes of parasitized cells, indexed from $0$, so
that the rates at index $j$ are the page's $\alpha_{j+1}$ and $\gamma_{j+1}$. All rates are
positive, as the page requires.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
structure Params (k : ℕ) where
  /-- The net production of healthy red blood cells. -/
  φ : ℝ → ℝ
  /-- The homeostatic level of healthy red blood cells. -/
  xstar : ℝ
  /-- The rate at which free merozoites infect healthy red blood cells. -/
  β : ℝ
  /-- The number of merozoites released by a bursting cell. -/
  r : ℝ
  /-- The mean number of merozoites lost per invasion. -/
  u : ℝ
  /-- The death rate of free merozoites. -/
  μm : ℝ
  /-- The exit rates of the age classes of parasitized cells. -/
  α : Fin k → ℝ
  /-- The passage rates of the age classes of parasitized cells. -/
  γ : Fin k → ℝ
  /-- The net production is continuously differentiable. -/
  contDiff_φ : ContDiff ℝ 1 φ
  /-- The homeostatic level is positive. -/
  xstar_pos : 0 < xstar
  /-- The net production is positive below the homeostatic level. -/
  φ_pos : ∀ x, 0 ≤ x → x < xstar → 0 < φ x
  /-- The net production is negative above the homeostatic level. -/
  φ_neg : ∀ x, xstar < x → φ x < 0
  /-- The infection rate is positive. -/
  β_pos : 0 < β
  /-- A bursting cell releases a positive number of merozoites. -/
  r_pos : 0 < r
  /-- The merozoite loss per invasion is nonnegative. -/
  u_nonneg : 0 ≤ u
  /-- The merozoite death rate is positive. -/
  μm_pos : 0 < μm
  /-- The exit rates are positive. -/
  α_pos : ∀ j, 0 < α j
  /-- The passage rates are positive. -/
  γ_pos : ∀ j, 0 < γ j

namespace Params

variable (p : Params k)

/-- **The basic reproduction number of the model.** The page's

$$\mathcal R_0 = \frac{r\beta x^*}{\mu_m + u\beta x^*}\,
\frac{\gamma_1\cdots\gamma_k}{\alpha_1\cdots\alpha_k},$$

the merozoite yield $r\gamma_1\cdots\gamma_k/(\alpha_1\cdots\alpha_k)$ of an infected cell times the
fraction $\beta x^*/(\mu_m + u\beta x^*)$ of merozoites that invade before dying, at the
disease-free level $x^*$ of healthy cells.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
noncomputable def reproductionNumber : ℝ :=
  p.r * p.β * p.xstar / (p.μm + p.u * p.β * p.xstar) * ((∏ j, p.γ j) / ∏ j, p.α j)

theorem reproductionNumber_eq : p.reproductionNumber =
    p.r * p.β * p.xstar / (p.μm + p.u * p.β * p.xstar) * ((∏ j, p.γ j) / ∏ j, p.α j) := by
  rw [reproductionNumber]

/-- **The transmission matrix of the model at the disease-free equilibrium.** The infected
compartments are the $k$ classes of parasitized cells followed by the free merozoites, indexed
$0, \dots, k$. New infections appear only in the first class: at the disease-free level $x^*$ of
healthy cells a free merozoite infects at the rate $\beta x^*$, so the only nonzero entry is
$\beta x^*$, in the row of the first class and the column of the merozoites. The transmission
matrix of the model is introduced here.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
noncomputable def transmission : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = k then p.β * p.xstar else 0

/-- **The transition matrix of the model at the disease-free equilibrium.** On the same infected
compartments, each class leaves at its exit rate and feeds the next class at its passage rate,
the last class feeds the merozoites at $r$ times its passage rate, and the merozoites are lost at
the rate $\mu_m + u\beta x^*$, by death and by invasion. In matrix form each diagonal entry is the
exit rate of a compartment and the entry below it is minus the rate of transfer into the next
compartment, so the matrix is lower-triangular. The transition matrix of the model is introduced
here; its rates are those of the model on the page.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
noncomputable def transition : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = j then (if h : (i : ℕ) < k then p.α ⟨i, h⟩ else p.μm + p.u * p.β * p.xstar)
    else if h : (j : ℕ) + 1 = i then
      -((if (i : ℕ) = k then p.r else 1) * p.γ ⟨j, by have := i.isLt; omega⟩)
    else 0

-- ℕ-indexed stage rates, padded with `1`.
private noncomputable def αN (n : ℕ) : ℝ := if h : n < k then p.α ⟨n, h⟩ else 1
private noncomputable def γN (n : ℕ) : ℝ := if h : n < k then p.γ ⟨n, h⟩ else 1

private theorem αN_pos (n : ℕ) : 0 < p.αN n := by
  unfold αN; split_ifs <;> [exact p.α_pos _; exact one_pos]

private theorem γN_pos (n : ℕ) : 0 < p.γN n := by
  unfold γN; split_ifs <;> [exact p.γ_pos _; exact one_pos]

-- Diagonal and subdiagonal of the transition matrix, ℕ-indexed.
private noncomputable def dN (n : ℕ) : ℝ := if n < k then p.αN n else p.μm + p.u * p.β * p.xstar
private noncomputable def sN (n : ℕ) : ℝ := (if n = k then p.r else 1) * p.γN (n - 1)

private theorem dN_pos (n : ℕ) : 0 < p.dN n := by
  unfold dN; split_ifs
  · exact p.αN_pos n
  · have := p.u_nonneg; have := p.β_pos; have := p.xstar_pos; have := p.μm_pos; positivity

private theorem transition_apply (i j : Fin (k + 1)) :
    p.transition i j = if i = j then p.dN i else if (j : ℕ) + 1 = i then -p.sN i else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [transition, of_apply, ite_true, dN, αN]
    split_ifs <;> rfl
  · by_cases h : (j : ℕ) + 1 = i
    · have hj : (j : ℕ) < k := by have := i.isLt; omega
      have hi1 : (i : ℕ) - 1 < k := by omega
      simp only [transition, of_apply, hij, ite_false, h, sN, γN, hi1, dite_true, ite_true]
      congr 3
      exact Fin.ext (by simp; omega)
    · simp [transition, hij, h]

private theorem transition_lower (i j : Fin (k + 1)) (hij : i < j) : p.transition i j = 0 := by
  rw [transition_apply]
  have h1 : i ≠ j := ne_of_lt hij
  have h2 : ¬ (j : ℕ) + 1 = i := by have : (i : ℕ) < j := hij; omega
  simp [h1, h2]

private theorem transition_isLowerTriangular : p.transition.IsLowerTriangular := by
  intro i j hij
  exact p.transition_lower i j hij

private theorem transition_diag (i : Fin (k + 1)) : p.transition i i = p.dN i := by
  simp [transition_apply]

private theorem transition_isNonsingularMMatrix : p.transition.IsNonsingularMMatrix := by
  refine ⟨fun i j hij => ?_, (Matrix.IsLowerTriangular.isHurwitz_iff
    (Matrix.BlockTriangular.neg p.transition_isLowerTriangular)).2 fun i => by
      rw [Matrix.neg_apply, transition_diag]; exact neg_neg_of_pos (p.dN_pos i)⟩
  rw [transition_apply]
  simp only [hij, ite_false]
  split_ifs
  · unfold sN; have := p.γN_pos ((i : ℕ) - 1); have := p.r_pos
    split_ifs <;> nlinarith
  · exact le_rfl

-- The first column of the inverse transition matrix, ℕ-indexed: the mean time an individual
-- newly infected into the first stage spends in each later compartment.
private noncomputable def wN : ℕ → ℝ
  | 0 => 1 / p.dN 0
  | n + 1 => p.sN (n + 1) * wN n / p.dN (n + 1)

private theorem transition_mul_apply (i : Fin (k + 1)) (w : Fin (k + 1) → ℝ) :
    (p.transition *ᵥ w) i =
      p.dN i * w i + if h : (i : ℕ) = 0 then 0 else -p.sN i * w ⟨(i : ℕ) - 1, by omega⟩ := by
  have key : ∀ j, p.transition i j * w j =
      (if j = i then p.dN i * w i else 0) + (if (j : ℕ) + 1 = i then -p.sN i * w j else 0) := by
    intro j
    rw [transition_apply]
    by_cases h1 : i = j
    · subst h1; simp
    · have h1' : j ≠ i := Ne.symm h1
      by_cases h2 : (j : ℕ) + 1 = i <;> simp [h1, h1', h2]
  simp only [mulVec, dotProduct, key, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ (j : ℕ) + 1 = i := by omega
    simp [this]
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · simp [show ((i : ℕ) - 1) + 1 = (i : ℕ) by omega]
    · intro j _ hj
      have : ¬ (j : ℕ) + 1 = i := fun hc => hj (Fin.ext (by simp; omega))
      simp [this]
    · simp

private theorem transition_mulVec_wN :
    p.transition *ᵥ (fun j => p.wN j) =
      fun i : Fin (k + 1) => if (i : ℕ) = 0 then (1 : ℝ) else 0 := by
  funext i
  rw [transition_mul_apply]
  split_ifs with h
  · have hi : i = 0 := Fin.ext h
    subst hi
    simp only [Fin.val_zero, wN, add_zero]
    field_simp [(p.dN_pos 0).ne']
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    simp only [hn, wN, Nat.add_sub_cancel]
    field_simp [(p.dN_pos (n + 1)).ne']
    ring

private theorem wN_of_lt {n : ℕ} (hn : n < k) :
    p.wN n = (∏ l ∈ Finset.range n, p.γN l) / ∏ l ∈ Finset.range (n + 1), p.αN l := by
  induction n with
  | zero => simp [wN, dN, hn]
  | succ n ih =>
    have hn' : n < k := by omega
    have hs : p.sN (n + 1) = p.γN n := by simp [sN, show n + 1 ≠ k by omega]
    have hd : p.dN (n + 1) = p.αN (n + 1) := by simp [dN, hn]
    rw [wN, ih hn', hs, hd, Finset.prod_range_succ (fun l => p.γN l) n,
      Finset.prod_range_succ (fun l => p.αN l) (n + 1)]
    have h1 := p.αN_pos (n + 1)
    have h2 : 0 < ∏ l ∈ Finset.range (n + 1), p.αN l :=
      Finset.prod_pos fun l _ => p.αN_pos l
    field_simp

private theorem prod_γN : ∏ l ∈ Finset.range k, p.γN l = ∏ j, p.γ j := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ => by simp [γN, j.isLt]

private theorem prod_αN : ∏ l ∈ Finset.range k, p.αN l = ∏ j, p.α j := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ => by simp [αN, j.isLt]

private theorem wN_k [NeZero k] :
    p.wN k = p.r * ((∏ j, p.γ j) / ∏ j, p.α j) / (p.μm + p.u * p.β * p.xstar) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  have hs : p.sN (n + 1) = p.r * p.γN n := by simp [sN]
  have hd : p.dN (n + 1) = p.μm + p.u * p.β * p.xstar := by simp [dN]
  rw [wN, wN_of_lt p (by omega : n < n + 1), hs, hd, ← prod_γN, ← prod_αN,
    Finset.prod_range_succ (fun l => p.γN l) n]
  have h2 : 0 < ∏ l ∈ Finset.range (n + 1), p.αN l := Finset.prod_pos fun l _ => p.αN_pos l
  have h3 : 0 < p.μm + p.u * p.β * p.xstar := by
    have := p.u_nonneg; have := p.β_pos; have := p.xstar_pos; have := p.μm_pos; positivity
  field_simp

/-- **The basic reproduction number is the spectral radius of the next-generation matrix.** Let
$F$ be the transmission matrix and $V$ the transition matrix of the model at the disease-free
equilibrium, with at least one class of parasitized cells. Then the basic reproduction number of
the next-generation construction, the spectral radius of $F V^{-1}$, is the page's closed form
$\mathcal R_0$: the product $F V^{-1}$ has a single nonzero row, whose entry on the diagonal is
$\mathcal R_0$.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem r0_transmission_transition [NeZero k] :
    R0 p.transmission p.transition = p.reproductionNumber := by
  have hdet : IsUnit p.transition.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 p.transition_isNonsingularMMatrix.isUnit
  have hval : ∀ j : Fin (k + 1), (j : ℕ) = 0 ↔ j = 0 := fun j =>
    ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  have hlast : ∀ j : Fin (k + 1), (j : ℕ) = k ↔ j = Fin.last k := fun j =>
    ⟨fun h => Fin.ext (by rw [h, Fin.val_last]), fun h => by rw [h, Fin.val_last]⟩
  have hcol : p.transition⁻¹ *ᵥ (fun i : Fin (k + 1) => if (i : ℕ) = 0 then (1 : ℝ) else 0) =
      fun j : Fin (k + 1) => p.wN j := by
    rw [← p.transition_mulVec_wN, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have hentry : p.transition⁻¹ (Fin.last k) 0 = p.wN k := by
    have := congrFun hcol (Fin.last k)
    simpa [Matrix.mulVec, dotProduct, hval] using this
  have hFV : p.transmission * p.transition⁻¹ =
      replicateCol Unit (fun i : Fin (k + 1) => if (i : ℕ) = 0 then p.β * p.xstar else 0) *
        replicateRow Unit (fun j => p.transition⁻¹ (Fin.last k) j) := by
    ext i j
    by_cases hi : i = 0
    · subst hi
      simp [Matrix.mul_apply, transmission, hlast]
    · simp [Matrix.mul_apply, transmission, hi]
  have hmap : (replicateCol Unit (fun i : Fin (k + 1) => if (i : ℕ) = 0 then p.β * p.xstar else 0) *
        replicateRow Unit (fun j => p.transition⁻¹ (Fin.last k) j)).map (algebraMap ℝ ℂ) =
      replicateCol Unit (fun i : Fin (k + 1) =>
          ((if (i : ℕ) = 0 then p.β * p.xstar else 0 : ℝ) : ℂ)) *
        replicateRow Unit (fun j => ((p.transition⁻¹ (Fin.last k) j : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton]
    push_cast
    rfl
  have hdot : (fun j => ((p.transition⁻¹ (Fin.last k) j : ℝ) : ℂ)) ⬝ᵥ
      (fun i : Fin (k + 1) => ((if (i : ℕ) = 0 then p.β * p.xstar else 0 : ℝ) : ℂ)) =
      ((p.wN k * (p.β * p.xstar) : ℝ) : ℂ) := by
    simp only [dotProduct, hval]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp), hentry]
    simp
  have hpos : 0 ≤ p.wN k * (p.β * p.xstar) := by
    rw [wN_k]
    have := p.u_nonneg; have := p.β_pos; have := p.xstar_pos; have := p.μm_pos
    have := p.r_pos
    have h1 : 0 < ∏ j, p.γ j := Finset.prod_pos fun j _ => p.γ_pos j
    have h2 : 0 < ∏ j, p.α j := Finset.prod_pos fun j _ => p.α_pos j
    positivity
  rw [R0, hFV, hmap, ← vecMulVec_eq Unit, Matrix.spectralRadius_vecMulVec, hdot,
    ENNReal.coe_toReal, coe_nnNorm,
    Complex.norm_real, Real.norm_of_nonneg hpos, wN_k, reproductionNumber]
  have h3 : 0 < p.μm + p.u * p.β * p.xstar := by
    have := p.u_nonneg; have := p.β_pos; have := p.xstar_pos; have := p.μm_pos; positivity
  field_simp

private theorem transmission_nonneg (i j : Fin (k + 1)) : 0 ≤ p.transmission i j := by
  have := p.β_pos; have := p.xstar_pos
  simp only [transmission, of_apply]
  split_ifs <;> positivity

/-- **Threshold at the disease-free equilibrium, stability half.** Let $F$ and $V$ be the
transmission and transition matrices of the model, with at least one class of parasitized cells.
Every eigenvalue of $F - V$, the matrix of the infected subsystem linearized at the disease-free
equilibrium, has negative real part exactly when $\mathcal R_0 < 1$.

It applies `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one`.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem isHurwitz_iff [NeZero k] :
    (p.transmission - p.transition).IsHurwitz ↔ p.reproductionNumber < 1 := by
  rw [← p.r0_transmission_transition]
  exact MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one
    p.transmission_nonneg p.transition_isNonsingularMMatrix

/-- **Threshold at the disease-free equilibrium, instability half.** Let $F$ and $V$ be the
transmission and transition matrices of the model, with at least one class of parasitized cells.
The matrix $F - V$ of the infected subsystem linearized at the disease-free equilibrium has an
eigenvalue with positive real part exactly when $\mathcal R_0 > 1$: the page's instability of the
disease-free equilibrium for $\mathcal R_0 > 1$, in linearized form.

It applies `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem exists_re_pos_iff [NeZero k] :
    (∃ μ ∈ spectrum ℂ ((p.transmission - p.transition).map (algebraMap ℝ ℂ)), 0 < μ.re) ↔
      1 < p.reproductionNumber := by
  rw [← p.r0_transmission_transition]
  exact MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0
    p.transmission_nonneg p.transition_isNonsingularMMatrix

/-- **The vector field of the model.** The page's system on the state $(x, y_1, \dots, y_k, m)$,
stored with $x$ at index $0$, $y_j$ at index $j$ and $m$ at index $k + 1$:

$$\dot x = \varphi(x) - \beta x m, \qquad \dot y_1 = \beta x m - \alpha_1 y_1, \qquad
\dot y_j = \gamma_{j-1} y_{j-1} - \alpha_j y_j \quad (2 \le j \le k),$$

$$\dot m = r\gamma_k y_k - \mu_m m - u\beta x m.$$

The page takes $k \ge 1$; with $k = 0$ the single infected coordinate is the merozoite pool, fed
directly by invasion.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
noncomputable def field (x : Fin (k + 2) → ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons (p.φ (x 0) - p.β * x 0 * x (Fin.last (k + 1)))
    fun i : Fin (k + 1) =>
      (if hi : (i : ℕ) = 0 then p.β * x 0 * x (Fin.last (k + 1))
        else (if (i : ℕ) = k then p.r else 1) * p.γ ⟨(i : ℕ) - 1, by omega⟩ *
          x ⟨i, by omega⟩) -
      (if h : (i : ℕ) < k then p.α ⟨i, h⟩ else p.μm + p.u * p.β * x 0) * x i.succ

theorem field_zero (x : Fin (k + 2) → ℝ) :
    p.field x 0 = p.φ (x 0) - p.β * x 0 * x (Fin.last (k + 1)) := by
  simp [field]

theorem field_succ (x : Fin (k + 2) → ℝ) (i : Fin (k + 1)) :
    p.field x i.succ =
      (if hi : (i : ℕ) = 0 then p.β * x 0 * x (Fin.last (k + 1))
        else (if (i : ℕ) = k then p.r else 1) * p.γ ⟨(i : ℕ) - 1, by omega⟩ *
          x ⟨i, by omega⟩) -
      (if h : (i : ℕ) < k then p.α ⟨i, h⟩ else p.μm + p.u * p.β * x 0) * x i.succ := by
  simp [field]

theorem field_succ_eq_mulVec [NeZero k] (x : Fin (k + 2) → ℝ) (hx : x 0 = p.xstar) :
    (fun i : Fin (k + 1) => p.field x i.succ) =
      (p.transmission - p.transition) *ᵥ fun i => x i.succ := by
  funext i
  have hlast : ∀ j : Fin (k + 1), (j : ℕ) = k ↔ j = Fin.last k := fun j =>
    ⟨fun h => Fin.ext (by rw [h, Fin.val_last]), fun h => by rw [h, Fin.val_last]⟩
  have hF : (p.transmission *ᵥ fun i => x i.succ) i =
      if (i : ℕ) = 0 then p.β * p.xstar * x (Fin.last (k + 1)) else 0 := by
    simp only [mulVec, dotProduct, transmission, of_apply, hlast]
    split_ifs with h
    · simp [h, ite_mul, Finset.sum_ite_eq']
    · simp [h]
  rw [field_succ, Matrix.sub_mulVec, Pi.sub_apply, transition_mul_apply, hF]
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    simp [dN, αN, hk0, hx]
  · simp only [hi0, dite_false, ite_false, dN, sN, γN, hx]
    have h1 : (i : ℕ) - 1 < k := by omega
    have hz : x (Fin.succ ⟨(i : ℕ) - 1, by omega⟩) = x ⟨i, by omega⟩ := by
      congr 1; exact Fin.ext (by simp; omega)
    simp only [h1, dite_true, hz, αN]
    split_ifs <;> ring

theorem φ_xstar : p.φ p.xstar = 0 := by
  have hc : Continuous p.φ := p.contDiff_φ.continuous
  apply le_antisymm
  · have ht : Tendsto p.φ (𝓝[>] p.xstar) (𝓝 (p.φ p.xstar)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with x hx using (p.φ_neg x hx).le
  · have ht : Tendsto p.φ (𝓝[<] p.xstar) (𝓝 (p.φ p.xstar)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT p.xstar_pos] with x hx using (p.φ_pos x hx.1.le hx.2).le

/-- **The disease-free equilibrium.** The page's state $(x^*, 0, \dots, 0)$.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
noncomputable def dfe : Fin (k + 2) → ℝ := Fin.cons p.xstar 0

/-- **The disease-free state is an equilibrium.** With at least one class of parasitized cells,
the vector field vanishes at $(x^*, 0, \dots, 0)$.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem field_dfe [NeZero k] : p.field p.dfe = 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [field_zero, dfe, φ_xstar]
  · have h := congrFun (p.field_succ_eq_mulVec p.dfe (by simp [dfe])) i
    rw [h]
    simp only [dfe, Fin.cons_succ, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) i

-- ℕ-indexed facts about the chain of stages.
private theorem wN_zero (hk : 0 < k) : p.wN 0 = 1 / p.αN 0 := by
  simp [wN, dN, hk]

private theorem wN_succ_of_lt {n : ℕ} (hn : n + 1 < k) :
    p.wN (n + 1) = p.γN n * p.wN n / p.αN (n + 1) := by
  simp [wN, dN, sN, hn, show n + 1 ≠ k by omega]

private noncomputable def yield : ℝ := (∏ j, p.γ j) / ∏ j, p.α j

private theorem yield_pos : 0 < p.yield := by
  unfold yield
  exact div_pos (Finset.prod_pos fun j _ => p.γ_pos j) (Finset.prod_pos fun j _ => p.α_pos j)

private theorem γN_wN_last [NeZero k] : p.γN (k - 1) * p.wN (k - 1) = p.yield := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [wN_of_lt p (by omega : n < n + 1), yield, ← prod_γN, ← prod_αN,
    Finset.prod_range_succ (fun l => p.γN l) n]
  have h2 : 0 < ∏ l ∈ Finset.range (n + 1), p.αN l := Finset.prod_pos fun l _ => p.αN_pos l
  field_simp

private theorem αN_eq {n : ℕ} (hn : n < k) : p.αN n = p.α ⟨n, hn⟩ := by simp [αN, hn]

private theorem γN_eq {n : ℕ} (hn : n < k) : p.γN n = p.γ ⟨n, hn⟩ := by simp [γN, hn]

-- At an equilibrium, every stage holds the inflow `β x m` times the chain weight.
private theorem stage_eq_of_field_eq_zero {x : Fin (k + 2) → ℝ} (hx : p.field x = 0)
    {n : ℕ} (hn : n < k) :
    x ⟨n + 1, by omega⟩ = p.β * x 0 * x (Fin.last (k + 1)) * p.wN n := by
  induction n with
  | zero =>
    have h := congrFun hx (Fin.succ ⟨0, by omega⟩)
    rw [field_succ] at h
    simp only [dite_true, hn, Pi.zero_apply] at h
    have hα := p.α_pos ⟨0, hn⟩
    rw [wN_zero p hn, αN_eq p hn]
    have : x (Fin.succ ⟨0, by omega⟩) = x ⟨0 + 1, by omega⟩ := rfl
    rw [← this]
    field_simp
    linarith
  | succ n ih =>
    have h := congrFun hx (Fin.succ ⟨n + 1, by omega⟩)
    rw [field_succ] at h
    simp only [Nat.add_one_ne_zero, dite_false, hn, dite_true, Pi.zero_apply,
      show n + 1 ≠ k by omega, ite_false, one_mul, Nat.add_sub_cancel] at h
    have hα := p.α_pos ⟨n + 1, hn⟩
    have hs : x (Fin.succ ⟨n + 1, by omega⟩) = x ⟨n + 1 + 1, by omega⟩ := rfl
    rw [hs, ih (by omega)] at h
    rw [wN_succ_of_lt p hn, αN_eq p hn, γN_eq p (by omega)]
    field_simp
    linarith

-- At an equilibrium, the merozoite equation.
private theorem merozoite_eq_of_field_eq_zero [NeZero k] {x : Fin (k + 2) → ℝ}
    (hx : p.field x = 0) :
    p.r * p.γN (k - 1) * x ⟨k, by omega⟩ = (p.μm + p.u * p.β * x 0) * x (Fin.last (k + 1)) := by
  have hk := NeZero.ne k
  have h := congrFun hx (Fin.last k).succ
  rw [field_succ] at h
  simp only [Fin.val_last, hk, dite_false, ite_true, lt_irrefl, Pi.zero_apply,
    Fin.succ_last] at h
  rw [γN_eq p (by omega)]
  linarith

private theorem last_stage_eq [NeZero k] {x : Fin (k + 2) → ℝ} (hx : p.field x = 0) :
    x ⟨k, by omega⟩ = p.β * x 0 * x (Fin.last (k + 1)) * p.wN (k - 1) := by
  have hk := NeZero.ne k
  have h := p.stage_eq_of_field_eq_zero hx (n := k - 1) (by omega)
  have he : (⟨k - 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
  rwa [he] at h

-- The red-cell level at a positive equilibrium.
private theorem pos_equilibrium_fst' [NeZero k] {x : Fin (k + 2) → ℝ} (hpos : ∀ i, 0 < x i)
    (hx : p.field x = 0) : x 0 * (p.β * (p.r * p.yield - p.u)) = p.μm := by
  have hm := hpos (Fin.last (k + 1))
  have h1 := p.merozoite_eq_of_field_eq_zero hx
  rw [p.last_stage_eq hx] at h1
  have h2 : p.r * p.β * x 0 * (p.γN (k - 1) * p.wN (k - 1)) * x (Fin.last (k + 1)) =
      (p.μm + p.u * p.β * x 0) * x (Fin.last (k + 1)) := by linarith
  rw [γN_wN_last] at h2
  have h3 := mul_right_cancel₀ hm.ne' h2
  linarith

/-- **The healthy-cell level of the endemic equilibrium.** With at least one class of parasitized
cells, an equilibrium in the positive orthant has healthy-cell level
$\bar x = \mu_m / (\beta[r\gamma_1\cdots\gamma_k/(\alpha_1\cdots\alpha_k) - u])$.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem pos_equilibrium_zero [NeZero k] {x : Fin (k + 2) → ℝ} (hpos : ∀ i, 0 < x i)
    (hx : p.field x = 0) :
    x 0 = p.μm / (p.β * (p.r * ((∏ j, p.γ j) / ∏ j, p.α j) - p.u)) := by
  have h := p.pos_equilibrium_fst' hpos hx
  have hne : p.β * (p.r * p.yield - p.u) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact p.μm_pos.ne' h.symm
  rw [eq_div_iff (by simpa [yield] using hne)]
  simpa [yield] using h

-- A positive equilibrium forces `R₀ > 1`.
private theorem one_lt_of_pos_equilibrium [NeZero k] {x : Fin (k + 2) → ℝ}
    (hpos : ∀ i, 0 < x i) (hx : p.field x = 0) : 1 < p.reproductionNumber := by
  have h := p.pos_equilibrium_fst' hpos hx
  have hx0 := hpos 0
  have hm := hpos (Fin.last (k + 1))
  have hβ := p.β_pos
  have hφ : 0 < p.φ (x 0) := by
    have h0 := congrFun hx 0
    rw [field_zero] at h0
    simp only [Pi.zero_apply] at h0
    nlinarith [mul_pos (mul_pos hβ hx0) hm]
  have hlt : x 0 < p.xstar := by
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd (p.φ_neg _ hlt) (not_lt.mpr hφ.le)
    · rw [← heq, φ_xstar] at hφ; exact lt_irrefl 0 hφ
  have hd : 0 < p.r * p.yield - p.u := by
    by_contra hd; push Not at hd
    have : x 0 * (p.β * (p.r * p.yield - p.u)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx0.le (mul_nonpos_of_nonneg_of_nonpos hβ.le hd)
    linarith [p.μm_pos]
  have hden : 0 < p.μm + p.u * p.β * p.xstar := by
    have := p.u_nonneg; have := p.xstar_pos; have := p.μm_pos; positivity
  have hkey : p.μm + p.u * p.β * p.xstar < p.r * p.β * p.xstar * p.yield := by
    nlinarith [mul_lt_mul_of_pos_right hlt (mul_pos hβ hd)]
  rw [reproductionNumber, show (∏ j, p.γ j) / ∏ j, p.α j = p.yield from rfl,
    div_mul_eq_mul_div, one_lt_div hden]
  linarith

private noncomputable def xbar : ℝ := p.μm / (p.β * (p.r * p.yield - p.u))

private noncomputable def endemic : Fin (k + 2) → ℝ :=
  Fin.cons p.xbar fun i : Fin (k + 1) =>
    if (i : ℕ) < k then p.φ p.xbar * p.wN i else p.φ p.xbar / (p.β * p.xbar)

private theorem wN_pos {n : ℕ} (hn : n < k) : 0 < p.wN n := by
  rw [wN_of_lt p hn]
  exact div_pos (Finset.prod_pos fun l _ => p.γN_pos l) (Finset.prod_pos fun l _ => p.αN_pos l)

private theorem yield_sub_pos (h : 1 < p.reproductionNumber) : 0 < p.r * p.yield - p.u := by
  have hden : 0 < p.μm + p.u * p.β * p.xstar := by
    have := p.u_nonneg; have := p.β_pos; have := p.xstar_pos; have := p.μm_pos; positivity
  rw [reproductionNumber, show (∏ j, p.γ j) / ∏ j, p.α j = p.yield from rfl,
    div_mul_eq_mul_div, one_lt_div hden] at h
  have hβx : 0 < p.β * p.xstar := mul_pos p.β_pos p.xstar_pos
  nlinarith [p.μm_pos]

private theorem xbar_mul (h : 1 < p.reproductionNumber) :
    p.xbar * (p.β * (p.r * p.yield - p.u)) = p.μm := by
  have := p.yield_sub_pos h
  have := p.β_pos
  rw [xbar]; field_simp

private theorem xbar_pos (h : 1 < p.reproductionNumber) : 0 < p.xbar := by
  have := p.yield_sub_pos h; have := p.β_pos; have := p.μm_pos
  rw [xbar]; positivity

private theorem xbar_lt (h : 1 < p.reproductionNumber) : p.xbar < p.xstar := by
  have hd := p.yield_sub_pos h
  have hden : 0 < p.μm + p.u * p.β * p.xstar := by
    have := p.u_nonneg; have := p.β_pos; have := p.xstar_pos; have := p.μm_pos; positivity
  have h' := h
  rw [reproductionNumber, show (∏ j, p.γ j) / ∏ j, p.α j = p.yield from rfl,
    div_mul_eq_mul_div, one_lt_div hden] at h'
  have hm := p.xbar_mul h
  have hβd : 0 < p.β * (p.r * p.yield - p.u) := mul_pos p.β_pos hd
  by_contra hle
  push Not at hle
  nlinarith [mul_le_mul_of_nonneg_right hle hβd.le]

private theorem φ_xbar_pos (h : 1 < p.reproductionNumber) : 0 < p.φ p.xbar :=
  p.φ_pos _ (p.xbar_pos h).le (p.xbar_lt h)

private theorem endemic_pos (h : 1 < p.reproductionNumber) (i : Fin (k + 2)) :
    0 < p.endemic i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [endemic] using p.xbar_pos h
  · simp only [endemic, Fin.cons_succ]
    split_ifs with hi
    · exact mul_pos (p.φ_xbar_pos h) (p.wN_pos hi)
    · exact div_pos (p.φ_xbar_pos h) (mul_pos p.β_pos (p.xbar_pos h))

private theorem field_endemic [NeZero k] (h : 1 < p.reproductionNumber) :
    p.field p.endemic = 0 := by
  have hxb := p.xbar_pos h
  have hβ := p.β_pos
  have hk := NeZero.ne k
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [field_zero, endemic, Fin.cons_zero, Pi.zero_apply]
    have hl : (Fin.cons p.xbar (fun i : Fin (k + 1) => if (i : ℕ) < k then p.φ p.xbar * p.wN i
        else p.φ p.xbar / (p.β * p.xbar)) : Fin (k + 2) → ℝ) (Fin.last (k + 1)) =
        p.φ p.xbar / (p.β * p.xbar) := by
      rw [← Fin.succ_last, Fin.cons_succ]; simp
    rw [hl]; field_simp; ring
  · have hφ := p.φ_xbar_pos h
    have hlast : p.endemic (Fin.last (k + 1)) = p.φ p.xbar / (p.β * p.xbar) := by
      rw [← Fin.succ_last]; simp [endemic]
    have h0 : p.endemic 0 = p.xbar := by simp [endemic]
    have hsucc : ∀ j : Fin (k + 1), p.endemic j.succ =
        if (j : ℕ) < k then p.φ p.xbar * p.wN j else p.φ p.xbar / (p.β * p.xbar) :=
      fun j => by simp [endemic]
    rw [field_succ, h0, hlast, hsucc]
    by_cases hi0 : (i : ℕ) = 0
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      simp only [hi0, dite_true, hk0, ite_true, Pi.zero_apply]
      rw [← αN_eq p hk0, wN_zero p hk0]
      have := p.αN_pos 0
      field_simp
      ring
    · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have hprev : p.endemic ⟨(i : ℕ), by omega⟩ = p.φ p.xbar * p.wN n := by
        have : (⟨(i : ℕ), by omega⟩ : Fin (k + 2)) = Fin.succ ⟨n, by omega⟩ :=
          Fin.ext (by simp [hn])
        rw [this, hsucc]
        simp [show n < k by omega]
      simp only [hi0, dite_false, Pi.zero_apply]
      rw [hprev, ← γN_eq p (by omega)]
      have hn1 : (i : ℕ) - 1 = n := by omega
      rw [hn1]
      by_cases hik : (i : ℕ) < k
      · simp only [hik, dite_true, ite_true, show (i : ℕ) ≠ k by omega, ite_false, one_mul]
        rw [← αN_eq p hik, hn, wN_succ_of_lt p (by omega)]
        have := p.αN_pos (n + 1)
        field_simp
        ring
      · have hik' : (i : ℕ) = k := by omega
        simp only [hik', lt_self_iff_false, dite_false, ite_false, ite_true]
        have hy : p.γN n * p.wN n = p.yield := by
          rw [← p.γN_wN_last]; congr 2 <;> omega
        have hm := p.xbar_mul h
        rw [← hm]
        have hr : p.r * p.γN n * (p.φ p.xbar * p.wN n) = p.φ p.xbar * p.r * (p.γN n * p.wN n) := by
          ring
        rw [hr, hy]
        field_simp
        ring

private theorem eq_endemic [NeZero k] {x : Fin (k + 2) → ℝ} (hpos : ∀ i, 0 < x i)
    (hx : p.field x = 0) : x = p.endemic := by
  have h1 := p.one_lt_of_pos_equilibrium hpos hx
  have hd := p.yield_sub_pos h1
  have hβ := p.β_pos
  have hx0 : x 0 = p.xbar := by
    rw [xbar, eq_div_iff (mul_pos hβ hd).ne']
    exact p.pos_equilibrium_fst' hpos hx
  have hm : x (Fin.last (k + 1)) = p.φ (x 0) / (p.β * x 0) := by
    have h0 := congrFun hx 0
    rw [field_zero] at h0
    simp only [Pi.zero_apply] at h0
    have := hpos 0
    field_simp
    linarith
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [endemic, hx0]
  · simp only [endemic, Fin.cons_succ]
    split_ifs with hi
    · have hs := p.stage_eq_of_field_eq_zero hx hi
      have he : x i.succ = x ⟨(i : ℕ) + 1, by omega⟩ := rfl
      rw [he, hs, hm, ← hx0]
      have := hpos 0
      field_simp
    · have hil : i = Fin.last k := Fin.ext (by simp; omega)
      rw [hil, Fin.succ_last, hm, hx0]

/-- **An endemic equilibrium exists exactly above the threshold.** With at least one class of
parasitized cells, the model has an equilibrium in the positive orthant exactly when
$\mathcal R_0 > 1$.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem exists_pos_equilibrium_iff [NeZero k] :
    (∃ x : Fin (k + 2) → ℝ, (∀ i, 0 < x i) ∧ p.field x = 0) ↔ 1 < p.reproductionNumber :=
  ⟨fun ⟨_, hpos, hx⟩ => p.one_lt_of_pos_equilibrium hpos hx,
    fun h => ⟨p.endemic, p.endemic_pos h, p.field_endemic h⟩⟩

/-- **Uniqueness of the endemic equilibrium.** With at least one class of parasitized cells, if
$\mathcal R_0 > 1$ the model has exactly one equilibrium in the positive orthant.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem existsUnique_pos_equilibrium [NeZero k] (h : 1 < p.reproductionNumber) :
    ∃! x : Fin (k + 2) → ℝ, (∀ i, 0 < x i) ∧ p.field x = 0 :=
  ⟨p.endemic, ⟨p.endemic_pos h, p.field_endemic h⟩, fun _ ⟨hpos, hx⟩ => p.eq_endemic hpos hx⟩

/-- **The threshold $\mathcal T_0$ exceeds one exactly above the threshold $\mathcal R_0 = 1$.** The
page's $\mathcal T_0 = x^*/\bar x$, with
$\bar x = \mu_m/(\beta[r\gamma_1\cdots\gamma_k/(\alpha_1\cdots\alpha_k) - u])$, satisfies
$\mathcal T_0 > 1$ exactly when $\mathcal R_0 > 1$. When the denominator
$\beta[r\gamma_1\cdots\gamma_k/(\alpha_1\cdots\alpha_k) - u]$ is not positive, $\bar x \le 0$
(with $x/0 = 0$ when it vanishes), so $\mathcal T_0 \le 0$ and the equivalence needs no further
hypothesis.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Definition 2.2)][iggidr2011global]
(not read; unverified). -/
theorem one_lt_reproductionNumber_iff :
    1 < p.reproductionNumber ↔
      1 < p.xstar / (p.μm / (p.β * (p.r * ((∏ j, p.γ j) / ∏ j, p.α j) - p.u))) := by
  have hβ := p.β_pos
  have hden : 0 < p.μm + p.u * p.β * p.xstar := by
    have := p.u_nonneg; have := p.xstar_pos; have := p.μm_pos; positivity
  change _ ↔ 1 < p.xstar / (p.μm / (p.β * (p.r * p.yield - p.u)))
  rw [reproductionNumber, show (∏ j, p.γ j) / ∏ j, p.α j = p.yield from rfl,
    div_mul_eq_mul_div, one_lt_div hden]
  constructor
  · intro h
    have hd : 0 < p.r * p.yield - p.u := by
      have hβx : 0 < p.β * p.xstar := mul_pos hβ p.xstar_pos
      nlinarith [p.μm_pos]
    rw [one_lt_div (div_pos p.μm_pos (mul_pos hβ hd)), div_lt_iff₀ (mul_pos hβ hd)]
    nlinarith
  · intro h
    have hd : 0 < p.r * p.yield - p.u := by
      by_contra hd
      push Not at hd
      have hx : p.μm / (p.β * (p.r * p.yield - p.u)) ≤ 0 :=
        div_nonpos_iff.2 (Or.inl ⟨p.μm_pos.le, mul_nonpos_of_nonneg_of_nonpos hβ.le hd⟩)
      have : p.xstar / (p.μm / (p.β * (p.r * p.yield - p.u))) ≤ 0 :=
        div_nonpos_iff.2 (Or.inl ⟨p.xstar_pos.le, hx⟩)
      linarith
    rw [one_lt_div (div_pos p.μm_pos (mul_pos hβ hd)), div_lt_iff₀ (mul_pos hβ hd)] at h
    nlinarith

/-- **The model with a gametocyte compartment.** The page's extension adds gametocytes
$y_{k+1}$, stored at index $k + 2$, produced from the last class of parasitized cells:
$\dot y_{k+1} = \rho\gamma_k y_k - \alpha_{k+1} y_{k+1}$, the other equations being those of the
model. The extension takes any reals $\rho$ and $\alpha_{k+1}$; the page takes them positive.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
noncomputable def fieldGametocyte [NeZero k] (ρ αg : ℝ) (x : Fin (k + 3) → ℝ) :
    Fin (k + 3) → ℝ :=
  Fin.snoc (p.field (Fin.init x))
    (ρ * p.γ ⟨k - 1, by have := NeZero.ne k; omega⟩ * x ⟨k, by omega⟩ -
      αg * x (Fin.last (k + 2)))

/-- **The gametocyte compartment does not feed back.** The first $k + 2$ components of the vector
field of the extended model are the vector field of the model at the first $k + 2$ coordinates.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem init_fieldGametocyte [NeZero k] (ρ αg : ℝ) (x : Fin (k + 3) → ℝ) :
    Fin.init (p.fieldGametocyte ρ αg x) = p.field (Fin.init x) := by
  simp [fieldGametocyte]

theorem fieldGametocyte_last [NeZero k] (ρ αg : ℝ) (x : Fin (k + 3) → ℝ) :
    p.fieldGametocyte ρ αg x (Fin.last (k + 2)) =
      ρ * p.γ ⟨k - 1, by have := NeZero.ne k; omega⟩ * x ⟨k, by omega⟩ -
        αg * x (Fin.last (k + 2)) := by
  simp [fieldGametocyte]

private theorem fieldGametocyte_eq_zero_iff [NeZero k] (ρ αg : ℝ) (x : Fin (k + 3) → ℝ) :
    p.fieldGametocyte ρ αg x = 0 ↔ p.field (Fin.init x) = 0 ∧
      ρ * p.γ ⟨k - 1, by have := NeZero.ne k; omega⟩ * x ⟨k, by omega⟩ =
        αg * x (Fin.last (k + 2)) := by
  constructor
  · intro h
    refine ⟨by rw [← p.init_fieldGametocyte ρ αg, h]; rfl, ?_⟩
    have := congrFun h (Fin.last (k + 2))
    rw [fieldGametocyte_last] at this
    simp only [Pi.zero_apply] at this
    linarith
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [fieldGametocyte_last]; simp only [Pi.zero_apply]; linarith
    · have := congrFun (p.init_fieldGametocyte ρ αg x) i
      simp only [Fin.init] at this
      rw [this, h1]; rfl

/-- **The extended model has an endemic equilibrium exactly above the threshold.** With at least
one class of parasitized cells and positive $\rho$ and $\alpha_{k+1}$, the model with a gametocyte
compartment has an equilibrium in the positive orthant exactly when $\mathcal R_0 > 1$.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem exists_pos_equilibrium_gametocyte_iff [NeZero k] {ρ αg : ℝ} (hρ : 0 < ρ)
    (hαg : 0 < αg) :
    (∃ x : Fin (k + 3) → ℝ, (∀ i, 0 < x i) ∧ p.fieldGametocyte ρ αg x = 0) ↔
      1 < p.reproductionNumber := by
  constructor
  · rintro ⟨x, hpos, hx⟩
    exact p.one_lt_of_pos_equilibrium (fun i => hpos _)
      ((p.fieldGametocyte_eq_zero_iff ρ αg x).1 hx).1
  · intro h
    refine ⟨Fin.snoc p.endemic (ρ * p.γ ⟨k - 1, by have := NeZero.ne k; omega⟩ *
      p.endemic ⟨k, by omega⟩ / αg), fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        have := p.endemic_pos h ⟨k, by omega⟩
        have := p.γ_pos ⟨k - 1, by have := NeZero.ne k; omega⟩
        positivity
      · simp only [Fin.snoc_castSucc]; exact p.endemic_pos h i
    · rw [fieldGametocyte_eq_zero_iff]
      refine ⟨by simpa using p.field_endemic h, ?_⟩
      have hk : (⟨k, by omega⟩ : Fin (k + 3)) = Fin.castSucc ⟨k, by omega⟩ := rfl
      rw [hk, Fin.snoc_castSucc, Fin.snoc_last]
      field_simp

/-- **Uniqueness of the endemic equilibrium of the extended model.** With at least one class of
parasitized cells, positive $\rho$ and $\alpha_{k+1}$, and $\mathcal R_0 > 1$, the model with a
gametocyte compartment has exactly one equilibrium in the positive orthant.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem existsUnique_pos_equilibrium_gametocyte [NeZero k] {ρ αg : ℝ} (hρ : 0 < ρ)
    (hαg : 0 < αg) (h : 1 < p.reproductionNumber) :
    ∃! x : Fin (k + 3) → ℝ, (∀ i, 0 < x i) ∧ p.fieldGametocyte ρ αg x = 0 := by
  obtain ⟨x, hpos, hx⟩ := (p.exists_pos_equilibrium_gametocyte_iff hρ hαg).2 h
  refine ⟨x, ⟨hpos, hx⟩, fun y ⟨hypos, hy⟩ => ?_⟩
  have hx' := (p.fieldGametocyte_eq_zero_iff ρ αg x).1 hx
  have hy' := (p.fieldGametocyte_eq_zero_iff ρ αg y).1 hy
  have hinit : Fin.init y = Fin.init x :=
    (p.eq_endemic (fun i => hypos _) hy'.1).trans (p.eq_endemic (fun i => hpos _) hx'.1).symm
  have hk : y ⟨k, by omega⟩ = x ⟨k, by omega⟩ := congrFun hinit ⟨k, by omega⟩
  have hlast : y (Fin.last (k + 2)) = x (Fin.last (k + 2)) := by
    have h1 := hy'.2; have h2 := hx'.2
    rw [hk] at h1
    have := mul_left_cancel₀ hαg.ne' (h1.symm.trans h2)
    exact this
  funext i
  refine Fin.lastCases hlast (fun i => ?_) i
  exact congrFun hinit i

/-- **The linearized infected subsystem of the extended model.** On the infected compartments of
the model followed by the gametocytes: the block lower-triangular matrix with $F - V$ on the
infected compartments of the model, the rate $\rho\gamma_k$ from the last class into the
gametocytes, and $-\alpha_{k+1}$ on the gametocytes. The linearized infected subsystem of the
extended model is introduced here.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
noncomputable def jacobianGametocyte [NeZero k] (ρ αg : ℝ) :
    Matrix (Fin (k + 1) ⊕ Unit) (Fin (k + 1) ⊕ Unit) ℝ :=
  fromBlocks (p.transmission - p.transition) 0
    (Matrix.of fun _ j => if (j : ℕ) = k - 1 then
      ρ * p.γ ⟨k - 1, by have := NeZero.ne k; omega⟩ else 0)
    ((-αg) • (1 : Matrix Unit Unit ℝ))

theorem jacobianGametocyte_mulVec [NeZero k] (ρ αg : ℝ) (x : Fin (k + 3) → ℝ)
    (hx : x 0 = p.xstar) :
    p.jacobianGametocyte ρ αg *ᵥ
        Sum.elim (fun i => x i.succ.castSucc) (fun _ => x (Fin.last (k + 2))) =
      Sum.elim (fun i => p.fieldGametocyte ρ αg x i.succ.castSucc)
        (fun _ => p.fieldGametocyte ρ αg x (Fin.last (k + 2))) := by
  rw [jacobianGametocyte, fromBlocks_mulVec]
  congr 1
  · funext i
    have h1 := congrFun (p.field_succ_eq_mulVec (Fin.init x) (by simpa [Fin.init] using hx)) i
    have h2 := congrFun (p.init_fieldGametocyte ρ αg x) i.succ
    simp only [Fin.init] at h1 h2
    simp only [Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    rw [Sum.elim_comp_inl, h2, h1]
  · funext u
    rw [fieldGametocyte_last]
    have hk := NeZero.ne k
    simp only [Pi.add_apply, mulVec, dotProduct, of_apply, ite_mul, zero_mul,
      Matrix.smul_apply, Matrix.one_apply, Finset.univ_unique, Finset.sum_singleton,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin (k + 1))]
    · have hidx : (Fin.succ (⟨k - 1, by omega⟩ : Fin (k + 1))).castSucc =
          (⟨k, by omega⟩ : Fin (k + 3)) := Fin.ext (by simp; omega)
      simp only [ite_true, hidx]
      simp
      ring
    · intro b _ hb
      have : ¬ (b : ℕ) = k - 1 := fun h => hb (Fin.ext h)
      simp [this]
    · simp

/-- **The extended model has the same threshold, stability half.** With at least one class of
parasitized cells and $\alpha_{k+1} > 0$, every eigenvalue of the linearized infected subsystem of
the extended model has negative real part exactly when $\mathcal R_0 < 1$.

It applies `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff`
and `Matrix.isHurwitz_smul_one`.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem jacobianGametocyte_isHurwitz_iff [NeZero k] (ρ : ℝ) {αg : ℝ} (hαg : 0 < αg) :
    (p.jacobianGametocyte ρ αg).IsHurwitz ↔ p.reproductionNumber < 1 := by
  rw [jacobianGametocyte,
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff,
    p.isHurwitz_iff, and_iff_left (Matrix.isHurwitz_smul_one (neg_neg_of_pos hαg))]

/-- **The extended model has the same threshold, instability half.** With at least one class of
parasitized cells and $\alpha_{k+1} > 0$, the linearized infected subsystem of the extended model
has an eigenvalue with positive real part exactly when $\mathcal R_0 > 1$.

It applies `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.mem_spectrum_fromBlocks_zero₁₂`
and `Matrix.isHurwitz_smul_one`.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem jacobianGametocyte_exists_re_pos_iff [NeZero k] (ρ : ℝ) {αg : ℝ} (hαg : 0 < αg) :
    (∃ μ ∈ spectrum ℂ ((p.jacobianGametocyte ρ αg).map (algebraMap ℝ ℂ)), 0 < μ.re) ↔
      1 < p.reproductionNumber := by
  rw [← p.exists_re_pos_iff]
  constructor
  · rintro ⟨μ, hμ, hre⟩
    rcases MathlibExt.Biology.Epidemiology.NextGenerationMatrix.mem_spectrum_fromBlocks_zero₁₂.1
      hμ with h | h
    · exact ⟨μ, h, hre⟩
    · exact absurd (Matrix.isHurwitz_smul_one (neg_neg_of_pos hαg) μ h) (not_lt.2 hre.le)
  · rintro ⟨μ, hμ, hre⟩
    exact ⟨μ, MathlibExt.Biology.Epidemiology.NextGenerationMatrix.mem_spectrum_fromBlocks_zero₁₂.2
      (Or.inl hμ), hre⟩

end Params

/-- **Lyapunov stability relative to a set of initial states.** Let $f$ be a map on a real normed
space $E$, $S \subseteq E$ and $P \in E$. A forward solution of $\dot x = f(x)$ is a function of
time with two-sided derivative $f(x(t))$ at every time $t \ge 0$. The point $P$ is Lyapunov
stable relative to $S$ when for every $\varepsilon > 0$ there is $r > 0$ such that every forward
solution starting in $S$ within $r$ of $P$ stays within $\varepsilon$ of $P$ at all times
$t \ge 0$; $P$ is unstable relative to $S$ when this fails.

With $S$ the whole space it is ordinary Lyapunov stability. The restriction to $S$ is made because
the page considers only states in the nonnegative orthant. As for Lyapunov stability, the
condition concerns forward solutions, which are defined on all of $[0, \infty)$, and says nothing
about solutions that blow up in finite time. Lyapunov stability relative to a set is introduced
here.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
def IsLyapunovStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E)
    (S : Set E) (P : E) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ S → ‖x 0 - P‖ < r →
    ∀ t, 0 ≤ t → ‖x t - P‖ < ε

theorem isLyapunovStableOn_univ_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (P : E) :
    IsLyapunovStableOn f univ P ↔ MathlibExt.Analysis.ODE.IsLyapunovStable f P := by
  simp [IsLyapunovStableOn, MathlibExt.Analysis.ODE.IsLyapunovStable]

/-- **Global asymptotic stability on a set of initial states.** Let $f$ be a map on a real normed
space $E$, $S \subseteq E$ and $P \in E$. An equilibrium $P$ of $\dot x = f(x)$ is globally
asymptotically stable on $S$ when it is Lyapunov stable relative to $S$ and every forward
solution starting in $S$ converges to $P$. For the states of the model
the distances are in the supremum norm. This formalization of the page's notion is introduced
here.

Source: as defined on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
def IsGloballyAsymptoticallyStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : Set E) (P : E) : Prop :=
  IsLyapunovStableOn f S P ∧ ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ S → Tendsto x atTop (𝓝 P)

theorem IsGloballyAsymptoticallyStableOn.isLyapunovStable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {S : Set E} {P : E}
    (h : IsGloballyAsymptoticallyStableOn f S P) (hS : S ∈ 𝓝 P) :
    MathlibExt.Analysis.ODE.IsLyapunovStable f P := by
  intro ε hε
  obtain ⟨r, hr, hstab⟩ := h.1 ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨min r δ, lt_min hr hδ, fun x hx hx0 t ht =>
    hstab x hx (hball ?_) (hx0.trans_le (min_le_left _ _)) t ht⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hx0.trans_le (min_le_right _ _)

/-- **Global stability of the disease-free equilibrium forces $\mathcal R_0 \le 1$.** With at least
one class of parasitized cells, if the disease-free equilibrium $(x^*, 0, \dots, 0)$ is globally
asymptotically stable on the nonnegative orthant $\mathbb R_+^{k+2}$, then $\mathcal R_0 \le 1$:
for $\mathcal R_0 > 1$ the endemic equilibrium is a solution in the orthant that does not converge
to it. This is the direction from stability to the threshold of the page's characterization.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem Params.reproductionNumber_le_one_of_isGloballyAsymptoticallyStableOn {k : ℕ} [NeZero k]
    (p : Params k) (h : IsGloballyAsymptoticallyStableOn p.field {x | ∀ i, 0 ≤ x i} p.dfe) :
    p.reproductionNumber ≤ 1 := by
  by_contra hR
  push Not at hR
  obtain ⟨E, hpos, hE⟩ := p.exists_pos_equilibrium_iff.2 hR
  have hsol : IsForwardSolution p.field (fun _ => E) := fun t _ => by
    rw [hE]; exact hasDerivAt_const t E
  have hEq : E = p.dfe := tendsto_nhds_unique tendsto_const_nhds
    (h.2 (fun _ => E) hsol (fun i => (hpos i).le))
  have hl := hpos (Fin.last (k + 1))
  rw [hEq, ← Fin.succ_last] at hl
  simp [Params.dfe] at hl

/-- **With gametocytes, global stability of the disease-free equilibrium forces
$\mathcal R_0 \le 1$.** With at least one class of parasitized cells and positive $\rho$ and
$\alpha_{k+1}$, if the disease-free equilibrium $(x^*, 0, \dots, 0)$ of the model with a gametocyte
compartment is globally asymptotically stable on the nonnegative orthant $\mathbb R_+^{k+3}$, then
$\mathcal R_0 \le 1$, as for the model without gametocytes.

Source: Derived here from the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem Params.reproductionNumber_le_one_of_isGloballyAsymptoticallyStableOn_gametocyte {k : ℕ}
    [NeZero k] (p : Params k) {ρ αg : ℝ} (hρ : 0 < ρ) (hαg : 0 < αg)
    (h : IsGloballyAsymptoticallyStableOn (p.fieldGametocyte ρ αg) {x | ∀ i, 0 ≤ x i}
      (Fin.snoc p.dfe 0)) :
    p.reproductionNumber ≤ 1 := by
  by_contra hR
  push Not at hR
  obtain ⟨E, hpos, hE⟩ := (p.exists_pos_equilibrium_gametocyte_iff hρ hαg).2 hR
  have hsol : IsForwardSolution (p.fieldGametocyte ρ αg) (fun _ => E) := fun t _ => by
    rw [hE]; exact hasDerivAt_const t E
  have hEq : E = Fin.snoc p.dfe 0 := tendsto_nhds_unique tendsto_const_nhds
    (h.2 (fun _ => E) hsol (fun i => (hpos i).le))
  have hl := hpos (Fin.last (k + 2))
  rw [hEq] at hl
  simp at hl

end Domains.Biology.Epidemiology.MalariaIntrahost
