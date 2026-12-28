/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reaction–diffusion on a growing domain

The model uses material coordinates throughout. The spatial operator is the coordinate
formula for the Laplace–Beltrami operator, with the divergence-of-gradient sign.
The results concern local mass balance and the reconstruction of a growing interval,
not existence of solutions of the coupled equations.
-/

public section

noncomputable section

namespace Biology.GrowingDomain

open Set MeasureTheory
open scoped ContDiff Topology Matrix

local notation "V" n:max => (Fin n → ℝ)

variable {n m : ℕ}

/-- For a deformation $x$ of $n$-dimensional space, the material metric at $X$ is the
Gram matrix of the columns of the derivative of $x$ at $X$. The derivative is taken to be
zero where it does not exist. -/
def metric (x : V n → V n) (X : V n) : Matrix (Fin n) (Fin n) ℝ :=
  let J := fderiv ℝ x X
  fun i j => J (Pi.single i 1) ⬝ᵥ J (Pi.single j 1)

/-- The local volume factor of a deformation $x$ at $X$ is the square root of the absolute
determinant of its material metric. It vanishes at singular or nondifferentiable points. -/
def density (x : V n → V n) (X : V n) : ℝ :=
  Real.sqrt |(metric x X).det|

/-- For a deformation $x$ and a scalar field $v$ in material coordinates, put $G=(Dx)^T Dx$,
$H=G^{-1}$ and $μ=\sqrt{|\det G|}$. The coordinate Laplace–Beltrami operator at $X$ is
$μ^{-1}\sum_{i,j}\partial_i(μ H^{ij}\partial_j v)$. Undefined derivatives, inverses of
singular matrices and division by zero give zero. -/
def laplacian (x : V n → V n) (v : V n → ℝ) (X : V n) : ℝ :=
  (density x X)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
    fderiv ℝ (fun Y => density x Y * (metric x Y)⁻¹ i j * fderiv ℝ v Y (Pi.single j 1))
      X (Pi.single i 1)

/-- A classical material-coordinate model for $m>0$ concentrations on a compact nonempty
reference region $A$ in dimension $n>0$, over $[0,T]$ with $T>0$. The deformation $x$ starts
at the identity, is injective on $A$ and has positive volume factor $μ$ initially equal to one.
The moving region is $x(t,A)$. Spatial fields have twice continuously differentiable extensions
at the points of $A$. Positions are differentiable in time, with endpoint derivatives taken
using extensions. The growth rate along each trajectory is integrable from zero to each time.

The logarithmic rate of $μ$ is $S(t,u)$, including prescribed growth when $S$ ignores $u$.
In the interior, component $k$ has diffusion $D_k$ times the coordinate Laplace–Beltrami
operator, dilution $-u_k S(t,u)$ and reaction $f_k(u)$. At each boundary point a smooth local
defining function with nonzero differential describes $A$ by a sublevel set. Its differential
annihilates each diffusive flux in material coordinates.

In dimension one the reference interval is $[0,L]$ with $L>0$, the left endpoint stays fixed
and the spatial derivative of position is $μ$. In higher dimensions the velocity is the
pushforward of the metric gradient of a potential with Laplacian $S(t,u)$ in the interior
and zero trace on the entire boundary.

Source: [A. L. Krause, E. A. Gaffney and B. J. Walker, *Concentration-Dependent Domain
Evolution in Reaction–Diffusion Systems* (§2, Eqs. (1)–(15))][krause2023domain]
(not read; unverified). -/
def IsSolution [NeZero n] (A : Set (V n)) (T : ℝ) (D : V m) (f : V m → V m)
    (S : ℝ → V m → ℝ) (x : ℝ → V n → V n) (u : ℝ → V n → V m) : Prop :=
  let μ := fun t => density (x t)
  let rate := fun t X => S t (u t X)
  let grad := fun (t : ℝ) (v : V n → ℝ) (X : V n) =>
    (metric (x t) X)⁻¹ *ᵥ (fun j => fderiv ℝ v X (Pi.single j 1))
  0 < m ∧ 0 < T ∧ IsCompact A ∧ A.Nonempty ∧
  (∀ X ∈ A, x 0 X = X ∧ μ 0 X = 1) ∧
  (∀ t ∈ Icc 0 T, InjOn (x t) A ∧ ∀ X ∈ A,
    ContDiffAt ℝ 2 (x t) X ∧ ContDiffAt ℝ 2 (u t) X ∧ 0 < μ t X ∧
    DifferentiableAt ℝ (fun s => x s X) t ∧
    HasDerivAt (fun s => Real.log (μ s X)) (rate t X) t ∧
    IntervalIntegrable (fun s => rate s X) volume 0 t ∧
    (X ∈ interior A → ∀ k, HasDerivAt (fun s => u s X k)
      (D k * laplacian (x t) (fun Y => u t Y k) X - u t X k * rate t X + f (u t X) k) t) ∧
    (X ∈ frontier A → ∃ ρ : V n → ℝ, ContDiffAt ℝ ∞ ρ X ∧ ρ X = 0 ∧ fderiv ℝ ρ X ≠ 0 ∧
      (∀ᶠ Y in 𝓝 X, Y ∈ A ↔ ρ Y ≤ 0) ∧
      ∀ k, D k * fderiv ℝ ρ X (grad t (fun Y => u t Y k) X) = 0)) ∧
  if n = 1 then
    ∃ L : ℝ, 0 < L ∧ A = (fun y : ℝ => fun _ : Fin n => y) '' Icc 0 L ∧
      ∀ t ∈ Icc 0 T, x t 0 = 0 ∧ ∀ y ∈ Icc 0 L,
        HasDerivAt (fun z => x t (fun _ => z) 0) (μ t (fun _ => y)) y
  else
    ∃ φ : ℝ → V n → ℝ, ∀ t ∈ Icc 0 T, ∀ X ∈ A, ContDiffAt ℝ 2 (φ t) X ∧
      (X ∈ interior A → laplacian (x t) (φ t) X = rate t X) ∧
      (X ∈ frontier A → φ t X = 0) ∧
      HasDerivAt (fun s => x s X) (fderiv ℝ (x t) X (grad t (φ t) X)) t

/-- At one material point let the volume factor $μ$ and a concentration $u$ be differentiable
at time $t$, with $μ(t)>0$. For any net diffusion and reaction rate $r$, local mass balance
$(μu)'=μr$ at $t$ is equivalent to $u'=r-u(\log μ)'$ there. -/
theorem massBalance_iff {μ u : ℝ → ℝ} {t : ℝ} (hμ : DifferentiableAt ℝ μ t)
    (hu : DifferentiableAt ℝ u t) (hp : 0 < μ t) (r : ℝ) :
    HasDerivAt (fun s => μ s * u s) (μ t * r) t ↔
      HasDerivAt u (r - u t * deriv (fun s => Real.log (μ s)) t) t := by
  have hprod := hμ.hasDerivAt.mul hu.hasDerivAt
  rw [(hμ.hasDerivAt.log hp.ne').deriv]
  constructor
  · intro h
    apply hu.hasDerivAt.congr_deriv
    have e := hprod.unique h
    field_simp
    linear_combination e
  · intro h
    apply hprod.congr_deriv
    rw [h.deriv]
    field_simp
    ring

/-- If a volume factor $μ$ starts at one and has logarithmic derivative $s$ throughout the
interval between zero and $t$, with $s$ integrable there and $μ(t)>0$, then
$μ(t)=\exp(\int_0^t s(r)\,dr)$. -/
theorem density_eq_exp_integral {μ s : ℝ → ℝ} {t : ℝ} (h₀ : μ 0 = 1) (hp : 0 < μ t)
    (h : ∀ r ∈ uIcc 0 t, HasDerivAt (fun a => Real.log (μ a)) (s r) r)
    (hi : IntervalIntegrable s volume 0 t) :
    μ t = Real.exp (∫ r in (0 : ℝ)..t, s r) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi, h₀, Real.log_one, sub_zero,
    Real.exp_log hp]

/-- In one dimension and for any deformation $x$ and scalar field $v$, the material
Laplace–Beltrami formula is $μ^{-1}\partial_X(μ^{-1}\partial_X v)$, with $μ$ the volume
factor. Division by zero and undefined derivatives are interpreted as zero. -/
theorem laplacian_one (x : V 1 → V 1) (v : V 1 → ℝ) (X : V 1) :
    laplacian x v X = (density x X)⁻¹ * fderiv ℝ
      (fun Y => (density x Y)⁻¹ * fderiv ℝ v Y (Pi.single 0 1)) X (Pi.single 0 1) := by
  have coeff (Y : V 1) : density x Y * (metric x Y)⁻¹ 0 0 = (density x Y)⁻¹ := by
    have sq : density x Y ^ 2 = metric x Y 0 0 := by
      rw [density, Real.sq_sqrt (abs_nonneg _), Matrix.det_fin_one, abs_of_nonneg]
      simp only [metric, dotProduct, Fin.sum_univ_one]
      exact mul_self_nonneg _
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv, ← sq]
    by_cases h : density x Y = 0
    · simp [h]
    · field_simp
  simp only [laplacian, Fin.sum_univ_one, coeff]

/-- On $[0,L]$ with $L≥0$, fix a time $t$ and a position map $p$ anchored at zero whose
spatial derivative is the positive stretch $μ(t,·)$, integrable on the interval. At each label
$y$ the stretch starts at one and its logarithmic derivative is the integrable rate $s(·,y)$
between zero and $t$. Then the current interval is $[0,p(L)]$ and each $p(X)$ is the integral
from zero to $X$ of $\exp(\int_0^t s(r,y)\,dr)$. -/
private theorem interval_motion {L t : ℝ} {p : ℝ → ℝ} {μ s : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (h₀ : p 0 = 0) (hi : IntervalIntegrable (μ t) volume 0 L)
    (hp : ∀ y ∈ Icc 0 L, HasDerivAt p (μ t y) y)
    (hμ : ∀ y ∈ Icc 0 L, 0 < μ t y ∧ μ 0 y = 1 ∧
      (∀ r ∈ uIcc 0 t, HasDerivAt (fun a => Real.log (μ a y)) (s r y) r) ∧
      IntervalIntegrable (fun r => s r y) volume 0 t) :
    p '' Icc 0 L = Icc 0 (p L) ∧ ∀ X ∈ Icc 0 L,
      p X = ∫ y in (0 : ℝ)..X, Real.exp (∫ r in (0 : ℝ)..t, s r y) := by
  constructor
  · have hc := HasDerivAt.continuousOn hp
    have hm : StrictMonoOn p (Icc 0 L) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      intro y hy
      have hy' := interior_subset hy
      rw [(hp y hy').deriv]
      exact (hμ y hy').1
    rw [hc.image_Icc_of_monotoneOn hL hm.monotoneOn, h₀]
  · intro X hX
    have hsub : uIcc 0 X ⊆ Icc 0 L := by
      rw [uIcc_of_le hX.1]
      exact Icc_subset_Icc_right hX.2
    have hint := hi.mono_set (show uIcc 0 X ⊆ uIcc 0 L by rwa [uIcc_of_le hL])
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hp y (hsub hy)) hint
    rw [h₀, sub_zero] at e
    rw [← e]
    apply intervalIntegral.integral_congr
    intro y hy
    obtain ⟨hpos, hinit, hd, hs⟩ := hμ y (hsub hy)
    exact density_eq_exp_integral (μ := fun a => μ a y) hinit hpos hd hs

/-- For a one-dimensional solution of the growing-domain model with $m>0$ species, the
reference interval has some length $L>0$. At each time $t$ in the solution interval $[0,T]$,
the image of $[0,L]$ is $[0,x(t,L)]$ and every label $X$ lies at position
$\int_0^X \exp(\int_0^t S(r,u(r,y))\,dr)\,dy$. -/
theorem IsSolution.interval {A : Set (V 1)} {T : ℝ} {D : V m} {f : V m → V m}
    {S : ℝ → V m → ℝ} {x : ℝ → V 1 → V 1} {u : ℝ → V 1 → V m}
    (h : IsSolution A T D f S x u) :
    ∃ L : ℝ, 0 < L ∧ A = (fun y : ℝ => fun _ : Fin 1 => y) '' Icc 0 L ∧
      ∀ t ∈ Icc 0 T, (fun y => x t (fun _ => y) 0) '' Icc 0 L = Icc 0 (x t (fun _ => L) 0) ∧
        ∀ X ∈ Icc 0 L, x t (fun _ => X) 0 =
          ∫ y in (0 : ℝ)..X, Real.exp (∫ r in (0 : ℝ)..t, S r (u r (fun _ => y))) := by
  obtain ⟨_, _, _, _, hinit, hfield, hline⟩ := h
  rw [ite_eq_left rfl] at hline
  obtain ⟨L, hL, hA, hline⟩ := hline
  refine ⟨L, hL, hA, fun t ht => ?_⟩
  let label : ℝ → V 1 := fun y _ => y
  have mem (y : ℝ) (hy : y ∈ Icc 0 L) : label y ∈ A := hA.symm ▸ mem_image_of_mem _ hy
  obtain ⟨hz, hd⟩ := hline t ht
  apply interval_motion (μ := fun r y => density (x r) (label y))
    (s := fun r y => S r (u r (label y))) hL.le (congrFun hz 0) _ hd
  · intro y hy
    have hY := mem y hy
    obtain ⟨_, _, hp, _, _, hi, _⟩ := (hfield t ht).2 _ hY
    refine ⟨hp, (hinit _ hY).2, fun r hr => ?_, hi⟩
    rw [uIcc_of_le ht.1] at hr
    exact ((hfield r ⟨hr.1, hr.2.trans ht.2⟩).2 _ hY).2.2.2.2.1
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    have hc : ContinuousOn (deriv (fun y => x t (label y) 0)) (Icc 0 L) := by
      intro y hy
      have hx := ((hfield t ht).2 _ (mem y hy)).1
      have hp : ContDiffAt ℝ 2 (fun z => x t (label z) 0) y :=
        (contDiffAt_pi.mp hx 0).comp y (contDiffAt_pi.mpr fun _ => contDiffAt_id)
      exact ((hp.continuousAt_fderiv (by decide)).clm_apply continuousAt_const).continuousWithinAt
    exact hc.congr fun y hy => (hd y hy).deriv.symm

end Biology.GrowingDomain
