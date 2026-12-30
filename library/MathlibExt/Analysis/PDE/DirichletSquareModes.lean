/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Indicator

/-!
# Dirichlet sine modes of the square

On the open square $(0,\pi)^2$, the sine modes $u_{pq}(x, y) = \sin(px)\sin(qy)$ are Dirichlet
eigenfunctions of $-\Delta$ with eigenvalue $p^2 + q^2$. This file defines the open square, the
classical Dirichlet eigenspace of an open subset of $\mathbb{R}^n$ and the sine modes, proves that
each sine mode lies in the eigenspace for $p^2 + q^2$, and proves the arithmetic and linear
algebra behind the level $50$: the ordered pairs of positive integers with $p^2 + q^2 = 50$ are
$(1,7)$, $(7,1)$ and $(5,5)$, every $n < 50$ has at most two such pairs, and the three modes
$u_{17}$, $u_{71}$, $u_{55}$ are linearly independent, so the eigenspace for $50$ has dimension at
least three.

## Main definitions

* `DirichletLaplacian.openSquare`: the open square $(0,\pi)^2$ in the Euclidean plane.
* `DirichletLaplacian.eigenspace`: the classical Dirichlet eigenspace of an open set for a real
  number, as a submodule of the functions on $\mathbb{R}^n$.
* `DirichletLaplacian.squareMode`: the sine mode $u_{pq}$ of the square, extended by zero.

## Main results

* `DirichletLaplacian.squareMode_mem_eigenspace`: $u_{pq}$ lies in the eigenspace for
  $p^2 + q^2$.
* `DirichletLaplacian.linearIndependent_squareMode_fifty` and
  `DirichletLaplacian.three_le_rank_eigenspace_fifty`: the modes $u_{17}$, $u_{71}$, $u_{55}$ are
  linearly independent, and the eigenspace for $50$ has dimension at least three.
* `DirichletLaplacian.setOf_sq_add_sq_eq_fifty` and
  `DirichletLaplacian.ncard_setOf_sq_add_sq_le_two`: the ordered representations of $50$ as a sum
  of two positive squares, and at most two representations below $50$.

## Implementation notes

* The eigenspace uses the Laplacian `Manifold.laplacian` of the model space, the sum of the
  second derivatives in the directions of an orthonormal basis, with the positive operator
  $-\Delta$. Eigenfunctions are functions on all of $\mathbb{R}^n$ that vanish outside $\Omega$
  and are continuous: this says that they are continuous on the closure of $\Omega$ with zero
  boundary values, and it makes the eigenspace a space of functions determined by their values
  on $\Omega$.
* For computations the Laplacian is converted, at points where the function is twice
  continuously differentiable, to Mathlib's Laplacian `Δ` by
  `Manifold.laplacian_vectorSpace_eq_laplacian`.

## References

* [V. Ivrii, *Partial Differential Equations* (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open Laplacian TopologicalSpace
open scoped Manifold ContDiff

namespace DirichletLaplacian

/-- **Open square $(0,\pi)^2$.** The open square $(0,\pi)^2$ is the open subset of the Euclidean
plane $\mathbb{R}^2$ of the points $(x, y)$ with $0 < x < \pi$ and $0 < y < \pi$. -/
def openSquare : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 ∈ Set.Ioo 0 Real.pi ∧ x 1 ∈ Set.Ioo 0 Real.pi}
  is_open' :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- **Classical Dirichlet eigenspace of an open set.** Let $\Omega \subseteq \mathbb{R}^n$ be open
and let $\mu \in \mathbb{R}$. The classical Dirichlet eigenspace of $\Omega$ for $\mu$ is the real
vector space of the functions $u : \mathbb{R}^n \to \mathbb{R}$ such that $u$ is continuous on
$\mathbb{R}^n$, $u(x) = 0$ for every $x \notin \Omega$, $u$ is twice continuously differentiable on
$\Omega$, and $-\Delta u(x) = \mu \, u(x)$ for every $x \in \Omega$, where $\Delta u(x)$ is the
Laplacian of $u$ at $x$, the sum of the second derivatives of $u$ at $x$ in the directions of an
orthonormal basis.

These are the classical solutions of the Dirichlet eigenvalue problem for $-\Delta$ on $\Omega$ with
eigenvalue $\mu$, extended by zero outside $\Omega$: continuity together with vanishing outside
$\Omega$ says that $u$ is continuous on the closure of $\Omega$ with zero boundary values. -/
noncomputable def eigenspace {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (μ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {u | Continuous u ∧ (∀ x ∉ Ω, u x = 0) ∧ ContDiffOn ℝ 2 u Ω ∧
    ∀ x ∈ Ω, -Manifold.laplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x = μ * u x}
  zero_mem' := by
    refine ⟨continuous_const, fun _ _ => rfl, contDiffOn_const, fun x _ => ?_⟩
    have h0 : ContDiffAt ℝ 2 (0 : EuclideanSpace ℝ (Fin n) → ℝ) x := contDiffAt_const
    rw [Manifold.laplacian_vectorSpace_eq_laplacian _ x
      ((h0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
    change -Δ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x = μ * 0
    simp
  add_mem' := by
    rintro u v ⟨hu, hu0, hud, hue⟩ ⟨hv, hv0, hvd, hve⟩
    refine ⟨hu.add hv, fun x hx => by simp [hu0 x hx, hv0 x hx], hud.add hvd, fun x hx => ?_⟩
    have hux : ContDiffAt ℝ 2 u x := hud.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hvx : ContDiffAt ℝ 2 v x := hvd.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hL : ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffAt ℝ 2 w x →
        Manifold.laplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) w x = Δ w x := fun hw =>
      Manifold.laplacian_vectorSpace_eq_laplacian _ x
        ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have h1 := hue x hx
    have h2 := hve x hx
    rw [hL hux] at h1
    rw [hL hvx] at h2
    rw [hL (w := u + v) (hux.add hvx), hux.laplacian_add hvx]
    simp only [Pi.add_apply]
    linarith
  smul_mem' := by
    rintro c u ⟨hu, hu0, hud, hue⟩
    refine ⟨hu.const_smul c, fun x hx => by simp [hu0 x hx], hud.const_smul c, fun x hx => ?_⟩
    have hux : ContDiffAt ℝ 2 u x := hud.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hL : ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffAt ℝ 2 w x →
        Manifold.laplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) w x = Δ w x := fun hw =>
      Manifold.laplacian_vectorSpace_eq_laplacian _ x
        ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have h1 := hue x hx
    rw [hL hux] at h1
    rw [hL (w := c • u) (hux.const_smul c), InnerProductSpace.laplacian_smul c hux]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * h1

/-- **Sine modes of the square.** For natural numbers $p$ and $q$, the sine mode $u_{pq}$ of the
open square $(0,\pi)^2$ is the function on $\mathbb{R}^2$ with $u_{pq}(x, y) = \sin(px)\sin(qy)$
for $(x, y)$ in the open square and $u_{pq}(x, y) = 0$ otherwise.

Source: [V. Ivrii, *Partial Differential Equations* (§13.3.2, Example 13.3.1, (13.3.1),
p. 373) (not read; unverified)][ivrii2021pde]. -/
noncomputable def squareMode (p q : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (openSquare : Set (EuclideanSpace ℝ (Fin 2))).indicator
    fun x => Real.sin (p * x 0) * Real.sin (q * x 1)

-- The Laplacian of the product `sin (p x) sin (q y)` on the whole plane.
private theorem laplacian_sin_mul_sin (p q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) => Real.sin (p * y 0) * Real.sin (q * y 1)) x =
      -(p ^ 2 + q ^ 2) * (Real.sin (p * x 0) * Real.sin (q * x 1)) := by
  have hsin : ∀ (a : ℝ) (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => Real.sin (a * z i))
        ((a * Real.cos (a * y i)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := fun a i y => by
    simpa [smul_smul, mul_comm] using
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        (x := y)).const_mul a).sin
  have hcos : ∀ (a : ℝ) (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => Real.cos (a * z i))
        ((-(a * Real.sin (a * y i))) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := fun a i y => by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => a * z i)
        (a • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
      simpa using ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        (x := y)).const_mul a
    convert h1.cos using 1
    rw [smul_smul]
    ring_nf
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  set A : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => Real.sin (p * y 0) * (q * Real.cos (q * y 1))
  set B : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => Real.sin (q * y 1) * (p * Real.cos (p * y 0))
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
      Real.sin (p * y 0) * Real.sin (q * y 1)) = (fun y => A y • P1) + (fun y => B y • P0) := by
    funext y
    have h := (hsin p 0 y).mul (hsin q 1 y)
    simp only [smul_smul] at h
    exact h.fderiv
  have hA : HasFDerivAt A ((Real.sin (p * x 0) • ((q • (-(q * Real.sin (q * x 1))) • P1))) +
      (q * Real.cos (q * x 1)) • ((p * Real.cos (p * x 0)) • P0)) x :=
    (hsin p 0 x).mul ((hcos q 1 x).const_mul q)
  have hB : HasFDerivAt B ((Real.sin (q * x 1) • ((p • (-(p * Real.sin (p * x 0))) • P0))) +
      (p * Real.cos (p * x 0)) • ((q * Real.cos (q * x 1)) • P1)) x :=
    (hsin q 1 x).mul ((hcos p 0 x).const_mul p)
  have h2 := (hA.smul_const P1).add (hB.smul_const P0)
  rw [← hfd] at h2
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, h2.fderiv, Fin.sum_univ_two]
  simp [P0, P1, EuclideanSpace.basisFun_apply]
  ring

-- A coordinate in `[0, π]` outside `(0, π)` is `0` or `π`, where `sin (p t)` vanishes.
private theorem sin_natCast_mul_eq_zero {p : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi)
    (ht' : t ∉ Set.Ioo 0 Real.pi) : Real.sin (p * t) = 0 := by
  have h : t = 0 ∨ t = Real.pi := by
    by_contra h
    push Not at h
    exact ht' ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2⟩
  rcases h with rfl | rfl
  · simp
  · exact Real.sin_nat_mul_pi p

/-- **Sine modes are Dirichlet eigenfunctions of the square.** For natural numbers $p$ and $q$,
the sine mode $u_{pq}$, equal to $\sin(px)\sin(qy)$ on the open square $(0,\pi)^2$ and to $0$
outside it, lies in the Dirichlet eigenspace of $(0,\pi)^2$ for $p^2 + q^2$: it is continuous on
$\mathbb{R}^2$, twice continuously differentiable on the square, and satisfies
$-\Delta u_{pq} = (p^2 + q^2) u_{pq}$ there. For $p = 0$ or $q = 0$ the mode is the zero function.

Source: derived here. -/
theorem squareMode_mem_eigenspace (p q : ℕ) :
    squareMode p q ∈ eigenspace openSquare ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  have hsmooth : ContDiff ℝ ⊤
      (fun y : EuclideanSpace ℝ (Fin 2) => Real.sin (p * y 0) * Real.sin (q * y 1)) := by
    fun_prop
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc 0 Real.pi ∧ x 1 ∈ Set.Icc 0 Real.pi} :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hcl : closure (openSquare : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x | x 0 ∈ Set.Icc 0 Real.pi ∧ x 1 ∈ Set.Icc 0 Real.pi} :=
    closure_minimal (fun x hx => ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩)
      hclosed
  refine ⟨?_, fun x hx => Set.indicator_of_notMem hx _, ?_, fun x hx => ?_⟩
  · refine continuous_indicator (fun a ha => ?_) hsmooth.continuous.continuousOn
    rw [openSquare.isOpen.frontier_eq] at ha
    obtain ⟨h0, h1⟩ := hcl ha.1
    have hn : ¬ (a 0 ∈ Set.Ioo 0 Real.pi ∧ a 1 ∈ Set.Ioo 0 Real.pi) := ha.2
    by_cases ha0 : a 0 ∈ Set.Ioo 0 Real.pi
    · simp [sin_natCast_mul_eq_zero h1 fun h => hn ⟨ha0, h⟩]
    · simp [sin_natCast_mul_eq_zero h0 ha0]
  · refine (hsmooth.of_le le_top).contDiffOn.congr fun y hy => ?_
    exact Set.indicator_of_mem hy _
  · have heq : squareMode p q =ᶠ[nhds x]
        fun y : EuclideanSpace ℝ (Fin 2) => Real.sin (p * y 0) * Real.sin (q * y 1) :=
      Filter.eventuallyEq_of_mem (openSquare.isOpen.mem_nhds hx)
        fun y hy => Set.indicator_of_mem hy _
    have hcd : ContDiffAt ℝ 2 (squareMode p q) x :=
      (hsmooth.contDiffAt.of_le le_top).congr_of_eventuallyEq heq
    rw [Manifold.laplacian_vectorSpace_eq_laplacian _ x
        ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)),
      (InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds, laplacian_sin_mul_sin,
      heq.eq_of_nhds]
    ring

/-- **Three linearly independent sine modes for $50$.** The sine modes $u_{17}$, $u_{71}$ and
$u_{55}$ of the open square $(0,\pi)^2$, where $u_{pq}$ equals $\sin(px)\sin(qy)$ on the square and
$0$ outside it, are linearly independent over $\mathbb{R}$.

Source: derived here. -/
theorem linearIndependent_squareMode_fifty :
    LinearIndependent ℝ ![squareMode 1 7, squareMode 7 1, squareMode 5 5] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have s7 : Real.sin (7 * (Real.pi / 2)) = -1 := by
    rw [show 7 * (Real.pi / 2) = Real.pi / 2 + Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have s5 : Real.sin (5 * (Real.pi / 2)) = 1 := by
    rw [show 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_two]
  have t7 : Real.sin (7 * (Real.pi / 3)) = √3 / 2 := by
    rw [show 7 * (Real.pi / 3) = Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_three]
  have t5 : Real.sin (5 * (Real.pi / 3)) = -(√3 / 2) := by
    rw [show 5 * (Real.pi / 3) = -(Real.pi / 3) + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_neg, Real.sin_pi_div_three]
  have hmem : ∀ a b : ℝ, a ∈ Set.Ioo 0 Real.pi → b ∈ Set.Ioo 0 Real.pi →
      (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ openSquare :=
    fun a b ha hb => ⟨by simpa using ha, by simpa using hb⟩
  have h2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h3 : Real.pi / 3 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hg
  have hA := congrFun hg !₂[Real.pi / 2, Real.pi / 2]
  have hB := congrFun hg !₂[Real.pi / 3, Real.pi / 2]
  have hC := congrFun hg !₂[Real.pi / 2, Real.pi / 3]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, squareMode,
    Set.indicator_of_mem (hmem _ _ h2 h2), Set.indicator_of_mem (hmem _ _ h3 h2),
    Set.indicator_of_mem (hmem _ _ h2 h3)] at hA hB hC
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul, Nat.cast_ofNat, s7,
    s5, t7, t5, Real.sin_pi_div_two, Real.sin_pi_div_three] at hA hB hC
  have hs : (0 : ℝ) < √3 / 2 := by positivity
  have e1 := (mul_eq_zero.1 (show √3 / 2 * (-g 0 + g 1 - g 2) = 0 by
    linear_combination hB)).resolve_left hs.ne'
  have e2 := (mul_eq_zero.1 (show √3 / 2 * (g 0 - g 1 - g 2) = 0 by
    linear_combination hC)).resolve_left hs.ne'
  intro i
  fin_cases i <;> simp <;> linarith

/-- **The Dirichlet eigenspace of the square for $50$ has dimension at least three.** The Dirichlet
eigenspace of the open square $(0,\pi)^2$ for $50$, the space of the functions $u$ on
$\mathbb{R}^2$ that are continuous, vanish outside the square, are twice continuously
differentiable on it and satisfy $-\Delta u = 50 u$ there, has dimension at least $3$ (as a
cardinal). It contains the linearly independent sine modes $u_{17}$, $u_{71}$ and $u_{55}$, where
$u_{pq}$ equals $\sin(px)\sin(qy)$ on the square and $0$ outside it, since
$1^2 + 7^2 = 5^2 + 5^2 = 50$.

Source: derived here. -/
theorem three_le_rank_eigenspace_fifty : 3 ≤ Module.rank ℝ (eigenspace openSquare 50) := by
  have hmem : ∀ i, ![squareMode 1 7, squareMode 7 1, squareMode 5 5] i ∈
      eigenspace openSquare 50 := by
    intro i
    fin_cases i
    · have h := squareMode_mem_eigenspace 1 7
      norm_num at h
      exact h
    · have h := squareMode_mem_eigenspace 7 1
      norm_num at h
      exact h
    · have h := squareMode_mem_eigenspace 5 5
      norm_num at h
      exact h
  have hli : LinearIndependent ℝ fun i => (⟨_, hmem i⟩ : eigenspace openSquare 50) :=
    LinearIndependent.of_comp (eigenspace openSquare 50).subtype
      linearIndependent_squareMode_fifty
  simpa using hli.cardinal_le_rank

/-- **The ordered representations of $50$ as a sum of two positive squares.** The ordered pairs
$(p, q)$ of positive integers with $p^2 + q^2 = 50$ are exactly $(1, 7)$, $(7, 1)$ and $(5, 5)$.

Source: derived here. -/
theorem setOf_sq_add_sq_eq_fifty :
    {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = 50} = {(1, 7), (7, 1), (5, 5)} := by
  ext ⟨p, q⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hq, h⟩
    have hp7 : p ≤ 7 := by nlinarith
    have hq7 : q ≤ 7 := by nlinarith
    interval_cases p <;> interval_cases q <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

-- Exactly three ordered representations of `50`.
theorem ncard_setOf_sq_add_sq_eq_fifty :
    {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = 50}.ncard = 3 := by
  rw [setOf_sq_add_sq_eq_fifty, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

/-- **Below $50$, at most two ordered representations as a sum of two positive squares.** For every
natural number $n < 50$, there are at most two ordered pairs $(p, q)$ of positive integers with
$p^2 + q^2 = n$.

Source: derived here. -/
theorem ncard_setOf_sq_add_sq_le_two {n : ℕ} (hn : n < 50) :
    {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n}.ncard ≤ 2 := by
  have key : ∀ m < 50, ((Finset.range 8 ×ˢ Finset.range 8).filter
      (fun pq : ℕ × ℕ => 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = m)).card ≤ 2 := by
    decide
  have hset : {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n} =
      ↑((Finset.range 8 ×ˢ Finset.range 8).filter
        (fun pq : ℕ × ℕ => 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 ^ 2 + pq.2 ^ 2 = n)) := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hp, hq, h⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, hp, hq, h⟩
    · rintro ⟨-, h⟩
      exact h
  rw [hset, Set.ncard_coe_finset]
  exact key n hn

end DirichletLaplacian
