/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.Calculus.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial
import MathlibExt.Analysis.Calculus.MvPolynomial

/-!
# Exact linear lumping of rational dynamical systems

A system of ordinary differential equations $\dot{\mathbf x} = \mathbf f(\mathbf x)$ on
$\mathbb R^n$ with rational right-hand side is lumped by a matrix $L$ of full row rank when the
macro-variables $\mathbf y = L\mathbf x$ obey a self-contained rational system
$\dot{\mathbf y} = \mathbf g(\mathbf y)$. This module defines rational vector fields with their
domains and Jacobian matrices, lumpings, constrained lumpings for linear observables, the
matrices of partition-based lumpings, and the smallest subspace of row vectors that contains a
given subspace and is invariant under a family of matrices.

## Main definitions

* `RationalVectorField`, with `RationalVectorField.domain`, `RationalVectorField.toFun` and
  `RationalVectorField.jacobian`.
* `IsLumping`, `IsConstrainedLumping` and `partitionMatrix`.
* `IsInvariant` and `minimalInvariant`.

## Main results

* `RationalVectorField.hasFDerivAt_toFun` and `RationalVectorField.jacobian_eq_jacobianMatrix`:
  on its domain, a rational vector field has the quotient-rule Jacobian matrix as Fréchet
  derivative, and that matrix is `MetaMathlibExt.jacobianMatrix` of the field.
* `RationalVectorField.exists_span_jacobian_eq`: finitely many Jacobian matrices span all of them.
* `span_image_eq_span_range` and `RationalVectorField.minimalInvariant_jacobian_eq`: coefficient
  matrices with linearly independent coefficient functions span the same space as the Jacobian
  matrices, and give the same minimal invariant subspaces.
* `IsLumping.exists_mul_jacobian_eq`, `IsLumping.span_range_mul_jacobian_le` and
  `IsLumping.isInvariant`: a lumping $L$ satisfies $L\,J(\mathbf x) = A\,L$ for some matrix $A$
  at every point of the domain, and its row space is invariant under the Jacobian matrices.
* `minimalInvariant_eq_span_words`: the minimal invariant subspace is spanned by the vectors of
  the given subspace multiplied by products of matrices of the family.
* `isInvariant_span_iff` and `minimalInvariant_eq_of_span_eq`: invariance depends only on the
  span of the family.
* `IsConstrainedLumping.minimalInvariant_le`,
  `IsConstrainedLumping.finrank_minimalInvariant_le` and
  `IsConstrainedLumping.span_range_eq_minimalInvariant`: the row space of a constrained lumping
  contains the minimal invariant subspace of the observables, and equals it when the dimensions
  agree.
* `IsLumping.isConstrainedLumping_partitionMatrix`: partition-based lumpings are constrained by
  the total.

## Conventions

Vectors are maps `Fin n → ℝ`, and the rows of `L : Matrix (Fin m) (Fin n) ℝ` are the vectors
`L i`; a subspace of row vectors is invariant under a matrix `A` when `v ᵥ* A` stays in it. A
rational vector field is given by its numerators and nonzero denominators, and its domain is the
set where no denominator vanishes; outside the domain, values and Jacobian entries with a
vanishing denominator are `0` by the convention `a / 0 = 0`. The Jacobian matrix is written with
the quotient rule, which gives its entries as explicit rational functions; on the domain it is the
Jacobian matrix `MetaMathlibExt.jacobianMatrix` of the field.

## References

* A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational dynamical
  systems*, arXiv:2201.13373v3, 2022 (not read; unverified).
-/

public section

namespace MathlibExt.Dynamics.ExactLinearLumping

open Matrix Submodule

variable {n m p : ℕ}

/-- **Rational vector field.** A rational vector field on $\mathbb R^n$ is given by polynomials
$p_1, \dots, p_n$ and nonzero polynomials $q_1, \dots, q_n$ in $n$ real variables; its components
are the rational functions $f_i = p_i / q_i$, and it defines the system
$\dot{\mathbf x} = \mathbf f(\mathbf x)$. The numerators and denominators are part of the data.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.1, system (1) (not read; unverified). -/
structure RationalVectorField (n : ℕ) where
  /-- The numerators $p_1, \dots, p_n$. -/
  num : Fin n → MvPolynomial (Fin n) ℝ
  /-- The denominators $q_1, \dots, q_n$. -/
  den : Fin n → MvPolynomial (Fin n) ℝ
  den_ne_zero : ∀ i, den i ≠ 0

namespace RationalVectorField

/-- **Domain of a rational vector field.** For a rational vector field with components
$f_i = p_i / q_i$, the set of points $\mathbf x \in \mathbb R^n$ with $q_i(\mathbf x) \ne 0$ for
every $i$. It depends on the chosen numerators and denominators.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 3, Lemma 6: the points where the Jacobian
matrix is well-defined; Algorithm 4, Step (3a), and the proof of Proposition 11 in the Appendix
(not read; unverified), where these are the points at which no denominator vanishes. -/
def domain (F : RationalVectorField n) : Set (Fin n → ℝ) :=
  {x | ∀ i, MvPolynomial.eval x (F.den i) ≠ 0}

/-- **Points of the domain.** A point $\mathbf x \in \mathbb R^n$ lies in the domain of a rational
vector field with denominators $q_1, \dots, q_n$ exactly when $q_i(\mathbf x) \ne 0$ for every
$i$.

Source: derived here. -/
theorem mem_domain {F : RationalVectorField n} {x : Fin n → ℝ} :
    x ∈ F.domain ↔ ∀ i, MvPolynomial.eval x (F.den i) ≠ 0 :=
  Iff.rfl

/-- **Value of a rational vector field.** For a rational vector field with components
$f_i = p_i / q_i$ and a point $\mathbf x \in \mathbb R^n$, the vector with entries
$p_i(\mathbf x) / q_i(\mathbf x)$. An entry with $q_i(\mathbf x) = 0$ is $0$, by the convention
$a / 0 = 0$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.1, system (1) (not read; unverified). -/
noncomputable def toFun (F : RationalVectorField n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => MvPolynomial.eval x (F.num i) / MvPolynomial.eval x (F.den i)

/-- **Entries of the value of a rational vector field.** For a rational vector field with
components $f_i = p_i / q_i$, the $i$-th entry of its value at $\mathbf x$ is
$p_i(\mathbf x) / q_i(\mathbf x)$.

Source: derived here. -/
theorem toFun_apply (F : RationalVectorField n) (x : Fin n → ℝ) (i : Fin n) :
    F.toFun x i = MvPolynomial.eval x (F.num i) / MvPolynomial.eval x (F.den i) := by
  unfold toFun
  rfl

/-- **Jacobian matrix of a rational vector field.** For a rational vector field with components
$f_i = p_i / q_i$ and a point $\mathbf x \in \mathbb R^n$, the matrix $J(\mathbf x)$ with entries

$$J(\mathbf x)_{ij} = \frac{\partial_j p_i(\mathbf x)\, q_i(\mathbf x) - p_i(\mathbf x)\,
\partial_j q_i(\mathbf x)}{q_i(\mathbf x)^2},$$

the quotient rule for $\partial f_i / \partial x_j$ with the formal partial derivatives
$\partial_j$ of polynomials. An entry with $q_i(\mathbf x) = 0$ is $0$, by the convention
$a / 0 = 0$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 3, Lemma 6 (not read; unverified). -/
noncomputable def jacobian (F : RationalVectorField n) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (MvPolynomial.eval x (MvPolynomial.pderiv j (F.num i)) * MvPolynomial.eval x (F.den i) -
      MvPolynomial.eval x (F.num i) * MvPolynomial.eval x (MvPolynomial.pderiv j (F.den i))) /
      MvPolynomial.eval x (F.den i) ^ 2

/-- **Entries of the Jacobian matrix.** For a rational vector field with components
$f_i = p_i / q_i$, the entry $(i, j)$ of its Jacobian matrix at $\mathbf x$ is
$(\partial_j p_i(\mathbf x)\, q_i(\mathbf x) - p_i(\mathbf x)\, \partial_j q_i(\mathbf x)) /
q_i(\mathbf x)^2$, with the formal partial derivatives $\partial_j$ of polynomials.

Source: derived here. -/
theorem jacobian_apply (F : RationalVectorField n) (x : Fin n → ℝ) (i j : Fin n) :
    F.jacobian x i j =
      (MvPolynomial.eval x (MvPolynomial.pderiv j (F.num i)) * MvPolynomial.eval x (F.den i) -
        MvPolynomial.eval x (F.num i) * MvPolynomial.eval x (MvPolynomial.pderiv j (F.den i))) /
        MvPolynomial.eval x (F.den i) ^ 2 := by
  unfold jacobian
  rfl

-- The domain is open: no denominator vanishes near a point of the domain.
private theorem isOpen_domain (F : RationalVectorField n) : IsOpen F.domain := by
  have h : F.domain = ⋂ i, {x | MvPolynomial.eval x (F.den i) ≠ 0} := by
    ext x
    simp [domain]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const

-- The quotient rule for one component.
private theorem hasFDerivAt_apply_toFun (F : RationalVectorField n) {x : Fin n → ℝ}
    (hx : x ∈ F.domain) (i : Fin n) :
    HasFDerivAt (fun y => F.toFun y i)
      (∑ j, F.jacobian x i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x := by
  have hN := MvPolynomial.hasFDerivAt_eval (F.num i) x
  have hI := (hasFDerivAt_inv (hx i)).comp x (MvPolynomial.hasFDerivAt_eval (F.den i) x)
  convert hN.mul hI using 1
  · ext y
    simp [toFun, div_eq_mul_inv]
  · ext v
    simp only [jacobian, of_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply, map_sum,
      ContinuousLinearMap.toSpanSingleton_apply, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hq := hx i
    field_simp
    ring

/-- **The Jacobian matrix is the derivative of a rational vector field.** Let $\mathbf f$ be a
rational vector field on $\mathbb R^n$ with Jacobian matrix $J$. At every point $\mathbf x$ of the
domain of $\mathbf f$, the map $\mathbf f$ is Fréchet differentiable with derivative
$\mathbf v \mapsto J(\mathbf x)\,\mathbf v$.

Source: derived here. -/
theorem hasFDerivAt_toFun (F : RationalVectorField n) {x : Fin n → ℝ} (hx : x ∈ F.domain) :
    HasFDerivAt F.toFun (LinearMap.toContinuousLinearMap (Matrix.toLin' (F.jacobian x))) x := by
  refine hasFDerivAt_pi'' fun i => ?_
  convert hasFDerivAt_apply_toFun F hx i using 1
  ext v
  simp [Matrix.mulVec, dotProduct]

/-- **The quotient-rule Jacobian matrix is the Jacobian matrix.** Let $\mathbf f$ be a rational
vector field on $\mathbb R^n$. At every point $\mathbf x$ of the domain of $\mathbf f$, the matrix
$J(\mathbf x)$ of quotient-rule partial derivatives is the Jacobian matrix of the map
$\mathbf f$ at $\mathbf x$ (`MetaMathlibExt.jacobianMatrix`), whose entries are the partial
derivatives $\partial f_i / \partial x_j(\mathbf x)$.

Source: derived here. -/
theorem jacobian_eq_jacobianMatrix (F : RationalVectorField n) {x : Fin n → ℝ}
    (hx : x ∈ F.domain) : F.jacobian x = MetaMathlibExt.jacobianMatrix F.toFun x := by
  rw [MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv _ _
    (F.hasFDerivAt_toFun hx).differentiableAt, (F.hasFDerivAt_toFun hx).fderiv]
  simp

/-- **Finitely many Jacobian matrices span all of them.** Let $\mathbf f$ be a rational vector
field on $\mathbb R^n$ with Jacobian matrix $J$ and domain $U$. There are finitely many points
$\mathbf x_1, \dots, \mathbf x_s \in U$ such that $J(\mathbf x_1), \dots, J(\mathbf x_s)$ span the
same space of matrices as all $J(\mathbf x)$ with $\mathbf x \in U$. This is a corollary of
`Submodule.exists_fun_fin_finrank_span_eq`.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Appendix, proof of Lemma 6 (not read; unverified). -/
theorem exists_span_jacobian_eq (F : RationalVectorField n) :
    ∃ (s : ℕ) (pts : Fin s → Fin n → ℝ), (∀ k, pts k ∈ F.domain) ∧
      Submodule.span ℝ (Set.range fun k => F.jacobian (pts k)) =
        Submodule.span ℝ (F.jacobian '' F.domain) := by
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (F.jacobian '' F.domain)
  choose pts hpts hJ using hf
  exact ⟨_, pts, hpts, by simpa only [hJ] using hspan⟩

/-- **Sampling range.** For $\varepsilon > 0$, a dimension $n$, degree bounds $D_n$ and $D_d$ for
the numerators and the denominators of a rational vector field and a number $k$ of points already
drawn, the integer $N_k = \lfloor (D_n + (2k + 1) D_d)/\varepsilon + n D_d \rfloor + 1$, the range
of the coordinates of the next point drawn.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 3.3, Algorithm 4, Step (3a)
(not read; unverified). -/
noncomputable def samplingRange (n Dn Dd k : ℕ) (ε : ℝ) : ℕ :=
  ⌊((Dn : ℝ) + (2 * k + 1) * Dd) / ε + n * Dd⌋₊ + 1

-- Unfolds `samplingRange`.
theorem samplingRange_def (n Dn Dd k : ℕ) (ε : ℝ) :
    samplingRange n Dn Dd k ε = ⌊((Dn : ℝ) + (2 * k + 1) * Dd) / ε + n * Dd⌋₊ + 1 := by
  unfold samplingRange
  rfl

open Classical in
/-- **Sampling grid.** For a rational vector field on $\mathbb R^n$ and an integer $N$, the points
of $\{1, \dots, N\}^n$ that lie in the domain of the field, written with natural-number
coordinates. When this set is nonempty, drawing each coordinate uniformly from
$\{1, \dots, N\}$, and drawing again while some denominator vanishes, gives the uniform law on it.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 3.3, Algorithm 4, Step (3a)
(not read; unverified). -/
noncomputable def samplingGrid (F : RationalVectorField n) (N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.Icc 1 N).filter fun z => (fun i => (z i : ℝ)) ∈ F.domain

-- Unfolds membership in `samplingGrid`.
theorem mem_samplingGrid {F : RationalVectorField n} {N : ℕ} {z : Fin n → ℕ} :
    z ∈ F.samplingGrid N ↔ (∀ i, z i ∈ Finset.Icc 1 N) ∧ (fun i => (z i : ℝ)) ∈ F.domain := by
  unfold samplingGrid
  simp only [Finset.mem_filter, Fintype.mem_piFinset]

/-- **Draw sequences of the sampler.** For a rational vector field on $\mathbb R^n$, degree bounds
$D_n$ and $D_d$ and a tolerance $\varepsilon$, the sequences of $n^2 + 1$ points whose $(k+1)$-th
point lies in the sampling grid with range $N_k$. With independent uniform draws from these grids,
every sequence is equally likely.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 3.3, Algorithm 4, Step (3)
(not read; unverified). -/
noncomputable def samplerDraws (F : RationalVectorField n) (Dn Dd : ℕ) (ε : ℝ) :
    Finset (Fin (n ^ 2 + 1) → Fin n → ℕ) :=
  Fintype.piFinset fun k : Fin (n ^ 2 + 1) => F.samplingGrid (samplingRange n Dn Dd k ε)

-- Unfolds membership in `samplerDraws`.
theorem mem_samplerDraws {F : RationalVectorField n} {Dn Dd : ℕ} {ε : ℝ}
    {z : Fin (n ^ 2 + 1) → Fin n → ℕ} :
    z ∈ F.samplerDraws Dn Dd ε ↔
      ∀ k : Fin (n ^ 2 + 1), z k ∈ F.samplingGrid (samplingRange n Dn Dd k ε) := by
  unfold samplerDraws
  exact Fintype.mem_piFinset

-- The number of draw sequences is the product of the sizes of the grids.
theorem card_samplerDraws (F : RationalVectorField n) (Dn Dd : ℕ) (ε : ℝ) :
    (F.samplerDraws Dn Dd ε).card =
      ∏ k : Fin (n ^ 2 + 1), (F.samplingGrid (samplingRange n Dn Dd k ε)).card := by
  unfold samplerDraws
  exact Fintype.card_piFinset _

open Classical in
/-- **Number of points the sampler returns.** For a rational vector field with Jacobian matrix
$J$ and points $\mathbf z_1, \dots, \mathbf z_K$ with natural-number coordinates, the least
$s < K$ such that $J(\mathbf z_{s+1})$ lies in the span of $J(\mathbf z_1), \dots, J(\mathbf z_s)$,
and $K$ if there is none.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 3.3, Algorithm 4, Step (3c)
(not read; unverified). -/
noncomputable def samplerCount (F : RationalVectorField n) {K : ℕ} (z : Fin K → Fin n → ℕ) : ℕ :=
  Nat.find (⟨K, Or.inl rfl⟩ : ∃ s, s = K ∨ ∃ h : s < K,
    F.jacobian (fun i => (z ⟨s, h⟩ i : ℝ)) ∈
      span ℝ ((fun l : Fin K => F.jacobian fun i => (z l i : ℝ)) '' {l | (l : ℕ) < s}))

-- Characterizes `samplerCount` as the least stopping index, or `K`.
theorem samplerCount_eq_iff {F : RationalVectorField n} {K : ℕ} {z : Fin K → Fin n → ℕ} {s : ℕ} :
    F.samplerCount z = s ↔
      (s = K ∨ ∃ h : s < K, F.jacobian (fun i => (z ⟨s, h⟩ i : ℝ)) ∈
        span ℝ ((fun l : Fin K => F.jacobian fun i => (z l i : ℝ)) '' {l | (l : ℕ) < s})) ∧
      ∀ t < s, ¬ (t = K ∨ ∃ h : t < K, F.jacobian (fun i => (z ⟨t, h⟩ i : ℝ)) ∈
        span ℝ ((fun l : Fin K => F.jacobian fun i => (z l i : ℝ)) '' {l | (l : ℕ) < t})) := by
  classical
  unfold samplerCount
  exact Nat.find_eq_iff _

/-- **Points the sampler returns.** For a rational vector field and points
$\mathbf z_1, \dots, \mathbf z_K$ with natural-number coordinates, the points
$\mathbf z_1, \dots, \mathbf z_s$ as points of $\mathbb R^n$, where $s$ is `samplerCount`.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 3.3, Algorithm 4, Step (3c)
(not read; unverified). -/
def samplerPoints (F : RationalVectorField n) {K : ℕ} (z : Fin K → Fin n → ℕ) :
    Set (Fin n → ℝ) :=
  (fun l : Fin K => fun i => (z l i : ℝ)) '' {l | (l : ℕ) < F.samplerCount z}

-- Unfolds `samplerPoints`.
theorem samplerPoints_def (F : RationalVectorField n) {K : ℕ} (z : Fin K → Fin n → ℕ) :
    F.samplerPoints z =
      (fun l : Fin K => fun i => (z l i : ℝ)) '' {l | (l : ℕ) < F.samplerCount z} := by
  unfold samplerPoints
  rfl

end RationalVectorField

open RationalVectorField

/-- **Lumping.** Let $\mathbf f$ be a rational vector field on $\mathbb R^n$. A matrix
$L \in \mathbb R^{m \times n}$ of rank $m$ is a lumping of dimension $m$ of the system
$\dot{\mathbf x} = \mathbf f(\mathbf x)$ if there is a rational vector field $\mathbf g$ on
$\mathbb R^m$ such that, for every $\mathbf x$ in the domain of $\mathbf f$, the point
$L\mathbf x$ lies in the domain of $\mathbf g$ and
$L\,\mathbf f(\mathbf x) = \mathbf g(L\mathbf x)$; the macro-variables $\mathbf y = L\mathbf x$
then obey $\dot{\mathbf y} = \mathbf g(\mathbf y)$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.1, Definition 1 (not read; unverified),
which states the condition as $\dot{\mathbf y} = \mathbf g(\mathbf y)$ along every solution. -/
def IsLumping (F : RationalVectorField n) (L : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  L.rank = m ∧ ∃ G : RationalVectorField m,
    ∀ x ∈ F.domain, L *ᵥ x ∈ G.domain ∧ L *ᵥ F.toFun x = G.toFun (L *ᵥ x)

/-- **Lumpings, unfolded.** A matrix $L \in \mathbb R^{m \times n}$ is a lumping of a rational
vector field $\mathbf f$ on $\mathbb R^n$ exactly when $L$ has rank $m$ and some rational vector
field $\mathbf g$ on $\mathbb R^m$ satisfies $L\mathbf x \in \operatorname{dom} \mathbf g$ and
$L\,\mathbf f(\mathbf x) = \mathbf g(L\mathbf x)$ for every $\mathbf x$ in the domain of
$\mathbf f$.

Source: derived here. -/
theorem isLumping_iff {F : RationalVectorField n} {L : Matrix (Fin m) (Fin n) ℝ} :
    IsLumping F L ↔ L.rank = m ∧ ∃ G : RationalVectorField m,
      ∀ x ∈ F.domain, L *ᵥ x ∈ G.domain ∧ L *ᵥ F.toFun x = G.toFun (L *ᵥ x) :=
  Iff.rfl

/-- **Constrained lumping.** Let $\mathbf f$ be a rational vector field on $\mathbb R^n$ and let
$M \in \mathbb R^{p \times n}$ give the observables $\mathbf x_{\mathrm{obs}} = M\mathbf x$. A
lumping $L$ of $\dot{\mathbf x} = \mathbf f(\mathbf x)$ is constrained if every observable is a
linear combination of the entries of $\mathbf y = L\mathbf x$, that is, if every row of $M$ lies
in the row space of $L$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.1, Definition 3 (not read; unverified). -/
def IsConstrainedLumping (F : RationalVectorField n) (M : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsLumping F L ∧ ∀ k, M k ∈ span ℝ (Set.range L)

-- Unfolds `IsConstrainedLumping`.
theorem isConstrainedLumping_iff {F : RationalVectorField n} {M : Matrix (Fin p) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin n) ℝ} :
    IsConstrainedLumping F M L ↔ IsLumping F L ∧ ∀ k, M k ∈ span ℝ (Set.range L) :=
  Iff.rfl

/-- **Matrix of a partition of the variables.** For a map $c$ that puts each variable $x_i$ into
one of $m$ classes, the matrix $L \in \mathbb R^{m \times n}$ with $L_{ji} = 1$ if $c(i) = j$ and
$L_{ji} = 0$ otherwise; the entries of $L\mathbf x$ are the sums
$(L\mathbf x)_j = \sum_{c(i) = j} x_i$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.1, Remark 4 (not read; unverified). -/
def partitionMatrix (c : Fin n → Fin m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i => if c i = j then 1 else 0

/-- **Entries of the matrix of a partition.** For a map $c$ from the variables to $m$ classes,
the entry $(j, i)$ of the matrix of the partition is $1$ if $c(i) = j$ and $0$ otherwise.

Source: derived here. -/
theorem partitionMatrix_apply (c : Fin n → Fin m) (j : Fin m) (i : Fin n) :
    partitionMatrix c j i = if c i = j then 1 else 0 := by
  unfold partitionMatrix
  rfl

/-- **Invariant subspace of row vectors.** A subspace $V \subseteq \mathbb R^n$ of row vectors is
invariant under a family $S$ of $n \times n$ matrices if $vA \in V$ for every $v \in V$ and every
$A \in S$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.2, Algorithm 1, Step (3)
(not read; unverified). -/
def IsInvariant (S : Set (Matrix (Fin n) (Fin n) ℝ)) (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ A ∈ S, V ∈ Module.End.invtSubmodule (Matrix.vecMulLinear A)

/-- **Invariance, vector by vector.** A subspace $V \subseteq \mathbb R^n$ of row vectors is
invariant under a family $S$ of $n \times n$ matrices exactly when $vA \in V$ for every $A \in S$
and every $v \in V$.

Source: derived here. -/
theorem isInvariant_iff {S : Set (Matrix (Fin n) (Fin n) ℝ)} {V : Submodule ℝ (Fin n → ℝ)} :
    IsInvariant S V ↔ ∀ A ∈ S, ∀ v ∈ V, v ᵥ* A ∈ V :=
  forall₂_congr fun A _ => by
    rw [Module.End.mem_invtSubmodule]
    exact ⟨fun h v hv => h hv, fun h v hv => h v hv⟩

/-- **Minimal invariant subspace.** For a family $S$ of $n \times n$ matrices and a subspace
$W \subseteq \mathbb R^n$ of row vectors, the intersection of all subspaces that contain $W$ and
are invariant under every matrix of $S$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.2, Algorithm 1, Step (3)
(not read; unverified). -/
noncomputable def minimalInvariant (S : Set (Matrix (Fin n) (Fin n) ℝ))
    (W : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  sInf {V | W ≤ V ∧ IsInvariant S V}

-- Unfolds `minimalInvariant`.
theorem minimalInvariant_def (S : Set (Matrix (Fin n) (Fin n) ℝ)) (W : Submodule ℝ (Fin n → ℝ)) :
    minimalInvariant S W = sInf {V | W ≤ V ∧ IsInvariant S V} := by
  unfold minimalInvariant
  rfl

/-- **A lumping intertwines the Jacobian matrices.** Let $\mathbf f$ be a rational vector field on
$\mathbb R^n$ with Jacobian matrix $J$, and let $L \in \mathbb R^{m \times n}$ be a lumping of
$\dot{\mathbf x} = \mathbf f(\mathbf x)$. At every point $\mathbf x$ of the domain of $\mathbf f$
there is a matrix $A \in \mathbb R^{m \times m}$ with $L\,J(\mathbf x) = A\,L$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Appendix, proof of Lemma 6 (not read; unverified),
citing Proposition II.1 of its reference 25 (not read; unverified). -/
theorem IsLumping.exists_mul_jacobian_eq {F : RationalVectorField n}
    {L : Matrix (Fin m) (Fin n) ℝ} (h : IsLumping F L) {x : Fin n → ℝ} (hx : x ∈ F.domain) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, L * F.jacobian x = A * L := by
  obtain ⟨-, G, hG⟩ := h
  refine ⟨G.jacobian (L *ᵥ x), ?_⟩
  set Lc := LinearMap.toContinuousLinearMap (Matrix.toLin' L)
  have h₁ := Lc.hasFDerivAt.comp x (F.hasFDerivAt_toFun hx)
  have h₂ := (G.hasFDerivAt_toFun (hG x hx).1).comp x Lc.hasFDerivAt
  have heq : (fun y => L *ᵥ F.toFun y) =ᶠ[nhds x] fun y => G.toFun (L *ᵥ y) :=
    Filter.eventually_of_mem (F.isOpen_domain.mem_nhds hx) fun y hy => (hG y hy).2
  have hu := h₁.unique (h₂.congr_of_eventuallyEq heq)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have hv := congrArg (fun T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) => T v) hu
  simpa [Lc, Matrix.mulVec_mulVec] using hv

/-- **A lumping makes its row space invariant under the Jacobian matrix.** Let $\mathbf f$ be a
rational vector field on $\mathbb R^n$ with Jacobian matrix $J$, and let
$L \in \mathbb R^{m \times n}$ be a lumping of $\dot{\mathbf x} = \mathbf f(\mathbf x)$. At every
point $\mathbf x$ of the domain of $\mathbf f$, every row of $L\,J(\mathbf x)$ is a linear
combination of the rows of $L$: $\operatorname{rowspan}(L\,J(\mathbf x)) \subseteq
\operatorname{rowspan}(L)$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.2, the criterion credited there to its
reference 20 (not read; unverified); Section 3, Lemma 6 (not read; unverified). -/
theorem IsLumping.span_range_mul_jacobian_le {F : RationalVectorField n}
    {L : Matrix (Fin m) (Fin n) ℝ} (h : IsLumping F L) {x : Fin n → ℝ} (hx : x ∈ F.domain) :
    span ℝ (Set.range (L * F.jacobian x)) ≤ span ℝ (Set.range L) := by
  obtain ⟨A, hA⟩ := h.exists_mul_jacobian_eq hx
  rw [hA, span_le]
  rintro _ ⟨k, rfl⟩
  have hk : (A * L) k = ∑ l, A k l • L l := by
    ext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hk]
  exact sum_mem fun l _ => smul_mem _ _ (subset_span ⟨l, rfl⟩)

/-- **The row space of a lumping is invariant.** Let $\mathbf f$ be a rational vector field on
$\mathbb R^n$ with Jacobian matrix $J$, and let $L$ be a lumping of
$\dot{\mathbf x} = \mathbf f(\mathbf x)$. The row space of $L$ is invariant under $J(\mathbf x)$
for every point $\mathbf x$ of the domain of $\mathbf f$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.2, the criterion credited there to its
reference 20 (not read; unverified); Section 3, Lemma 6 (not read; unverified). -/
theorem IsLumping.isInvariant {F : RationalVectorField n} {L : Matrix (Fin m) (Fin n) ℝ}
    (h : IsLumping F L) : IsInvariant (F.jacobian '' F.domain) (span ℝ (Set.range L)) := by
  rintro _ ⟨x, hx, rfl⟩ v hv
  rw [Submodule.mem_comap, Matrix.vecMulLinear_apply]
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    rw [← Matrix.mul_apply_eq_vecMul]
    exact h.span_range_mul_jacobian_le hx (subset_span ⟨k, rfl⟩)
  | zero => simp
  | add u w _ _ hu hw => simpa [Matrix.add_vecMul] using add_mem hu hw
  | smul c u _ hu => simpa [Matrix.smul_vecMul] using smul_mem _ c hu

section MinimalInvariant

variable {S : Set (Matrix (Fin n) (Fin n) ℝ)} {W V : Submodule ℝ (Fin n → ℝ)}

/-- **The minimal invariant subspace contains the given subspace.** For a family $S$ of
$n \times n$ matrices, the minimal subspace of row vectors that contains $W$ and is invariant
under $S$ contains $W$.

Source: derived here. -/
theorem le_minimalInvariant : W ≤ minimalInvariant S W :=
  le_sInf fun _ hV => hV.1

/-- **The minimal invariant subspace is invariant.** For a family $S$ of $n \times n$ matrices,
the minimal subspace of row vectors that contains $W$ and is invariant under $S$ is invariant
under every matrix of $S$.

Source: derived here. -/
theorem isInvariant_minimalInvariant : IsInvariant S (minimalInvariant S W) := by
  intro A hA v hv
  rw [Submodule.mem_comap, minimalInvariant, Submodule.mem_sInf]
  rw [minimalInvariant, Submodule.mem_sInf] at hv
  exact fun U hU => hU.2 A hA (hv U hU)

/-- **The minimal invariant subspace is the smallest one.** For a family $S$ of $n \times n$
matrices, every subspace of row vectors that contains $W$ and is invariant under $S$ contains the
minimal one.

Source: derived here. -/
theorem minimalInvariant_le (hW : W ≤ V) (hV : IsInvariant S V) : minimalInvariant S W ≤ V :=
  sInf_le ⟨hW, hV⟩

/-- **The minimal invariant subspace is spanned by words.** For a family $S$ of $n \times n$
matrices and a subspace $W$ of row vectors, the minimal subspace that contains $W$ and is
invariant under $S$ is spanned by the vectors $w A_1 \cdots A_k$ with $w \in W$, $k \ge 0$ and
$A_1, \dots, A_k \in S$.

Source: derived here. -/
theorem minimalInvariant_eq_span_words :
    minimalInvariant S W = span ℝ {v | ∃ w ∈ W, ∃ l : List (Matrix (Fin n) (Fin n) ℝ),
      (∀ A ∈ l, A ∈ S) ∧ w ᵥ* l.prod = v} := by
  apply le_antisymm
  · refine minimalInvariant_le (fun w hw => subset_span ⟨w, hw, [], by simp, by simp⟩) ?_
    intro A hA v hv
    rw [Submodule.mem_comap, Matrix.vecMulLinear_apply]
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, l, hl, rfl⟩ := hx
      refine subset_span ⟨w, hw, l ++ [A], fun B hB => ?_, ?_⟩
      · rcases List.mem_append.mp hB with hB | hB
        · exact hl B hB
        · rw [List.mem_singleton.mp hB]
          exact hA
      · simp [Matrix.vecMul_vecMul]
    | zero => simp
    | add x y _ _ hx hy => simpa [Matrix.add_vecMul] using add_mem hx hy
    | smul c x _ hx => simpa [Matrix.smul_vecMul] using smul_mem _ c hx
  · refine span_le.mpr ?_
    rintro v ⟨w, hw, l, hl, rfl⟩
    have key : ∀ l : List (Matrix (Fin n) (Fin n) ℝ), (∀ A ∈ l, A ∈ S) →
        ∀ u ∈ minimalInvariant S W, u ᵥ* l.prod ∈ minimalInvariant S W := by
      intro l
      induction l with
      | nil => intro _ u hu; simpa using hu
      | cons A l ih =>
        intro hl u hu
        rw [List.prod_cons, ← Matrix.vecMul_vecMul]
        exact ih (fun B hB => hl B (List.mem_cons_of_mem A hB)) _
          (isInvariant_minimalInvariant A (hl A List.mem_cons_self) hu)
    exact key l hl w (le_minimalInvariant hw)

/-- **Invariance under a family is invariance under its span.** A subspace of row vectors is
invariant under every matrix of a family $S$ of $n \times n$ matrices if and only if it is
invariant under every matrix of the linear span of $S$.

Source: derived here. -/
theorem isInvariant_span_iff :
    IsInvariant (span ℝ S : Set (Matrix (Fin n) (Fin n) ℝ)) V ↔ IsInvariant S V := by
  refine ⟨fun h A hA => h A (subset_span hA), fun h A hA v hv => ?_⟩
  rw [Submodule.mem_comap, Matrix.vecMulLinear_apply]
  induction hA using Submodule.span_induction with
  | mem B hB => exact h B hB hv
  | zero => simp
  | add B C _ _ hB hC => simpa [Matrix.vecMul_add] using add_mem hB hC
  | smul c B _ hB => simpa [Matrix.vecMul_smul] using smul_mem _ c hB

/-- **Families with the same span have the same minimal invariant subspaces.** If two families
$S$ and $T$ of $n \times n$ matrices span the same space of matrices, then for every subspace $W$
of row vectors the minimal subspace containing $W$ and invariant under $S$ is the one for $T$.

Source: derived here. -/
theorem minimalInvariant_eq_of_span_eq {T : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h : span ℝ S = span ℝ T) : minimalInvariant S W = minimalInvariant T W := by
  simp only [minimalInvariant, ← isInvariant_span_iff (S := S), ← isInvariant_span_iff (S := T), h]

/-- **Combinations with linearly independent coefficients span their coefficient matrices.** Let
$J$ map a set $U$ to $n \times n$ matrices with $J(x) = \sum_{k=1}^N c_k(x) J_k$ for every
$x \in U$, where $J_1, \dots, J_N$ are matrices and $c_1, \dots, c_N$ are real functions that are
linearly independent on $U$. Then the matrices $J(x)$ with $x \in U$ span the same space as
$J_1, \dots, J_N$.

Source: derived here. -/
theorem span_image_eq_span_range {X : Type*} {U : Set X} {N : ℕ}
    {J : X → Matrix (Fin n) (Fin n) ℝ} {c : Fin N → X → ℝ} {B : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hJ : ∀ x ∈ U, J x = ∑ k, c k x • B k)
    (hc : LinearIndependent ℝ fun k => U.domRestrict (c k)) :
    span ℝ (J '' U) = span ℝ (Set.range B) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hJ x hx]
    exact sum_mem fun k _ => smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · rintro _ ⟨k, rfl⟩
    by_contra hk
    -- A functional vanishing on every `J x` but not on `B k` gives a linear relation among the
    -- coefficient functions.
    obtain ⟨φ, hφ, hmap⟩ := exists_dual_map_eq_bot_of_notMem hk inferInstance
    have hrel : ∑ l, φ (B l) • U.domRestrict (c l) = 0 := by
      funext ⟨x, hx⟩
      have hφx : φ (J x) ∈ (span ℝ (J '' U)).map φ := mem_map_of_mem (subset_span ⟨x, hx, rfl⟩)
      rw [hmap, mem_bot, hJ x hx, map_sum] at hφx
      simpa [Finset.sum_apply, mul_comm] using hφx
    exact hφ (Fintype.linearIndependent_iff.mp hc _ hrel k)

end MinimalInvariant

/-- **Coefficient matrices of the Jacobian matrix give the same minimal invariant subspaces.** Let
$\mathbf f$ be a rational vector field on $\mathbb R^n$ with Jacobian matrix $J$ and domain $U$,
and let $J(\mathbf x) = \sum_{k=1}^N c_k(\mathbf x) J_k$ for every $\mathbf x \in U$, with
matrices $J_1, \dots, J_N$ and real functions $c_1, \dots, c_N$ that are linearly independent on
$U$. For every subspace $W$ of row vectors, the smallest subspace that contains $W$ and is
invariant under $J(\mathbf x)$ for every $\mathbf x \in U$ is the smallest one that contains $W$
and is invariant under $J_1, \dots, J_N$.

Source: derived here; the ATLAS roadmap page *Exact linear lumping of rational dynamical systems*
states it for linearly independent rational coefficient functions, and the case of monomial
coefficients is in A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for
rational dynamical systems*, arXiv:2201.13373v3, 2022, Remark 7 and Section 3.1
(not read; unverified). -/
theorem RationalVectorField.minimalInvariant_jacobian_eq (F : RationalVectorField n) {N : ℕ}
    {c : Fin N → (Fin n → ℝ) → ℝ} {B : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hJ : ∀ x ∈ F.domain, F.jacobian x = ∑ k, c k x • B k)
    (hc : LinearIndependent ℝ fun k => F.domain.domRestrict (c k)) (W : Submodule ℝ (Fin n → ℝ)) :
    minimalInvariant (F.jacobian '' F.domain) W = minimalInvariant (Set.range B) W :=
  minimalInvariant_eq_of_span_eq (span_image_eq_span_range hJ hc)

/-- **Constrained lumpings contain the minimal invariant subspace.** Let $\mathbf f$ be a rational
vector field on $\mathbb R^n$ with Jacobian matrix $J$ and domain $U$, and let $L$ be a constrained
lumping of $\dot{\mathbf x} = \mathbf f(\mathbf x)$ for observables $M\mathbf x$. The row space of
$L$ contains the smallest subspace that contains the rows of $M$ and is invariant under
$J(\mathbf x)$ for every $\mathbf x \in U$.

Source: derived here. -/
theorem IsConstrainedLumping.minimalInvariant_le {F : RationalVectorField n}
    {M : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    (h : IsConstrainedLumping F M L) :
    minimalInvariant (F.jacobian '' F.domain) (span ℝ (Set.range M)) ≤ span ℝ (Set.range L) :=
  ExactLinearLumping.minimalInvariant_le (span_le.mpr (by rintro _ ⟨k, rfl⟩; exact h.2 k))
    h.1.isInvariant

-- The row space of a lumping of dimension `m` has dimension `m`.
private theorem IsLumping.finrank_span_range {F : RationalVectorField n}
    {L : Matrix (Fin m) (Fin n) ℝ} (h : IsLumping F L) :
    Module.finrank ℝ (span ℝ (Set.range L)) = m := by
  have hr := Matrix.rank_eq_finrank_span_row L
  rw [h.1] at hr
  exact hr.symm

/-- **Dimension of a constrained lumping.** Let $\mathbf f$ be a rational vector field on
$\mathbb R^n$ with Jacobian matrix $J$ and domain $U$, and let $L$ be a constrained lumping of
dimension $m$ of $\dot{\mathbf x} = \mathbf f(\mathbf x)$ for observables $M\mathbf x$. The
smallest subspace that contains the rows of $M$ and is invariant under $J(\mathbf x)$ for every
$\mathbf x \in U$ has dimension at most $m$.

Source: derived here. -/
theorem IsConstrainedLumping.finrank_minimalInvariant_le {F : RationalVectorField n}
    {M : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    (h : IsConstrainedLumping F M L) :
    Module.finrank ℝ (minimalInvariant (F.jacobian '' F.domain) (span ℝ (Set.range M))) ≤ m := by
  calc _ ≤ Module.finrank ℝ (span ℝ (Set.range L)) := Submodule.finrank_mono h.minimalInvariant_le
    _ = m := h.1.finrank_span_range

/-- **A constrained lumping of the least dimension spans the minimal invariant subspace.** Let
$\mathbf f$ be a rational vector field on $\mathbb R^n$ with Jacobian matrix $J$ and domain $U$,
and let $L$ be a constrained lumping of dimension $m$ of $\dot{\mathbf x} = \mathbf f(\mathbf x)$
for observables $M\mathbf x$. If the smallest subspace $V$ that contains the rows of $M$ and is
invariant under $J(\mathbf x)$ for every $\mathbf x \in U$ has dimension at least $m$, then the
row space of $L$ is $V$.

Source: derived here; the ATLAS roadmap page *Exact linear lumping of rational dynamical systems*
states that the constrained lumping of minimal dimension is unique, with row space $V$. -/
theorem IsConstrainedLumping.span_range_eq_minimalInvariant {F : RationalVectorField n}
    {M : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    (h : IsConstrainedLumping F M L)
    (hm : m ≤ Module.finrank ℝ (minimalInvariant (F.jacobian '' F.domain) (span ℝ (Set.range M)))) :
    span ℝ (Set.range L) = minimalInvariant (F.jacobian '' F.domain) (span ℝ (Set.range M)) :=
  (Submodule.eq_of_le_of_finrank_le h.minimalInvariant_le
    (by rw [h.1.finrank_span_range]; exact hm)).symm

/-- **Partition-based lumpings are constrained by the total.** Let $\mathbf f$ be a rational vector
field on $\mathbb R^n$ and let $c$ put each variable into one of $m$ classes. If the matrix of $c$,
with $(L\mathbf x)_j = \sum_{c(i) = j} x_i$, is a lumping of
$\dot{\mathbf x} = \mathbf f(\mathbf x)$, then it is a constrained lumping for the single
observable $x_1 + \dots + x_n$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022, Section 2.1, Remark 4 (not read; unverified). -/
theorem IsLumping.isConstrainedLumping_partitionMatrix {F : RationalVectorField n}
    {c : Fin n → Fin m} (h : IsLumping F (partitionMatrix c)) :
    IsConstrainedLumping F (Matrix.of fun (_ : Fin 1) (_ : Fin n) => (1 : ℝ))
      (partitionMatrix c) := by
  refine ⟨h, fun _ => ?_⟩
  let r : Fin m → Fin n → ℝ := fun j i => if c i = j then 1 else 0
  have hsum : (fun _ : Fin n => (1 : ℝ)) = ∑ j, r j := by
    funext i
    simp [r, Finset.sum_apply]
  change (fun _ : Fin n => (1 : ℝ)) ∈ _
  rw [hsum]
  exact sum_mem fun j _ => subset_span ⟨j, rfl⟩

end MathlibExt.Dynamics.ExactLinearLumping
