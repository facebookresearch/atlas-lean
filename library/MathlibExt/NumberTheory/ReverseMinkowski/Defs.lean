/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lattices, Gaussian masses and Voronoi cells for the reverse Minkowski theorem

This file fixes the objects that the proof of the reverse Minkowski theorem of Regev and
Stephens-Davidowitz (not read; unverified) works with. Throughout, `E` is a finite-dimensional real
inner product space and a *lattice* is a discrete `ℤ`-submodule `L` of `E`, not necessarily of full
rank.

* `gaussWeight s x = exp (-π ‖x‖² / s²)` and `latticeMass s L = ∑' y : L, gaussWeight s y`,
  the Gaussian mass `ρ_s(L)` of a lattice;
* `latticeDet L`, the determinant `√(det Gram(b))` of a lattice, computed from the basis
  `Module.finBasis ℤ L`;
* `quotLattice L L'`, the orthogonal projection of `L` onto the orthogonal complement of the
  real span of `L'` (the quotient lattice `L / L'` when `L'` is a primitive sublattice);
* `IsPrimitive L L'`: `L' ≤ L` and `L` meets the real span of `L'` only in `L'`;
* `IsStable L`: `det L = 1` and `det L' ≥ 1` for every sublattice `L'` of `L`;
* `voronoiCell L`, the set of points at least as close to `0` as to every lattice point;
* `gaussMass s S = ∫_S s⁻ⁿ exp (-π ‖x‖² / s²) dx`, the Gaussian measure `γ_s(S)` of a set;
* `IsGaussIsotropic s S`: the second-moment matrix of the Gaussian weight `gaussWeight s`
  restricted to `S` is a positive multiple of the identity;
* `innerPolar K` and `ellNorm K A`, the polar body and the `ℓ`-norm of a linear map, with the
  basic facts about the polar body: it is convex, closed and contains `0`, it is symmetric when
  `K` is, and it is squeezed between balls when `K` is;
* `revMinkParam n = 10 (log n + 2)`, the parameter `t` of the theorem.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024; arXiv:1611.05979v6, Sections 2 and 4 (numbering of arXiv v6) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gaussian weight.** Let $E$ be a real inner product space, $s$ a real number and $x \in E$. The
Gaussian weight of $x$ with parameter $s$ is

$$\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}.$$

It is meant for $s \neq 0$; for $s = 0$ the convention $a/0 = 0$ gives $\rho_0(x) = 1$ for every
$x$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the definition of $\rho_s$ just before Eq. (5), stated
there for $s > 0$ (numbering of arXiv v6) (not read; unverified). -/
noncomputable def gaussWeight (s : ℝ) (x : E) : ℝ :=
  rexp (-π * ‖x‖ ^ 2 / s ^ 2)

/-- **Gaussian mass of a subgroup of an inner product space.** Let $E$ be a real inner product
space, $L \subseteq E$ a subgroup (a $\mathbb{Z}$-submodule) and $s$ a real number. The Gaussian
mass of $L$ with parameter $s$ is the sum of the Gaussian weights of its points,

$$\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}.$$

When this series is not summable, the value is $0$ by convention. For $s = 0$ the convention
$a/0 = 0$ makes every term equal to $1$, so $\rho_0(\{0\}) = 1$ and $\rho_0(L) = 0$ for
$L \neq \{0\}$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the definition of the Gaussian mass of a discrete set
just before Eq. (5), stated there for $s > 0$ (numbering of arXiv v6) (not read; unverified). -/
noncomputable def latticeMass (s : ℝ) (L : Submodule ℤ E) : ℝ :=
  ∑' y : L, gaussWeight s (y : E)

omit [InnerProductSpace ℝ E] in
/-- Let $E$ be a normed abelian group and $L' \subseteq L$ two subgroups of $E$. If $L$ is discrete
(in the topology induced from $E$), then so is $L'$. -/
theorem discreteTopology_of_le {L L' : Submodule ℤ E} (h : L' ≤ L) [hL : DiscreteTopology L] :
    DiscreteTopology L' :=
  DiscreteTopology.of_subset hL h

/-- **Determinant of a discrete subgroup of an inner product space.** Let $E$ be a
finite-dimensional real inner product space and
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, with a fixed $\mathbb{Z}$-basis $b_1, \dots, b_k$
(chosen once for each $L$). The determinant of $L$ is $\det L = \sqrt{\det G}$, where
$G = (\langle b_i, b_j\rangle)_{i,j}$ is the Gram matrix of the basis; it is $1$ for $L = \{0\}$,
whose basis is empty. A $\mathbb{Z}$-submodule that is not discrete is given the value $0$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the definition of the determinant of a lattice; the
value $1$ for the zero lattice is the convention stated in Lemma 2.4 (numbering of arXiv v6)
(not read; unverified). -/
noncomputable def latticeDet [FiniteDimensional ℝ E] (L : Submodule ℤ E) : ℝ :=
  open Classical in
  if h : DiscreteTopology L then
    haveI := h
    √(Matrix.gram ℝ (fun i ↦ (finBasis ℤ L i : E))).det
  else 0

/-- Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule. Then $\det L = \sqrt{\det G}$, where $G$ is the Gram matrix of the
$\mathbb{Z}$-basis of $L$ that the definition of the determinant of a lattice fixes: for discrete
$L$ the definition reduces to this formula. -/
theorem latticeDet_eq_sqrt_det_gram [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [h : DiscreteTopology L] :
    latticeDet L = √(Matrix.gram ℝ (fun i ↦ (finBasis ℤ L i : E))).det := by
  simp [latticeDet, h]

/-- **Primitive sublattice.** Let $E$ be a real inner product space and $L, L' \subseteq E$ two
$\mathbb{Z}$-submodules. Then $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$
that lies in the real span of $L'$ lies in $L'$; equivalently,
$L' = L \cap \operatorname{span}_{\mathbb{R}} L'$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the definition of a primitive sublattice (numbering of
arXiv v6) (not read; unverified). -/
def IsPrimitive (L L' : Submodule ℤ E) : Prop :=
  L' ≤ L ∧ ∀ x ∈ L, x ∈ Submodule.span ℝ (L' : Set E) → x ∈ L'

/-- **Quotient lattice.** Let $E$ be a finite-dimensional real inner product space, let
$L, L' \subseteq E$ be two $\mathbb{Z}$-submodules and $W = \operatorname{span}_{\mathbb{R}} L'$.
The quotient lattice $L/L'$ is the image $\pi(L)$ of $L$ under the orthogonal projection $\pi$ of
$E$ onto the orthogonal complement $W^\perp$. The definition makes sense for every $L'$; it is the
quotient lattice of the source when $L'$ is a primitive sublattice of $L$ (not read; unverified).

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.1, the definition of the quotient lattice
$\mathcal{L}/\mathcal{L}'$ for a primitive sublattice $\mathcal{L}'$ (numbering of arXiv v6)
(not read; unverified). -/
noncomputable def quotLattice [FiniteDimensional ℝ E] (L L' : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((Submodule.span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ)

/-- **Stable lattice.** Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$
a $\mathbb{Z}$-submodule. Then $L$ is stable when $\det L = 1$ and $\det L' \ge 1$ for every
$\mathbb{Z}$-submodule $L' \subseteq L$ (the zero submodule included), where $\det$ denotes the
determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). Since a submodule that is not discrete has determinant $0$, the condition $\det L = 1$
forces $L$ to be discrete.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.4, the definition of a stable lattice (numbering of arXiv
v6) (not read; unverified). -/
def IsStable [FiniteDimensional ℝ E] (L : Submodule ℤ E) : Prop :=
  latticeDet L = 1 ∧ ∀ L' : Submodule ℤ E, L' ≤ L → 1 ≤ latticeDet L'

/-- **Polar body.** Let $E$ be a real inner product space and $K \subseteq E$ any subset. The polar
body of $K$ is

$$K^\circ = \{x \in E : \langle y, x\rangle \le 1 \text{ for all } y \in K\}.$$

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4.1, the definition of the polar body just before Theorem
4.7, stated there for symmetric convex bodies (numbering of arXiv v6) (not read; unverified). -/
def innerPolar (K : Set E) : Set E :=
  {x | ∀ y ∈ K, ⟪y, x⟫ ≤ 1}

/-- Let $E$ be a real inner product space and $K \subseteq E$ any subset. Then the polar body
$K^\circ = \{u \in E : \langle z, u\rangle \le 1 \text{ for all } z \in K\}$ is convex. -/
theorem convex_innerPolar (K : Set E) : Convex ℝ (innerPolar K) := by
  intro x hx y hy a b ha hb hab z hz
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := hx z hz
  have h2 := hy z hz
  nlinarith

/-- Let $E$ be a real inner product space and $K \subseteq E$ any subset. Then the polar body
$K^\circ = \{u \in E : \langle z, u\rangle \le 1 \text{ for all } z \in K\}$ contains $0$. -/
theorem zero_mem_innerPolar (K : Set E) : (0 : E) ∈ innerPolar K := fun z _ ↦ by simp

/-- Let $E$ be a real inner product space and $K \subseteq E$ any subset. Then the polar body
$K^\circ = \{u \in E : \langle z, u\rangle \le 1 \text{ for all } z \in K\}$ is closed. -/
theorem isClosed_innerPolar (K : Set E) : IsClosed (innerPolar K) := by
  have : innerPolar K = ⋂ k ∈ K, {y : E | ⟪k, y⟫ ≤ 1} := by
    ext y; simp [innerPolar]
  rw [this]
  exact isClosed_biInter fun k _ ↦ isClosed_le (by fun_prop) continuous_const

/-- Let $E$ be a real inner product space and $K \subseteq E$ a subset with $-z \in K$ for every
$z \in K$. If $y$ lies in the polar body
$K^\circ = \{u \in E : \langle z, u\rangle \le 1 \text{ for all } z \in K\}$, then so does $-y$. -/
theorem neg_mem_innerPolar {K : Set E} (hK : ∀ z ∈ K, -z ∈ K) {y : E} (hy : y ∈ innerPolar K) :
    -y ∈ innerPolar K := by
  intro z hz
  rw [inner_neg_right, ← inner_neg_left]
  exact hy _ (hK z hz)

/-- Let $E$ be a real inner product space, $R > 0$, and $K \subseteq E$ a subset of the closed ball
$\{z : \lVert z\rVert \le R\}$. Then the open ball $\{x : \lVert x\rVert < 1/R\}$ is contained in
the polar body $K^\circ = \{u \in E : \langle z, u\rangle \le 1 \text{ for all } z \in K\}$. -/
theorem ball_subset_innerPolar {K : Set E} {R : ℝ} (hR : 0 < R)
    (hK : K ⊆ Metric.closedBall 0 R) : Metric.ball (0 : E) R⁻¹ ⊆ innerPolar K := by
  intro y hy z hz
  have hz' : ‖z‖ ≤ R := by simpa using hK hz
  have hy' : ‖y‖ < R⁻¹ := by simpa using hy
  calc ⟪z, y⟫ ≤ ‖z‖ * ‖y‖ := real_inner_le_norm _ _
    _ ≤ R * R⁻¹ := mul_le_mul hz' hy'.le (norm_nonneg _) hR.le
    _ = 1 := mul_inv_cancel₀ hR.ne'

/-- Let $E$ be a real inner product space, $R > 0$, and $K \subseteq E$ a subset of the closed ball
$\{z : \lVert z\rVert \le R\}$. Then the polar body
$K^\circ = \{u \in E : \langle z, u\rangle \le 1 \text{ for all } z \in K\}$ is a neighborhood of
$0$. -/
theorem innerPolar_mem_nhds_zero {K : Set E} {R : ℝ} (hR : 0 < R)
    (hK : K ⊆ Metric.closedBall 0 R) : innerPolar K ∈ nhds (0 : E) :=
  Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.2 hR)) (ball_subset_innerPolar hR hK)

/-- Let $E$ be a real inner product space, $r > 0$, and $K \subseteq E$ a subset that contains the
open ball $\{x : \lVert x\rVert < r\}$. Then the polar body
$K^\circ = \{u \in E : \langle z, u\rangle \le 1 \text{ for all } z \in K\}$ is contained in the
closed ball $\{x : \lVert x\rVert \le 1/r\}$. -/
theorem innerPolar_subset_closedBall {K : Set E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ⊆ K) : innerPolar K ⊆ Metric.closedBall (0 : E) r⁻¹ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hcon
  replace hcon := not_le.1 hcon
  have hw0 : 0 < ‖w‖ := lt_trans (inv_pos.2 hr) hcon
  set s := (‖w‖⁻¹ + r) / 2 with hsdef
  have hs1 : s < r := by
    have h1 : ‖w‖⁻¹ < r := (inv_lt_comm₀ hw0 hr).2 hcon
    linarith
  have hs2 : ‖w‖⁻¹ < s := by
    have h1 : ‖w‖⁻¹ < r := (inv_lt_comm₀ hw0 hr).2 hcon
    linarith
  have hspos : 0 < s := lt_trans (inv_pos.2 hw0) hs2
  have hk : (s / ‖w‖) • w ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hspos hw0), div_mul_cancel₀ _ hw0.ne']
    exact hs1
  have h2 := hw _ hk
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  have e : s / ‖w‖ * ‖w‖ ^ 2 = s * ‖w‖ := by field_simp
  have h3 : 1 < s * ‖w‖ := by
    have := mul_lt_mul_of_pos_right hs2 hw0
    rwa [inv_mul_cancel₀ hw0.ne'] at this
  linarith

/-- **Voronoi cell.** Let $E$ be a real inner product space and $L \subseteq E$ a
$\mathbb{Z}$-submodule. The Voronoi cell of $L$ is

$$\mathcal{V}(L) = \{x \in E : \langle x, y\rangle \le \lVert y\rVert^2/2
\text{ for all } y \in L\},$$

the points of $E$ whose distance to $0$ is at most their distance to each point of $L$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.5, the definition of the Voronoi cell (numbering of arXiv
v6) (not read; unverified). -/
def voronoiCell (L : Submodule ℤ E) : Set E :=
  {x | ∀ y ∈ L, ⟪x, y⟫ ≤ ‖y‖ ^ 2 / 2}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian measure with parameter $s$.** Let $E$ be a real inner product space of finite
dimension $n$, with its volume measure (Lebesgue measure in orthonormal coordinates), let
$S \subseteq E$ be any subset and $s$ a real number. The Gaussian measure of $S$ is

$$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx;$$

for $s > 0$ it is the integral of $e^{-\pi \lVert x\rVert^2}$ over $S/s = \{x/s : x \in S\}$. For a
set $S$ that is not measurable, the integral is the one over a measurable hull of $S$. Only $s > 0$
is meaningful: with the conventions $a/0 = 0$ and $0^{-1} = 0$, the value is $0$ for $s = 0$ when
$n \ge 1$, and for $s < 0$ it is $(-1)^n$ times the value for $-s$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4, the definition of $\gamma_s$ just before Lemma 4.1,
stated there for $s > 0$ and measurable $S$ as the integral over $S/s$ (numbering of arXiv v6)
(not read; unverified). -/
noncomputable def gaussMass (s : ℝ) (S : Set E) : ℝ :=
  ∫ x in S, (s ^ finrank ℝ E)⁻¹ * gaussWeight s x

/-- **Isotropic Gaussian position.** Let $E$ be a finite-dimensional real inner product space, with
its volume measure, let $S \subseteq E$ be a subset and $s$ a real number. Then $S$ is in isotropic
Gaussian position for the parameter $s$ when there is $\alpha > 0$ with

$$\int_S e^{-\pi \lVert x\rVert^2/s^2} \langle x, u\rangle \langle x, v\rangle\,dx
= \alpha \langle u, v\rangle$$

for all $u, v \in E$: the second-moment matrix of the Gaussian weight on $S$ is a positive multiple
of the identity. For $s > 0$ the substitution $x = sy$ turns this into the condition of the source,
where the $\alpha$ of this definition is $s^{n+2}$ times the source's constant and $n = \dim E$
(not read; unverified). Only $s \neq 0$ is meaningful: for $s = 0$ the convention $a/0 = 0$ makes
the weight equal to $1$, and an integrand that is not integrable, which can only occur for $s = 0$,
has integral $0$ by convention.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4.1, the definition of isotropic Gaussian position at the
start of the section (numbering of arXiv v6) (not read; unverified). -/
def IsGaussIsotropic (s : ℝ) (S : Set E) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ u v : E, ∫ x in S, gaussWeight s x * (⟪x, u⟫ * ⟪x, v⟫) = α * ⟪u, v⟫

/-- **The $\ell$-norm of a linear map with respect to a body.** Let $E$ be a finite-dimensional real
inner product space, with its volume measure, let $K \subseteq E$ be a subset and $A : E \to E$ a
linear map. Write $\lVert z\rVert_K = \inf\{r > 0 : z \in rK\}$ for the gauge of $K$, with the
convention that it is $0$ at the points $z$ that lie in no dilate $rK$ with $r > 0$. The $\ell$-norm
of $A$ with respect to $K$ is

$$\ell_K(A) = \Big(\int_E \lVert Ax\rVert_K^2\, e^{-\pi \lVert x\rVert^2}\,dx\Big)^{1/2},$$

where the integral is taken to be $0$ when the integrand is not integrable.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4.1, the definitions of $\lVert \cdot \rVert_K$ and $\ell_K$
just before Theorem 4.7, stated there for symmetric convex bodies $K$ (numbering of arXiv v6)
(not read; unverified). -/
noncomputable def ellNorm (K : Set E) (A : E →L[ℝ] E) : ℝ :=
  √(∫ x, gauge K (A x) ^ 2 * rexp (-π * ‖x‖ ^ 2))

/-- **The parameter of the reverse Minkowski theorem.** For a natural number $n$, the parameter is
$t_n = 10(\log n + 2)$, with the natural logarithm; the convention $\log 0 = 0$ gives $t_0 = 20$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, the parameter $t$ in the statement of Theorem 1.2 (numbering of
arXiv v6) (not read; unverified). -/
noncomputable def revMinkParam (n : ℕ) : ℝ :=
  10 * (Real.log n + 2)

end MathlibExt.GeometryOfNumbers
