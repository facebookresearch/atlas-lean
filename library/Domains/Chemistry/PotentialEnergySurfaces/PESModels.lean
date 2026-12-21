/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.MorseTheorySharedDefs

/-!
# Potential energy surfaces: transition states, steepest descent and conical intersections

Notions shared by the statements on potential energy surfaces over $\mathbb R^m$ (mass-weighted
or internal nuclear coordinates): transition states and transition vectors, steepest-descent
curves and curves that leave a point along a direction, local level-set charts and embedded
submanifolds of a given codimension, the linear coupling forms of a twofold eigenvalue of a
family of real symmetric matrices and transverse conical intersections, coordinates on the space
of real symmetric matrices, and matrices with a repeated eigenvalue.

The critical points, Hessians and Morse indices are those of the library's shared Morse-theory
definitions, applied to $\mathbb R^m$ as a manifold modelled on itself.
-/

@[expose] public section

namespace Domains.Chemistry.PotentialEnergySurfaces

open Filter Topology Matrix MathlibExt.Geometry.MorseTheoryShared
open scoped Manifold

section Critical

variable {m : ℕ}

/-- **Transition state.** A point $x^\ast\in\mathbb R^m$ is a transition state of a potential
$V:\mathbb R^m\to\mathbb R$ when it is a nondegenerate critical point of $V$ (the derivative
$DV(x^\ast)$ vanishes and the second derivative $D^2V(x^\ast)$ is a nondegenerate bilinear
form) whose Morse index, the largest dimension of a subspace of $\mathbb R^m$ on which
$D^2V(x^\ast)$ is negative definite, equals $1$. The derivative of a function at a point where it
is not differentiable is taken to be $0$.

Source: J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press
(1963), Part I, §2 (nondegenerate critical points and the index of a bilinear form)
(not read; unverified); J. N. Murrell and K. J. Laidler, *Symmetries of activated complexes*,
Transactions of the Faraday Society 64 (1968) (abstract, p. 371), where each activated state is the
lowest pass between a pair of valleys, <https://doi.org/10.1039/tf9686400371>. -/
def IsTransitionState (V : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Prop :=
  IsNondegenerateCritical 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x ∧
    morseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x = 1

/-- **Transition vector.** A vector $v\in\mathbb R^m$ is a transition vector of a potential $V$ at
$x$ when $\|v\|=1$ and $v$ is an eigenvector of the Hessian of $V$ at $x$ for a negative
eigenvalue: for some $\mu<0$, $D^2V(x)[v,w]=\mu\,\langle v,w\rangle$ for every $w\in\mathbb R^m$,
with the Euclidean inner product.

Source: R. E. Stanton and J. W. McIver, *Group theoretical selection rules for the transition
states of chemical reactions*, Journal of the American Chemical Society 97 (1975), p. 3632
(not read; unverified), <https://doi.org/10.1021/ja00846a012>. -/
def IsTransitionVector (V : EuclideanSpace ℝ (Fin m) → ℝ) (x v : EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ‖v‖ = 1 ∧ ∃ μ : ℝ, μ < 0 ∧ ∀ w : EuclideanSpace ℝ (Fin m),
    localHessian 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) V x ![v, w] = μ * inner ℝ v w

end Critical

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Steepest-descent curve.** A curve $\gamma:\mathbb R\to E$ in a real Hilbert space is a
steepest-descent curve of $V:E\to\mathbb R$ in the set $U$ on the time set $I$ when, for every
$t\in I$, $\gamma(t)\in U$ and $\gamma'(t)=-\nabla V(\gamma(t))$. The gradient of a function that
is not differentiable at a point is taken to be $0$ there.

Source: P. Pechukas, *On simple saddle points of a potential surface, the conservation of
nuclear symmetry along paths of steepest descent, and the symmetry of transition states*, The
Journal of Chemical Physics 64 (1976) (abstract, p. 1516), <https://doi.org/10.1063/1.432370>. -/
def IsSteepestDescentOn (V : E → ℝ) (U : Set E) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (-gradient V (γ t)) t

end Gradient

section Leaving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Leaving a point along a direction.** A curve $\gamma:\mathbb R\to E$ leaves the point
$x^\ast$ along the vector $v$ on the time set $I$ when $\gamma(t)\ne x^\ast$ for $t\in I$,
$\gamma(t)\to x^\ast$ as $t\to-\infty$, and the unit secant
$\|\gamma(t)-x^\ast\|^{-1}(\gamma(t)-x^\ast)$ tends to $v$ as $t\to-\infty$.

Source: derived here. -/
def LeavesAlong (xstar v : E) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  (∀ t ∈ I, γ t ≠ xstar) ∧ Tendsto γ atBot (𝓝 xstar) ∧
    Tendsto (fun t => ‖γ t - xstar‖⁻¹ • (γ t - xstar)) atBot (𝓝 v)

end Leaving

section Submanifold

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Level-set chart.** Near the point $p$ of a real normed space $X$, the set $S$ is the zero set
of a $C^k$ submersion to $\mathbb R^c$: there are an open set $O\ni p$ and a map
$F:X\to\mathbb R^c$, of class $C^k$ on $O$ with surjective derivative at every point of $O$, such
that $S\cap O=\{x\in O : F(x)=0\}$. The point $p$ need not lie in $S$.

Source: J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
Springer (2013), Corollary 5.14 and Proposition 5.16 (not read; unverified),
<https://doi.org/10.1007/978-1-4419-9982-5>. -/
def IsLevelSetChartAt (k : WithTop ℕ∞) (S : Set X) (c : ℕ) (p : X) : Prop :=
  ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ ∃ F : X → EuclideanSpace ℝ (Fin c),
    ContDiffOn ℝ k F O ∧ (∀ x ∈ O, Function.Surjective (fderiv ℝ F x)) ∧
    S ∩ O = {x ∈ O | F x = 0}

/-- **Embedded submanifold of codimension $c$.** A set $S$ in a real normed space is an embedded
$C^k$ submanifold of codimension $c$ when it has a level-set chart, of class $C^k$ and with values
in $\mathbb R^c$, at each of its points. The empty set is such a submanifold for every $c$.

Source: J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
Springer (2013), Proposition 5.16 (not read; unverified),
<https://doi.org/10.1007/978-1-4419-9982-5>. -/
def IsEmbeddedSubmanifoldOfCodim (k : WithTop ℕ∞) (S : Set X) (c : ℕ) : Prop :=
  ∀ p ∈ S, IsLevelSetChartAt k S c p

/-- **Linear vibronic coupling entry.** For a family $H$ of real $n\times n$ matrices on $X$, a
point $p$, vectors $u_0,u_1\in\mathbb R^n$ and a displacement $q\in X$, the entry
$h_{ij}(q)=u_i\cdot\big(DH(p)[q]\,u_j\big)$ for $i,j\in\{0,1\}$, with the dot product of
$\mathbb R^n$. The derivative of a family that is not differentiable at $p$ is taken to be $0$.

Source: J. Rawlinson, *Eigenvalue crossings in equivariant families of matrices*,
arXiv:2410.18068v1 (2024), §2, p. 3 (the local map to $\mathbb R^2$ whose zero set is the
degeneracy set); E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical
Chemistry 41 (1937) (not read; unverified), <https://doi.org/10.1021/j150379a010>. -/
noncomputable def couplingEntry {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (i j : Fin 2) (q : X) : ℝ :=
  u i ⬝ᵥ (Matrix.of (fderiv ℝ H p q) *ᵥ u j)

/-- **Mean shift of a twofold level.** With the coupling entries $h_{ij}$ of the family $H$ at $p$
for the vectors $u_0,u_1$, the linear form $s(q)=\tfrac12\big(h_{00}(q)+h_{11}(q)\big)$.

Source: E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41
(1937) (not read; unverified), <https://doi.org/10.1021/j150379a010>. -/
noncomputable def conicalShift {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (q : X) : ℝ :=
  (couplingEntry H p u 0 0 q + couplingEntry H p u 1 1 q) / 2

/-- **First splitting form of a twofold level.** With the coupling entries $h_{ij}$ of the family
$H$ at $p$ for the vectors $u_0,u_1$, the linear form
$\ell_1(q)=\tfrac12\big(h_{00}(q)-h_{11}(q)\big)$.

Source: E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41
(1937) (not read; unverified), <https://doi.org/10.1021/j150379a010>. -/
noncomputable def conicalForm₁ {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (q : X) : ℝ :=
  (couplingEntry H p u 0 0 q - couplingEntry H p u 1 1 q) / 2

/-- **Second splitting form of a twofold level.** With the coupling entries $h_{ij}$ of the family
$H$ at $p$ for the vectors $u_0,u_1$, the linear form $\ell_2(q)=h_{01}(q)$.

Source: E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41
(1937) (not read; unverified), <https://doi.org/10.1021/j150379a010>. -/
noncomputable def conicalForm₂ {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) (q : X) : ℝ :=
  couplingEntry H p u 0 1 q

/-- **Orthonormal eigenpair.** The vectors $u_0,u_1\in\mathbb R^n$ are orthonormal for the dot
product, $u_i\cdot u_j=\delta_{ij}$, and both are eigenvectors of the real matrix $A$ for the
eigenvalue $e$: $Au_i=e\,u_i$.

Source: derived here. -/
def IsOrthonormalEigenpair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : ℝ)
    (u : Fin 2 → Fin n → ℝ) : Prop :=
  (∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧ ∀ i, A *ᵥ u i = e • u i

/-- **Independent splitting forms.** The splitting forms $\ell_1,\ell_2$ of the family $H$ at $p$
for the vectors $u_0,u_1$ are linearly independent linear forms on $X$: if
$a\,\ell_1(q)+b\,\ell_2(q)=0$ for every $q\in X$, then $a=b=0$.

Source: J. Rawlinson, *Eigenvalue crossings in equivariant families of matrices*,
arXiv:2410.18068v1 (2024), §2, p. 3 (transversality of the local map to $\mathbb R^2$); E. Teller,
*The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41 (1937)
(not read; unverified), <https://doi.org/10.1021/j150379a010>. -/
def ConicalFormsIndependent {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X)
    (u : Fin 2 → Fin n → ℝ) : Prop :=
  ∀ a b : ℝ, (∀ q : X, a * conicalForm₁ H p u q + b * conicalForm₂ H p u q = 0) →
    a = 0 ∧ b = 0

/-- **Transverse conical intersection.** The family $H$ of real $n\times n$ matrices on $X$ has a
transverse conical intersection at $p$ for the eigenvalue $e$ when $e$ is a root of multiplicity
exactly $2$ of the characteristic polynomial of $H(p)$ and, for some orthonormal eigenvectors
$u_0,u_1$ of $H(p)$ for $e$, the splitting forms $\ell_1,\ell_2$ of $H$ at $p$ are linearly
independent. Symmetry of $H(p)$ is not part of the condition.

Source: E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41
(1937) (not read; unverified), <https://doi.org/10.1021/j150379a010>; J. Rawlinson, *Eigenvalue
crossings in equivariant families of matrices*, arXiv:2410.18068v1 (2024), §2, p. 3. -/
def IsTransverseConicalIntersectionAt {n : ℕ} (H : X → Fin n → Fin n → ℝ) (p : X) (e : ℝ) :
    Prop :=
  Polynomial.rootMultiplicity e (Matrix.of (H p)).charpoly = 2 ∧
    ∃ u : Fin 2 → Fin n → ℝ, IsOrthonormalEigenpair (Matrix.of (H p)) e u ∧
      ConicalFormsIndependent H p u

end Submanifold

section Matrices

/-- **Coordinates on real symmetric matrices.** The real vector space of families
$(a_{ij})_{i\le j}$ of reals indexed by pairs $i\le j$ in $\{0,\dots,n-1\}$, which parametrizes the
real symmetric $n\times n$ matrices by their entries on and above the diagonal; it has dimension
$n(n+1)/2$, and its norm is the supremum of the absolute values of the entries.

Source: derived here. -/
abbrev SymCoords (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ

/-- **The symmetric matrix of a coordinate family.** The real symmetric $n\times n$ matrix whose
$(i,j)$ entry is $a_{ij}$ for $i\le j$ and $a_{ji}$ for $i>j$.

Source: derived here. -/
def symMatrixOfCoords {n : ℕ} (a : SymCoords n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), (le_total i j).resolve_left h⟩

/-- **Repeated eigenvalue.** A square matrix $A$ over a field $K$ has a repeated eigenvalue when
some $\mu\in K$ is a root of multiplicity at least $2$ of its characteristic polynomial.

Source: J. Rawlinson, *Eigenvalue crossings in equivariant families of matrices*,
arXiv:2410.18068v1 (2024), §2, p. 3, crediting J. von Neumann and E. P. Wigner, *Über das
Verhalten von Eigenwerten bei adiabatischen Prozessen*, Physikalische Zeitschrift 30 (1929). -/
def HasRepeatedEigenvalue {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ μ : K, 2 ≤ Polynomial.rootMultiplicity μ A.charpoly

end Matrices

end Domains.Chemistry.PotentialEnergySurfaces
