/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.MvPolynomial.Stable
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace WantedExt.Probability.StronglyRayleighWanted

/-- **Strongly Rayleigh law definitions.** A package of the following definitions and
specifications. Subsets of a finite or countable set $E$ are identified with their Boolean
characteristic functions and equipped with the product $\sigma$-algebra; in particular, each
membership event is measurable. For a finite $E$ and a probability measure $\mu$, its generating
polynomial satisfies
$g_\mu(z)=\int z^S\,d\mu(S)=\sum_{S\subseteq E}\mu(\{S\})z^S$, where
$z^S=\prod_{i\in S}z_i$. This gives a bijection between probability measures on $2^E$ and
multi-affine polynomials with nonnegative real coefficients and value $1$ at the all-ones vector.
The measure $\mu$ is strongly Rayleigh exactly when $g_\mu$ is real stable: its coefficients are
real and it does not vanish when every coordinate has positive imaginary part. For countable
$E$, $\mu$ is strongly Rayleigh exactly when every finite marginal is strongly Rayleigh.

For a complex kernel $Q$ on a finite or countable $E$, $\mu$ is determinantal with kernel $Q$
exactly when it is a probability measure and, for every finite $A\subseteq E$,
$\mu(\{S:A\subseteq S\})=\det(Q\restriction A)$, with equality in $\mathbb C$ after embedding
the probability into $\mathbb C$. A bounded operator $Q$ on the complex Hilbert space
$\ell^2(E)$ is a positive contraction exactly when it is self-adjoint and
$0\le\operatorname{Re}\langle Qu,u\rangle\le\operatorname{Re}\langle u,u\rangle$ for every $u$.

For a countable group $\Gamma$ acting on $E$, a kernel $K$ is invariant exactly when
$K(\gamma x,\gamma y)=K(x,y)$ for all $\gamma,x,y$. For actions on measurable spaces $X,Y$,
equivariance means $\phi(\gamma x)=\gamma\phi(x)$, and an equivariant map is a factor exactly
when it is measurable. A measure $\nu$ is a factor of $\mu$ exactly when
$\nu=\phi_*\mu$ for such a factor. A measure is invariant exactly when
$\mu(\gamma B)=\mu(B)$ for every measurable $B$ and every $\gamma$.
Finally, for the left multiplication action on $E=\Gamma$, a law on $2^\Gamma$ is a factor of
IID exactly when it is the push-forward of the product of Lebesgue probability measures on
$[0,1]^\Gamma$ under a measurable equivariant map. The induced action on configurations is
$(\gamma\omega)(x)=\omega(\gamma^{-1}x)$.

Sources: J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of
polynomials*, J. Amer. Math. Soc. 22 (2009), §2.1 and Definitions 2.9, 2.10, 2.13;
R. Lyons, *Determinantal probability measures*, Publ. Math. Inst. Hautes Études Sci. 98 (2003),
§§1, 8; R. Lyons, *Determinantal probability: basic properties and conjectures*, ICM 2014, §5;
R. Lyons, *Factors of IID on trees*, Combin. Probab. Comput. 26 (2017), §1. -/
structure LawDefinitions where
  generatingPolynomial (E : Type) [Fintype E] [DecidableEq E]
    (μ : Measure (E → Bool)) : MvPolynomial E ℂ
  generatingPolynomial_eq (E : Type) [Fintype E] [DecidableEq E]
    (μ : Measure (E → Bool)) (hμ : IsProbabilityMeasure μ) :
    generatingPolynomial E μ =
      ∑ s : E → Bool, MvPolynomial.C ((μ {s}).toReal : ℂ) *
        ∏ i : E, if s i then MvPolynomial.X i else 1
  generatingPolynomial_eval (E : Type) [Fintype E] [DecidableEq E]
    (μ : Measure (E → Bool)) (hμ : IsProbabilityMeasure μ) (z : E → ℂ) :
    MvPolynomial.eval z (generatingPolynomial E μ) =
      ∫ s : E → Bool, (∏ i : E, if s i then z i else 1) ∂μ
  generatingPolynomial_correspondence (E : Type) [Fintype E] [DecidableEq E] :
    Function.Injective (fun μ : ProbabilityMeasure (E → Bool) ↦
      generatingPolynomial E (μ : Measure (E → Bool))) ∧
    ∀ p : MvPolynomial E ℂ,
      ((∀ i, p.degreeOf i ≤ 1) ∧
        (∀ d, (p.coeff d).im = 0 ∧ 0 ≤ (p.coeff d).re) ∧
        MvPolynomial.eval (fun _ ↦ (1 : ℂ)) p = 1) ↔
      ∃ μ : ProbabilityMeasure (E → Bool),
        generatingPolynomial E (μ : Measure (E → Bool)) = p
  finiteStronglyRayleigh (E : Type) [Fintype E] [DecidableEq E]
    (μ : Measure (E → Bool)) : Prop
  finiteStronglyRayleigh_iff (E : Type) [Fintype E] [DecidableEq E]
    (μ : Measure (E → Bool)) :
    finiteStronglyRayleigh E μ ↔
      IsProbabilityMeasure μ ∧ (generatingPolynomial E μ).IsRealStable
  stronglyRayleigh (E : Type) [Countable E] [DecidableEq E]
    (μ : Measure (E → Bool)) : Prop
  stronglyRayleigh_iff (E : Type) [Countable E] [DecidableEq E]
    (μ : Measure (E → Bool)) :
    stronglyRayleigh E μ ↔ IsProbabilityMeasure μ ∧
      ∀ A : Finset E,
        finiteStronglyRayleigh A (μ.map (fun s (i : A) ↦ s i))
  membership_measurable (E : Type) [Countable E] (i : E) :
    MeasurableSet {s : E → Bool | s i = true}
  determinantal (E : Type) [Countable E] [DecidableEq E]
    (μ : Measure (E → Bool)) (Q : Matrix E E ℂ) : Prop
  determinantal_iff (E : Type) [Countable E] [DecidableEq E]
    (μ : Measure (E → Bool)) (Q : Matrix E E ℂ) :
    determinantal E μ Q ↔ IsProbabilityMeasure μ ∧
      ∀ A : Finset E,
        ((μ {s : E → Bool | ∀ i ∈ A, s i = true}).toReal : ℂ) =
          Matrix.det (Q.submatrix (fun i : A ↦ (i : E)) (fun i : A ↦ (i : E)))
  positiveContraction (E : Type) [Countable E]
    (Q : lp (fun _ : E ↦ ℂ) 2 →L[ℂ] lp (fun _ : E ↦ ℂ) 2) : Prop
  positiveContraction_iff (E : Type) [Countable E]
    (Q : lp (fun _ : E ↦ ℂ) 2 →L[ℂ] lp (fun _ : E ↦ ℂ) 2) :
    positiveContraction E Q ↔ IsSelfAdjoint Q ∧
      ∀ u : lp (fun _ : E ↦ ℂ) 2,
        0 ≤ (inner ℂ (Q u) u).re ∧ (inner ℂ (Q u) u).re ≤ (inner ℂ u u).re
  kernelInvariant (Γ E : Type) [Group Γ] [Countable Γ] [Countable E]
    [MulAction Γ E] (K : Matrix E E ℂ) : Prop
  kernelInvariant_iff (Γ E : Type) [Group Γ] [Countable Γ] [Countable E]
    [MulAction Γ E] (K : Matrix E E ℂ) :
    kernelInvariant Γ E K ↔ ∀ (γ : Γ) (x y : E), K (γ • x) (γ • y) = K x y
  factor (Γ X Y : Type) [Group Γ] [Countable Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] (φ : MulActionHom (@id Γ) X Y) : Prop
  factor_iff (Γ X Y : Type) [Group Γ] [Countable Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] (φ : MulActionHom (@id Γ) X Y) :
    factor Γ X Y φ ↔ Measurable φ
  factorLaw (Γ X Y : Type) [Group Γ] [Countable Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : Prop
  factorLaw_iff (Γ X Y : Type) [Group Γ] [Countable Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) :
    factorLaw Γ X Y μ ν ↔
      ∃ φ : MulActionHom (@id Γ) X Y, factor Γ X Y φ ∧ μ.map φ = ν
  invariantMeasure (Γ X : Type) [Group Γ] [Countable Γ] [MulAction Γ X]
    [MeasurableSpace X] (μ : Measure X) : Prop
  invariantMeasure_iff (Γ X : Type) [Group Γ] [Countable Γ] [MulAction Γ X]
    [MeasurableSpace X] (μ : Measure X) :
    invariantMeasure Γ X μ ↔
      ∀ (γ : Γ) (B : Set X), MeasurableSet B → μ ((fun x ↦ γ • x) '' B) = μ B
  factorOfIID (Γ : Type) [Group Γ] [Countable Γ] (μ : Measure (Γ → Bool)) : Prop
  factorOfIID_iff (Γ : Type) [Group Γ] [Countable Γ] (μ : Measure (Γ → Bool)) :
    factorOfIID Γ μ ↔ ∃ φ : (Γ → unitInterval) → (Γ → Bool),
      Measurable φ ∧
      (∀ (γ : Γ) (ω : Γ → unitInterval) (x : Γ),
        φ (fun y ↦ ω (γ⁻¹ * y)) x = φ ω (γ⁻¹ * x)) ∧
      (Measure.infinitePi (fun _ : Γ ↦ (volume : Measure unitInterval))).map φ = μ

/-- **Strongly Rayleigh laws.** The requested data consist of generating polynomials and
law predicates with the following specifications. For finite $E$ and a probability measure
$\mu$ on $2^E$,
$g_\mu(z)=\int z^S\,d\mu(S)=\sum_{S\subseteq E}\mu(\{S\})\prod_{i\in S}z_i$.
The map $\mu\mapsto g_\mu$ is injective, and its image consists exactly of multi-affine
polynomials with nonnegative real coefficients and $g_\mu(\mathbf 1)=1$. A finite law is
strongly Rayleigh exactly when its generating polynomial has real coefficients and does not
vanish whenever all input coordinates have positive imaginary part. For countable $E$, a law
is strongly Rayleigh exactly when every finite marginal is strongly Rayleigh. The law
predicates include the requirement that the measure be a probability measure, and subsets
are represented by Boolean configurations with their product $\sigma$-algebra, so every
membership event is measurable.

A law is determinantal with complex kernel $Q$ exactly when
$\mathbb P[A\subseteq S]=\det(Q\restriction A)$ for every finite $A\subseteq E$.
A bounded operator $Q$ on $\ell^2(E)$ is a positive contraction exactly when it is
self-adjoint and
$0\le\operatorname{Re}\langle Qu,u\rangle\le\operatorname{Re}\langle u,u\rangle$
for every $u$. Here $E$ is finite or countable.

For a countable group $\Gamma$, kernel invariance means
$K(\gamma x,\gamma y)=K(x,y)$; equivariance means
$\phi(\gamma x)=\gamma\phi(x)$; factors are measurable equivariant maps; factor laws are
their push-forward measures; and measure invariance means $\mu(\gamma B)=\mu(B)$ for
every measurable $B$. A law on $2^\Gamma$ is a factor of IID exactly when it is a measurable
equivariant push-forward of the Lebesgue product probability measure on $[0,1]^\Gamma$,
with the left multiplication action inducing
$(\gamma\omega)(x)=\omega(\gamma^{-1}x)$ on configurations.

Sources: J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of
polynomials* (2009), §2.1 and Definitions 2.9, 2.10, 2.13; R. Lyons,
*Determinantal probability measures* (2003), §§1, 8; R. Lyons,
*Determinantal probability: basic properties and conjectures* (2014), §5; R. Lyons,
*Factors of IID on trees* (2017), §1. -/
def_wanted stronglyRayleighLaws : LawDefinitions

end WantedExt.Probability.StronglyRayleighWanted
