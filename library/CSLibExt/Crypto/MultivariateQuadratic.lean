/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Multivariate Quadratic (MQ) problem

A quadratic map from $F^n$ to $F^m$ is a family of $m$ polynomials in $n$ variables over a field
$F$, each of total degree at most two. Over a finite field there are finitely many such maps.
`MultivariateQuadratic.multivariateQuadratic` packages the MQ problem: its decision predicate,
its search relation and its random-instance law.
-/

@[expose] public section

namespace MultivariateQuadratic

open scoped BigOperators ENNReal

/-- A quadratic map from $F^n$ to $F^m$: a family of $m$ polynomials in the $n$ variables
$x_0, \dots, x_{n-1}$ over $F$, each of total degree at most two. Constant and linear
polynomials are included. -/
def QuadraticMap (F : Type*) [Field F] (n m : ℕ) :=
  { P : Fin m → MvPolynomial (Fin n) F // ∀ k, (P k).totalDegree ≤ 2 }

/-- The value $P(x) \in F^m$ of a quadratic map $P$ at a point $x \in F^n$: coordinate $k$ is
the polynomial $P_k$ evaluated at $x$. -/
def evaluate {F : Type*} [Field F] {n m : ℕ}
    (P : QuadraticMap F n m) (x : Fin n → F) : Fin m → F :=
  fun k => MvPolynomial.eval x (P.val k)

/-- Over a finite field there are finitely many quadratic maps from $F^n$ to $F^m$. -/
instance instFiniteQuadraticMap (F : Type*) [Field F] [Finite F] (n m : ℕ) :
    Finite (QuadraticMap F n m) :=
  haveI : Finite (MvPolynomial.restrictTotalDegree (Fin n) F 2) := Module.finite_of_finite F
  haveI : Finite { p : MvPolynomial (Fin n) F // p.totalDegree ≤ 2 } :=
    Finite.of_equiv _ (Equiv.subtypeEquivRight fun p =>
      MvPolynomial.mem_restrictTotalDegree (Fin n) 2 p)
  Finite.of_equiv (Fin m → { p : MvPolynomial (Fin n) F // p.totalDegree ≤ 2 })
    (Equiv.subtypePiEquivPi (β := fun _ : Fin m => MvPolynomial (Fin n) F)
      (p := fun _ p => p.totalDegree ≤ 2)).symm

/-- The zero map is a quadratic map, so the type is nonempty. -/
instance instNonemptyQuadraticMap (F : Type*) [Field F] (n m : ℕ) :
    Nonempty (QuadraticMap F n m) :=
  ⟨⟨fun _ => 0, fun _ => by simp⟩⟩

open scoped Classical in
/-- **Multivariate Quadratic (MQ) problem over a finite field.** For a finite field
$F$ of order $q$ and positive integers $n,m$, an input map is a family of $m$
polynomials in $n$ variables of total degree at most two, including constant and
linear polynomials. The problem consists of a decision predicate $D$, a search
relation $S$ on targets promised to be in the image, and a random-instance law $μ$.
Its defining conditions are $D(P,y) ↔ ∃ x, P(x)=y$ and
$S(P,y)=\{x ∈ F^n \mid P(x)=y\}$: every satisfying preimage is a valid search output.
The law $μ$ samples $P$ and $s ∈ F^n$ uniformly and independently and returns
$(P,P(s))$. Equivalently, $μ(P,y)$ is the sum over seeds $s$ with $P(s)=y$ of
$1/(|\mathrm{QuadraticMap}(F,n,m)|\cdot q^n)$. The arguments $0 < n$ and $0 < m$ record
the standing assumption that $n$ and $m$ are positive.

Sources: J. Patarin and L. Goubin, *Trapdoor One-Way Permutations and Multivariate
Polynomials*, ICICS 1997, LNCS 1334, Springer, 1997, pp. 356-368, Section 2,
[DOI 10.1007/BFb0028491](https://doi.org/10.1007/BFb0028491) (not read; unverified);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman, 1979, Appendix A7.2, Problem AN9 (Algebraic Equations
over GF[2]) (not read; unverified), for the decision problem over the two-element field.
The formula for $μ(P,y)$ as a sum over seeds is this definition's convention. -/
noncomputable def multivariateQuadratic (F : Type*) [Field F] [Fintype F]
    (n m : ℕ) (_hn : 0 < n) (_hm : 0 < m) :
    { MQ : ((QuadraticMap F n m → (Fin m → F) → Prop) ×
        (∀ P : QuadraticMap F n m,
          { y : Fin m → F // ∃ x : Fin n → F, evaluate P x = y } →
            Set (Fin n → F))) × PMF (QuadraticMap F n m × (Fin m → F)) //
      (∀ P y, MQ.1.1 P y ↔ ∃ x : Fin n → F, evaluate P x = y) ∧
      (∀ P y x, x ∈ MQ.1.2 P y ↔ evaluate P x = y.val) ∧
      (∀ P y, MQ.2 (P, y) = ∑ s : Fin n → F,
        if evaluate P s = y then
          ((Nat.card (QuadraticMap F n m) : ℝ≥0∞) *
            Fintype.card (Fin n → F))⁻¹ else 0) } :=
  letI : Fintype (QuadraticMap F n m) := Fintype.ofFinite _
  let c : ℝ≥0∞ := ((Nat.card (QuadraticMap F n m) : ℝ≥0∞) * Fintype.card (Fin n → F))⁻¹
  let f : QuadraticMap F n m × (Fin m → F) → ℝ≥0∞ := fun Py =>
    ∑ s : Fin n → F, if evaluate Py.1 s = Py.2 then c else 0
  have hf : ∑ Py, f Py = 1 := by
    have hc : (Fintype.card (QuadraticMap F n m) * Fintype.card (Fin n → F) : ℝ≥0∞) * c = 1 :=
      by
        rw [← Nat.card_eq_fintype_card (α := QuadraticMap F n m)]
        refine ENNReal.mul_inv_cancel ?_ ?_
        · exact mul_ne_zero (by exact_mod_cast (Nat.card_pos (α := QuadraticMap F n m)).ne')
            (by exact_mod_cast Fintype.card_ne_zero)
        · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
    calc ∑ Py, f Py
        = ∑ P : QuadraticMap F n m, ∑ s : Fin n → F,
            ∑ y : Fin m → F, if evaluate P s = y then c else 0 := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun P _ => Finset.sum_comm
      _ = (Fintype.card (QuadraticMap F n m) * Fintype.card (Fin n → F) : ℝ≥0∞) * c := by
          simp [Finset.sum_const, Finset.card_univ, mul_assoc]
      _ = 1 := hc
  ⟨((fun P y => ∃ x : Fin n → F, evaluate P x = y,
      fun P y => { x | evaluate P x = y.val }), PMF.ofFintype f hf),
    fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => rfl⟩

end MultivariateQuadratic
