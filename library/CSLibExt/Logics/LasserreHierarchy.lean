/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Data.EReal.Basic
public import MathlibExt.Algebra.MvPolynomial.Multilinearize
public import MathlibExt.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Algebra.MvPolynomial.EqPolynomial

/-!
# The Lasserre / sum-of-squares hierarchy for Boolean polynomial optimization

For real polynomials $p, q_1, \dots, q_m$ in $n$ variables, consider maximizing $p(x)$ over the
feasible set $F = \{x \in \{0,1\}^n : q_j(x) = 0 \text{ for all } j\}$. The degree-$d$
sum-of-squares (Lasserre) relaxation replaces $p$ and every $q_j$ by its multilinear reduction
(`MvPolynomial.multilinearize`), written $\tilde p$ and $\tilde q_j$, and maximizes
$\tilde{\mathbb E}[\tilde p]$ over the degree-$d$ pseudo-expectations $\tilde{\mathbb E}$ for the
equality constraints $\tilde q_j = 0$.

## Main definitions

* `feasibleSet q`: the feasible set $F$.
* `feasibleMax p q`: the true maximum $\max_{x \in F} p(x)$, as a supremum in `EReal`.
* `Admissible p q d`: $d \ge \max(2, \deg \tilde p, \deg \tilde q_1, \dots, \deg \tilde q_m)$.
* `PseudoExpectation f d`: the degree-$d$ pseudo-expectations for equality constraints
  $f_j = 0$.
* `PseudoExpectation.ofPoint`: evaluation at a Boolean point at which every $f_j$ vanishes.
* `sosValue p q d hd`: the value $\mathrm{SoS}_d$ of the degree-$d$ relaxation, as a supremum in
  `EReal`.

## Main results

* `feasibleMax_le_sosValue`: the value is at least the true maximum.
* `sosValue_le_sosValue_of_le`: the value is non-increasing in $d$.
* `eval_le_of_sosValue_le`: if $\mathrm{SoS}_d \le c$, then $p \le c$ on the feasible set.
* `exists_isSumSq_eval_eq`: every function nonnegative on $\{0,1\}^n$ agrees there with a sum of
  squares of total degree at most $2n$.

## Implementation notes

* A point of $\{0,1\}^n$ is `x : Fin n → Bool`, its coordinates read in $\mathbb R$ through
  `MvPolynomial.bit`: $1$ for `true` and $0$ for `false`.
* Degrees are total degrees (`MvPolynomial.totalDegree`), so the zero polynomial has degree $0$,
  and a bound $\deg r \le d - k$ is written $\deg r + k \le d$.
* The value is a supremum in `EReal`, not a maximum: for odd $d$ the objective can be unbounded
  on the pseudo-expectations. For $p = x_1 x_2 x_3$ with $n = d = 3$ and no constraints the value
  is $+\infty$, while the true maximum is $1$ (`CSLibExtTest/Logics/LasserreHierarchy.lean`).
* The hierarchy is indexed by the total degree $d$. Fleming, Kothari and Pitassi index it by
  level, level $t$ meaning total degree $2t$, and state it for systems of polynomial
  inequalities.

## References

* N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
  Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3
  (June 13, 2020): Section 3.2.1, which traces the hierarchy to Shor, Parrilo and Lasserre,
  Lemma 3.35 (degree $2n$ suffices for nonnegativity on $\{0,1\}^n$), Lemma 3.43 (relaxation,
  monotonicity, exactness at level $n + \deg(P)/2$) and Definition 3.44 (level-$d$, degree-$2d$
  pseudo-expectations).
-/

@[expose] public section

namespace Cslib.Logic.LasserreHierarchy

open MvPolynomial

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ

variable {n m : ℕ}

/-- **Feasible set.** For real polynomials $q_1, \dots, q_m$ in $n$ variables,
$F = \{x \in \{0,1\}^n : q_j(x) = 0 \text{ for all } j\}$, where each coordinate $x_i$ is the
real number $0$ or $1$ and each $q_j$ is evaluated as given. With no constraints ($m = 0$),
$F = \{0,1\}^n$.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm
design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106
revision 3 (June 13, 2020), Section 3.2.1: the $\{0,1\}$-polynomial optimization problem
stated before Definition 3.38 optimizes over the points of $\{0,1\}^n$ that satisfy a system of
polynomial inequalities, through their convex hull (Section 2.1.1). The feasible set here is that
of a system of equations. -/
def feasibleSet (q : Fin m → P[n]) : Set (Fin n → Bool) :=
  {x | ∀ j, eval (fun i => bit ℝ (x i)) (q j) = 0}

/-- **True maximum.** For real polynomials $p, q_1, \dots, q_m$ in $n$ variables, the maximum of
$p$ over the feasible set $F$, taken as the supremum $\sup_{x \in F} p(x)$ in the extended reals
$[-\infty, +\infty]$, with $p$ evaluated as given. It is $-\infty$ when $F$ is empty.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm
design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106
revision 3 (June 13, 2020), Section 3.2.1: the $\{0,1\}$-polynomial optimization problem
stated before Definition 3.38, which minimizes $p$; here $p$ is maximized. -/
noncomputable def feasibleMax (p : P[n]) (q : Fin m → P[n]) : EReal :=
  ⨆ x ∈ feasibleSet q, ((eval (fun i => bit ℝ (x i)) p : ℝ) : EReal)

/-- **Admissible degree.** For real polynomials $p, q_1, \dots, q_m$ in $n$ variables with
multilinear reductions $\tilde p$ and $\tilde q_j$, in which every power $x_i^a$ with $a \ge 1$
becomes $x_i$, a natural number $d$ is admissible when
$d \ge \max(2, \deg \tilde p, \deg \tilde q_1, \dots, \deg \tilde q_m)$: $2 \le d$,
$\deg \tilde p \le d$ and $\deg \tilde q_j \le d$ for every $j$. Here $\deg$ is the total degree,
with $\deg 0 = 0$.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13,
2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$),
whose part (1) is stated for levels $d \ge \deg(P)$ of a system $P$ of polynomial inequalities. The
condition here is on the total degree, for equality constraints, with degrees taken after
multilinear reduction. -/
structure Admissible (p : P[n]) (q : Fin m → P[n]) (d : ℕ) : Prop where
  /-- $2 \le d$. -/
  two_le : 2 ≤ d
  /-- The reduced objective has total degree at most $d$. -/
  totalDegree_objective_le : (multilinearize p).totalDegree ≤ d
  /-- Every reduced constraint has total degree at most $d$. -/
  totalDegree_constraint_le (j : Fin m) : (multilinearize (q j)).totalDegree ≤ d

/-- **Degree-$d$ pseudo-expectation.** For real polynomials $f_1, \dots, f_m$ in $n$ variables, a
degree-$d$ pseudo-expectation for the equality constraints $f_j = 0$ is a linear map
$\tilde{\mathbb E} : \mathbb R[x]_{\le d} \to \mathbb R$ on the real polynomials of total degree
at most $d$ such that

* $\tilde{\mathbb E}[1] = 1$;
* $\tilde{\mathbb E}[(x_i^2 - x_i) r] = 0$ for every $i$ and every polynomial $r$ with
  $\deg r + 2 \le d$;
* $\tilde{\mathbb E}[f_j r] = 0$ for every $j$ and every polynomial $r$ with
  $\deg f_j + \deg r \le d$;
* $\tilde{\mathbb E}[s^2] \ge 0$ for every polynomial $s$ with $2 \deg s \le d$.

Here $\deg$ is the total degree, with $\deg 0 = 0$, and $r$ and $s$ range over all real
polynomials in $n$ variables, not only multilinear ones.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13,
2020), Section 3.2.2.1, Definition 3.44 (level-$d$, degree-$2d$ pseudo-expectations), which defines
them for a system of polynomial inequalities, as multilinearizing maps on all real polynomials. The
definition here is for equality constraints, on the polynomials of total degree at most $d$. -/
structure PseudoExpectation (f : Fin m → P[n]) (d : ℕ) where
  /-- The linear map $\tilde{\mathbb E} : \mathbb R[x]_{\le d} \to \mathbb R$. -/
  toLinearMap : restrictTotalDegree (Fin n) ℝ d →ₗ[ℝ] ℝ
  /-- $\tilde{\mathbb E}[1] = 1$. -/
  map_one : toLinearMap ⟨1, one_mem_restrictTotalDegree d⟩ = 1
  /-- $\tilde{\mathbb E}[(x_i^2 - x_i) r] = 0$ whenever $\deg r + 2 \le d$. -/
  map_booleanAxiom_mul (i : Fin n) (r : P[n]) (hr : r.totalDegree + 2 ≤ d) :
    toLinearMap ⟨booleanAxiom ℝ i * r, booleanAxiom_mul_mem_restrictTotalDegree i hr⟩ = 0
  /-- $\tilde{\mathbb E}[f_j r] = 0$ whenever $\deg f_j + \deg r \le d$. -/
  map_constraint_mul (j : Fin m) (r : P[n]) (hr : (f j).totalDegree + r.totalDegree ≤ d) :
    toLinearMap ⟨f j * r, mul_mem_restrictTotalDegree hr⟩ = 0
  /-- $\tilde{\mathbb E}[s^2] \ge 0$ whenever $2 \deg s \le d$. -/
  map_sq_nonneg (s : P[n]) (hs : 2 * s.totalDegree ≤ d) :
    0 ≤ toLinearMap ⟨s ^ 2, pow_mem_restrictTotalDegree hs⟩

namespace PseudoExpectation

variable {f : Fin m → P[n]}

/-- **Point evaluation as a pseudo-expectation.** For real polynomials $f_1, \dots, f_m$ in $n$
variables and a point $x \in \{0,1\}^n$, with real coordinates $0$ or $1$, at
which every $f_j$ vanishes, the degree-$d$ pseudo-expectation $\tilde{\mathbb E}[g] = g(x)$ for
$g \in \mathbb R[x]_{\le d}$.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13,
2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$),
whose proof of part (2) evaluates the monomials at a Boolean solution. -/
noncomputable def ofPoint (d : ℕ) (x : Fin n → Bool)
    (hx : ∀ j, eval (fun i => bit ℝ (x i)) (f j) = 0) : PseudoExpectation f d where
  toLinearMap :=
    (aeval fun i => bit ℝ (x i) : P[n] →ₐ[ℝ] ℝ).toLinearMap ∘ₗ
      (restrictTotalDegree (Fin n) ℝ d).subtype
  map_one := by simp
  map_booleanAxiom_mul i r _ := by simp
  map_constraint_mul j r _ := by simp [hx j]
  map_sq_nonneg s _ := by simpa using sq_nonneg (eval (fun i => bit ℝ (x i)) s)

@[simp]
theorem ofPoint_apply (d : ℕ) (x : Fin n → Bool) (hx : ∀ j, eval (fun i => bit ℝ (x i)) (f j) = 0)
    (g : restrictTotalDegree (Fin n) ℝ d) :
    (ofPoint d x hx).toLinearMap g = eval (fun i => bit ℝ (x i)) (g : P[n]) := by
  simp [ofPoint]

-- The restriction of a degree-`d'` pseudo-expectation to the polynomials of total degree at most
-- `d ≤ d'`, a degree-`d` pseudo-expectation for the same constraints.
private noncomputable def restrict {d d' : ℕ} (E : PseudoExpectation f d') (h : d ≤ d') :
    PseudoExpectation f d where
  toLinearMap := E.toLinearMap ∘ₗ Submodule.inclusion (restrictTotalDegree_mono h)
  map_one := E.map_one
  map_booleanAxiom_mul i r hr := E.map_booleanAxiom_mul i r (hr.trans h)
  map_constraint_mul j r hr := E.map_constraint_mul j r (hr.trans h)
  map_sq_nonneg s hs := E.map_sq_nonneg s (hs.trans h)

end PseudoExpectation

theorem Admissible.multilinearize_mem_restrictTotalDegree {p : P[n]} {q : Fin m → P[n]} {d : ℕ}
    (hd : Admissible p q d) : multilinearize p ∈ restrictTotalDegree (Fin n) ℝ d :=
  (mem_restrictTotalDegree _ _ _).mpr hd.totalDegree_objective_le

/-- **Degree-$d$ sum-of-squares (Lasserre) relaxation.** For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables with multilinear reductions $\tilde p$ and $\tilde q_j$, and
an admissible degree $d$ (as defined above),

$$\mathrm{SoS}_d = \sup \{ \tilde{\mathbb E}[\tilde p] : \tilde{\mathbb E} \in \mathcal E_d \},$$

where $\mathcal E_d$ is the set of degree-$d$ pseudo-expectations for the equality constraints
$\tilde q_1 = \dots = \tilde q_m = 0$. The supremum is taken in the extended reals
$[-\infty, +\infty]$: it is $+\infty$ when these values are unbounded above, and $-\infty$ when
$\mathcal E_d$ is empty.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm
design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106
revision 3 (June 13, 2020), Section 3.2.1 (Definition 3.38, the sum-of-squares
relaxation, which the section traces to Shor, Parrilo and Lasserre) and Definition 3.44
(level-$d$, degree-$2d$ pseudo-expectations), which are stated for a system of polynomial
inequalities and the even total degree $2d$. -/
noncomputable def sosValue (p : P[n]) (q : Fin m → P[n]) (d : ℕ) (hd : Admissible p q d) :
    EReal :=
  ⨆ E : PseudoExpectation (fun j => multilinearize (q j)) d,
    ((E.toLinearMap ⟨multilinearize p, hd.multilinearize_mem_restrictTotalDegree⟩ : ℝ) : EReal)

/-- **The relaxation value is at least the true maximum.** For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables and an admissible degree $d$, the value
$\mathrm{SoS}_d$ of the degree-$d$ relaxation satisfies
$\max_{x \in F} p(x) \le \mathrm{SoS}_d$ in the extended reals, where $F$ is the feasible set and
the maximum is taken as a supremum ($-\infty$ when $F$ is empty).

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13,
2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$),
part (2), stated for systems of polynomial inequalities. -/
theorem feasibleMax_le_sosValue (p : P[n]) (q : Fin m → P[n]) (d : ℕ) (hd : Admissible p q d) :
    feasibleMax p q ≤ sosValue p q d hd := by
  refine iSup₂_le fun x hx => ?_
  have hx' : ∀ j, eval (fun i => bit ℝ (x i)) (multilinearize (q j)) = 0 := fun j => by
    rw [eval_multilinearize]
    exact hx j
  refine le_trans (le_of_eq ?_) (le_iSup _ (PseudoExpectation.ofPoint d x hx'))
  rw [PseudoExpectation.ofPoint_apply, eval_multilinearize]

/-- **The relaxation value is non-increasing in the degree.** For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables and admissible degrees $d \le d'$, the values
of the degree-$d$ and degree-$d'$ relaxations satisfy
$\mathrm{SoS}_{d'} \le \mathrm{SoS}_d$ in the extended reals.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13,
2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$),
part (1), stated for systems of polynomial inequalities and levels. -/
theorem sosValue_le_sosValue_of_le (p : P[n]) (q : Fin m → P[n]) {d d' : ℕ}
    (hd : Admissible p q d) (hd' : Admissible p q d') (h : d ≤ d') :
    sosValue p q d' hd' ≤ sosValue p q d hd :=
  iSup_le fun E => le_iSup_of_le (E.restrict h) le_rfl

/-- **A bound on the relaxation value bounds the objective on the feasible set.** For real
polynomials $p, q_1, \dots, q_m$ in $n$ variables, an admissible degree $d$ and a real
number $c$ with $\mathrm{SoS}_d \le c$ for the value of the degree-$d$ relaxation,
$p(x) \le c$ at every point $x$ of the feasible set $F$.

Source: Derived here from the theorem that the relaxation value is at least the true maximum, whose
source is N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13,
2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$). -/
theorem eval_le_of_sosValue_le (p : P[n]) (q : Fin m → P[n]) (d : ℕ) (hd : Admissible p q d)
    {c : ℝ} (hc : sosValue p q d hd ≤ c) {x : Fin n → Bool} (hx : x ∈ feasibleSet q) :
    eval (fun i => bit ℝ (x i)) p ≤ c :=
  EReal.coe_le_coe_iff.mp <|
    (le_iSup₂ (f := fun x (_ : x ∈ feasibleSet q) => ((eval (fun i => bit ℝ (x i)) p : ℝ) : EReal))
      x hx).trans ((feasibleMax_le_sosValue p q d hd).trans hc)

private theorem totalDegree_le_of_degreeOf_le_one {g : P[n]} (hg : ∀ i, g.degreeOf i ≤ 1) :
    g.totalDegree ≤ n := by
  classical
  refine Finset.sup_le fun e he => ?_
  calc (e.sum fun _ k => k) = ∑ i ∈ e.support, e i := rfl
    _ ≤ ∑ _i ∈ e.support, 1 :=
      Finset.sum_le_sum fun i _ => (monomial_le_degreeOf i he).trans (hg i)
    _ = e.support.card := by rw [Finset.card_eq_sum_ones]
    _ ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- **Nonnegative functions on the cube are sums of squares of degree at most $2n$.** For every
function $f : \{0,1\}^n \to \mathbb R$ with $f(x) \ge 0$ for every $x$, there is a real polynomial
$s$ in $n$ variables that is a sum of squares of polynomials, has total degree at most $2n$, and
satisfies $s(x) = f(x)$ for every $x \in \{0,1\}^n$, the coordinates of $x$ being the real
numbers $0$ and $1$.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm
design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106
revision 3 (June 13, 2020), Section 3.1.4, Lemma 3.35 (degree $2n$ suffices for nonnegativity
on $\{0,1\}^n$). -/
theorem exists_isSumSq_eval_eq (f : (Fin n → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : P[n], IsSumSq s ∧ s.totalDegree ≤ 2 * n ∧ ∀ x, eval (fun i => bit ℝ (x i)) s = f x := by
  obtain ⟨g, ⟨hg, hgx⟩, -⟩ := existsUnique_degreeOf_le_one_eval_eq fun x => √(f x)
  refine ⟨g * g, IsSumSq.mul_self g, ?_, fun x => ?_⟩
  · have := totalDegree_le_of_degreeOf_le_one hg
    exact (totalDegree_mul g g).trans (by omega)
  · rw [map_mul, hgx x, Real.mul_self_sqrt (hf x)]

end Cslib.Logic.LasserreHierarchy
