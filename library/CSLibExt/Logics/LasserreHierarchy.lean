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
import Mathlib.Algebra.MvPolynomial.CommRing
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
* `sosValue_eq_feasibleMax`: exactness for every admissible $d \ge 2n + \max_j \deg \tilde q_j$.
* `sosValue_eq_feasibleMax_of_unconstrained`: exactness for every admissible $d \ge 2n$ without
  constraints.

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

private noncomputable def bitFactor (i : Fin n) (b : Bool) : P[n] :=
  if b then X i else 1 - X i

private noncomputable def cubeIndicator (a : Fin n → Bool) : P[n] :=
  ∏ i : Fin n, bitFactor i (a i)

private theorem totalDegree_bitFactor_le (i : Fin n) (b : Bool) :
    (bitFactor i b).totalDegree ≤ 1 := by
  cases b with
  | true => simp [bitFactor]
  | false =>
    exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))

private theorem totalDegree_prod_bitFactor_le (a : Fin n → Bool) (S : Finset (Fin n)) :
    (∏ i ∈ S, bitFactor i (a i)).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd S _).trans ?_
  calc ∑ i ∈ S, (bitFactor i (a i)).totalDegree ≤ ∑ _i ∈ S, 1 :=
        Finset.sum_le_sum fun i _ => totalDegree_bitFactor_le i (a i)
    _ = S.card := by simp

private theorem totalDegree_prod_bitFactor_sq_le (a : Fin n → Bool) (S : Finset (Fin n)) :
    (∏ i ∈ S, bitFactor i (a i) ^ 2).totalDegree ≤ 2 * S.card := by
  refine (totalDegree_finsetProd S _).trans ?_
  calc ∑ i ∈ S, (bitFactor i (a i) ^ 2).totalDegree
      ≤ ∑ _i ∈ S, 2 := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ 2).trans (by have := totalDegree_bitFactor_le i (a i); omega)
    _ = 2 * S.card := by simp [mul_comm]

private theorem totalDegree_cubeIndicator_le (a : Fin n → Bool) :
    (cubeIndicator a).totalDegree ≤ n :=
  (totalDegree_prod_bitFactor_le a Finset.univ).trans_eq (by simp)

private theorem sum_cubeIndicator :
    ∑ a : Fin n → Bool, cubeIndicator a = 1 := by
  have h := (Fintype.prod_sum fun (i : Fin n) (b : Bool) => bitFactor i b).symm
  refine h.trans ?_
  refine Finset.prod_eq_one fun i _ => ?_
  simp [bitFactor]

private theorem bitFactor_sq_sub (i : Fin n) (b : Bool) :
    bitFactor i b ^ 2 - bitFactor i b = booleanAxiom ℝ i := by
  cases b
  · simp only [bitFactor, booleanAxiom, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [bitFactor, booleanAxiom, ↓reduceIte]

private theorem X_sub_bit_mul_bitFactor (i : Fin n) (b : Bool) :
    (X i - C (bit ℝ b)) * bitFactor i b = (if b then 1 else -1) * booleanAxiom ℝ i := by
  cases b
  · simp only [bitFactor, bit, booleanAxiom, Bool.false_eq_true, ↓reduceIte, map_zero]
    ring
  · simp only [bitFactor, bit, booleanAxiom, ↓reduceIte, map_one]
    ring

private noncomputable def partialSq (a : Fin n → Bool) (S : Finset (Fin n)) : P[n] :=
  (∏ i ∈ S, bitFactor i (a i) ^ 2) * ∏ i ∈ Sᶜ, bitFactor i (a i)

private theorem totalDegree_partialSq_le (a : Fin n → Bool) (S : Finset (Fin n)) :
    (partialSq a S).totalDegree ≤ 2 * n := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_prod_bitFactor_sq_le a S
  have h2 := totalDegree_prod_bitFactor_le a Sᶜ
  have h3 : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

private theorem map_partialSq_eq {f : Fin m → P[n]} {d : ℕ} (E : PseudoExpectation f d)
    (hn : 2 * n ≤ d) (a : Fin n → Bool) (S : Finset (Fin n)) :
    E.toLinearMap ⟨partialSq a S, (mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_partialSq_le a S).trans hn)⟩ =
      E.toLinearMap ⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_cubeIndicator_le a).trans (by omega))⟩ := by
  induction S using Finset.induction_on with
  | empty =>
    congr 1
    ext1
    simp [partialSq, cubeIndicator]
  | @insert i S hi ih =>
    have hcompl : Sᶜ = insert i (insert i S)ᶜ := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp [hi]
      · simp [hki]
    have hi' : i ∉ (insert i S)ᶜ := by simp
    let r : P[n] := (∏ k ∈ S, bitFactor k (a k) ^ 2) * ∏ k ∈ (insert i S)ᶜ, bitFactor k (a k)
    have hr : r.totalDegree + 2 ≤ d := by
      have h1 := totalDegree_prod_bitFactor_sq_le a S
      have h2 := totalDegree_prod_bitFactor_le a (insert i S)ᶜ
      have h3 : (insert i S).card + (insert i S)ᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have h4 : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi
      have h5 : r.totalDegree ≤ (∏ k ∈ S, bitFactor k (a k) ^ 2).totalDegree +
          (∏ k ∈ (insert i S)ᶜ, bitFactor k (a k)).totalDegree :=
        totalDegree_mul _ _
      omega
    have hdiff : (⟨partialSq a (insert i S), (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_partialSq_le a (insert i S)).trans hn)⟩ :
          restrictTotalDegree (Fin n) ℝ d) -
        ⟨partialSq a S, (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_partialSq_le a S).trans hn)⟩ =
        ⟨booleanAxiom ℝ i * r, booleanAxiom_mul_mem_restrictTotalDegree i hr⟩ := by
      ext1
      change partialSq a (insert i S) - partialSq a S = booleanAxiom ℝ i * r
      rw [partialSq, partialSq, Finset.prod_insert hi, hcompl, Finset.prod_insert hi',
        ← bitFactor_sq_sub i (a i)]
      dsimp only [r]
      ring
    have hzero := E.map_booleanAxiom_mul i r hr
    rw [← hdiff, map_sub, sub_eq_zero] at hzero
    exact hzero.trans ih

private theorem map_cubeIndicator_nonneg {f : Fin m → P[n]} {d : ℕ} (E : PseudoExpectation f d)
    (hn : 2 * n ≤ d) (a : Fin n → Bool) :
    0 ≤ E.toLinearMap ⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_cubeIndicator_le a).trans (by omega))⟩ := by
  have hsq : 2 * (cubeIndicator a).totalDegree ≤ d := by
    have := totalDegree_cubeIndicator_le a
    omega
  have heq : (⟨cubeIndicator a ^ 2, pow_mem_restrictTotalDegree hsq⟩ :
      restrictTotalDegree (Fin n) ℝ d) =
      ⟨partialSq a Finset.univ, (mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_partialSq_le a Finset.univ).trans hn)⟩ := by
    ext1
    simp [partialSq, cubeIndicator, Finset.prod_pow]
  rw [← map_partialSq_eq E hn a Finset.univ, ← heq]
  exact E.map_sq_nonneg (cubeIndicator a) hsq

private theorem map_X_mul_cubeIndicator {f : Fin m → P[n]} {d : ℕ} (E : PseudoExpectation f d)
    (a : Fin n → Bool) (i : Fin n) (u : P[n]) (hu : u.totalDegree + n + 1 ≤ d) :
    E.toLinearMap ⟨X i * u * cubeIndicator a, mul_mem_restrictTotalDegree
        (by
          have h1 := totalDegree_mul (X i) u
          have h2 := totalDegree_cubeIndicator_le a
          have hX : (X i : P[n]).totalDegree ≤ 1 := by simp
          omega)⟩ =
      bit ℝ (a i) * E.toLinearMap ⟨u * cubeIndicator a, mul_mem_restrictTotalDegree
        (by have := totalDegree_cubeIndicator_le a; omega)⟩ := by
  let rest : P[n] := ∏ k ∈ Finset.univ.erase i, bitFactor k (a k)
  have hrest : rest.totalDegree ≤ n - 1 := by
    refine (totalDegree_prod_bitFactor_le a (Finset.univ.erase i)).trans ?_
    simp
  have hci : cubeIndicator a = bitFactor i (a i) * rest :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  let r : P[n] := (if a i then 1 else -1) * u * rest
  have hr : r.totalDegree + 2 ≤ d := by
    have hsign : (if a i then (1 : P[n]) else -1).totalDegree ≤ 0 := by
      cases a i <;> simp [totalDegree_neg]
    have h1 : r.totalDegree ≤ ((if a i then (1 : P[n]) else -1) * u).totalDegree +
        rest.totalDegree := totalDegree_mul _ _
    have h2 := totalDegree_mul (if a i then (1 : P[n]) else -1) u
    have hn_pos : 0 < n := i.pos
    omega
  have hdiff : (⟨X i * u * cubeIndicator a, mul_mem_restrictTotalDegree
        (by
          have h1 := totalDegree_mul (X i) u
          have h2 := totalDegree_cubeIndicator_le a
          have hX : (X i : P[n]).totalDegree ≤ 1 := by simp
          omega)⟩ : restrictTotalDegree (Fin n) ℝ d) -
      bit ℝ (a i) • ⟨u * cubeIndicator a, mul_mem_restrictTotalDegree
        (by have := totalDegree_cubeIndicator_le a; omega)⟩ =
      ⟨booleanAxiom ℝ i * r, booleanAxiom_mul_mem_restrictTotalDegree i hr⟩ := by
    ext1
    change X i * u * cubeIndicator a - bit ℝ (a i) • (u * cubeIndicator a) = booleanAxiom ℝ i * r
    rw [smul_eq_C_mul, hci]
    have hfac := X_sub_bit_mul_bitFactor i (a i)
    dsimp only [r]
    calc X i * u * (bitFactor i (a i) * rest) - C (bit ℝ (a i)) * (u * (bitFactor i (a i) * rest))
        = ((X i - C (bit ℝ (a i))) * bitFactor i (a i)) * (u * rest) := by ring
      _ = ((if a i then 1 else -1) * booleanAxiom ℝ i) * (u * rest) := by rw [hfac]
      _ = booleanAxiom ℝ i * ((if a i then 1 else -1) * u * rest) := by ring
  have hzero := E.map_booleanAxiom_mul i r hr
  rw [← hdiff, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hzero
  exact hzero

private theorem map_monomial_mul_cubeIndicator {f : Fin m → P[n]} {d : ℕ}
    (E : PseudoExpectation f d) (a : Fin n → Bool) (k : ℕ) :
    ∀ (e : Fin n →₀ ℕ) (hk : e.sum (fun _ v => v) = k) (he : k + n ≤ d),
    E.toLinearMap ⟨monomial e 1 * cubeIndicator a, mul_mem_restrictTotalDegree
        (by
          have h1 : (monomial e (1 : ℝ)).totalDegree ≤ e.sum fun _ v => v :=
            totalDegree_monomial_le e 1
          have h2 := totalDegree_cubeIndicator_le a
          omega)⟩ =
      eval (fun i => bit ℝ (a i)) (monomial e 1) *
        E.toLinearMap ⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_cubeIndicator_le a).trans (by omega))⟩ := by
  induction k with
  | zero =>
    intro e hk he
    have he0 : e = 0 := by
      ext i
      by_contra hne
      have hi : i ∈ e.support := Finsupp.mem_support_iff.mpr hne
      have hpos : 0 < e.sum (fun _ v => v) :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans_lt' (Nat.pos_of_ne_zero hne)
      omega
    subst he0
    have hm : (monomial (0 : Fin n →₀ ℕ) (1 : ℝ) : P[n]) = 1 := one_def.symm
    simp only [hm, one_mul, map_one]
  | succ k ih =>
    intro e hk he
    have hne : e ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hei : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let e' : Fin n →₀ ℕ := e - Finsupp.single i 1
    have hsplit : e = Finsupp.single i 1 + e' := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [e']
        omega
      · simp [e', Finsupp.single_eq_of_ne hji]
    have hsum' : e'.sum (fun _ v => v) = k := by
      have hadd : (Finsupp.single i 1 + e').sum (fun _ v => v) =
          (Finsupp.single i 1).sum (fun _ v => v) + e'.sum (fun _ v => v) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hsplit, hk, Finsupp.sum_single_index rfl] at hadd
      omega
    have hmon : (monomial e (1 : ℝ) : P[n]) = X i * monomial e' 1 := by
      rw [hsplit, X, monomial_mul_monomial, one_mul]
    have hu : (monomial e' (1 : ℝ) : P[n]).totalDegree + n + 1 ≤ d := by
      have h1 : (monomial e' (1 : ℝ)).totalDegree ≤ e'.sum fun _ v => v :=
        totalDegree_monomial_le e' 1
      omega
    have hstep := map_X_mul_cubeIndicator E a i (monomial e' 1) hu
    have heqL : (⟨monomial e 1 * cubeIndicator a, mul_mem_restrictTotalDegree
        (by
          have h1 : (monomial e (1 : ℝ)).totalDegree ≤ e.sum fun _ v => v :=
            totalDegree_monomial_le e 1
          have h2 := totalDegree_cubeIndicator_le a
          omega)⟩ : restrictTotalDegree (Fin n) ℝ d) =
        ⟨X i * monomial e' 1 * cubeIndicator a, mul_mem_restrictTotalDegree
          (by
            have h1 := totalDegree_mul (X i) (monomial e' (1 : ℝ))
            have h2 := totalDegree_cubeIndicator_le a
            have hX : (X i : P[n]).totalDegree ≤ 1 := by simp
            omega)⟩ := by
      ext1
      simp [hmon]
    rw [heqL, hstep, ih e' hsum' (by omega), hmon, map_mul, eval_X, mul_assoc]

private theorem map_mul_cubeIndicator {f : Fin m → P[n]} {d : ℕ} (E : PseudoExpectation f d)
    (a : Fin n → Bool) (g : P[n]) (hg : g.totalDegree + n ≤ d) :
    E.toLinearMap ⟨g * cubeIndicator a, mul_mem_restrictTotalDegree
        (by have := totalDegree_cubeIndicator_le a; omega)⟩ =
      eval (fun i => bit ℝ (a i)) g *
        E.toLinearMap ⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_cubeIndicator_le a).trans (by omega))⟩ := by
  classical
  have hmem (e : Fin n →₀ ℕ) (he : e ∈ g.support) :
      (e.sum fun _ k => k) + n ≤ d := by
    have := le_totalDegree he
    omega
  have hterm (e : Fin n →₀ ℕ) :
      g.coeff e • (monomial e (1 : ℝ) * cubeIndicator a) =
        monomial e (g.coeff e) * cubeIndicator a := by
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
  have hsum_sub : (⟨g * cubeIndicator a, mul_mem_restrictTotalDegree
      (by have := totalDegree_cubeIndicator_le a; omega)⟩ :
      restrictTotalDegree (Fin n) ℝ d) =
      ∑ e ∈ g.support.attach, g.coeff e.1 •
        ⟨monomial e.1 1 * cubeIndicator a, mul_mem_restrictTotalDegree
          (by
            have h1 : (monomial e.1 (1 : ℝ)).totalDegree ≤ e.1.sum fun _ k => k :=
              totalDegree_monomial_le e.1 1
            have h2 := totalDegree_cubeIndicator_le a
            have h3 := hmem e.1 e.2
            omega)⟩ := by
    ext1
    simp only [Submodule.coe_sum, SetLike.val_smul, hterm]
    rw [← Finset.sum_mul, Finset.sum_attach g.support fun e => monomial e (g.coeff e), ← g.as_sum]
  rw [hsum_sub, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hrewrite :
      ∑ e ∈ g.support.attach, g.coeff e.1 *
        E.toLinearMap ⟨monomial e.1 1 * cubeIndicator a, mul_mem_restrictTotalDegree
          (by
            have h1 : (monomial e.1 (1 : ℝ)).totalDegree ≤ e.1.sum fun _ k => k :=
              totalDegree_monomial_le e.1 1
            have h2 := totalDegree_cubeIndicator_le a
            have h3 := hmem e.1 e.2
            omega)⟩ =
      ∑ e ∈ g.support, g.coeff e * eval (fun i => bit ℝ (a i)) (monomial e 1) *
        E.toLinearMap ⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_cubeIndicator_le a).trans (by omega))⟩ := by
    rw [← Finset.sum_attach g.support]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_monomial_mul_cubeIndicator E a (e.1.sum fun _ v => v) e.1 rfl (hmem e.1 e.2), mul_assoc]
  rw [hrewrite, ← Finset.sum_mul]
  congr 1
  conv_rhs => rw [g.as_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_one (g.coeff e), ← C_mul_monomial, map_mul, eval_C, mul_one]

/-- **Exactness at degree $2n + \max_j \deg \tilde q_j$.** For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables, with multilinear reductions $\tilde q_j$, and an admissible
degree $d$ with $d \ge 2n + \max_j \deg \tilde q_j$, the value $\mathrm{SoS}_d$ of the degree-$d$
relaxation equals the true maximum: $\mathrm{SoS}_d = \max_{x \in F} p(x)$ in the extended reals,
where $F$ is the feasible set and the maximum is taken as a supremum. Here $\deg$ is the total
degree, with $\deg 0 = 0$, and the maximum over no constraints is $0$. The feasible set may be
empty; the statement then says $\mathrm{SoS}_d = -\infty$. Fleming, Kothari and Pitassi index the
hierarchy by level, level $t$ meaning total degree $2t$, so their exactness at level $n + \deg(P)/2$
is total degree $2n + \deg(P)$.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3 (June 13,
2020), Section 3.2.1, Lemma 3.43 (relaxation, monotonicity, exactness at level $n + \deg(P)/2$),
part (3), stated for systems of polynomial inequalities, with the equalities $q_j = 0$ written as
the inequalities $\pm q_j \ge 0$. -/
theorem sosValue_eq_feasibleMax {n m : ℕ} (p : P[n]) (q : Fin m → P[n]) (d : ℕ)
    (hd : Admissible p q d)
    (hdeg : 2 * n + Finset.univ.sup (fun j => (multilinearize (q j)).totalDegree) ≤ d) :
    sosValue p q d hd = feasibleMax p q := by
  classical
  refine le_antisymm (iSup_le fun E => ?_) (feasibleMax_le_sosValue p q d hd)
  have hn : 2 * n ≤ d := by omega
  let w : (Fin n → Bool) → ℝ := fun a =>
    E.toLinearMap ⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_cubeIndicator_le a).trans (by omega))⟩
  have hw_nonneg : ∀ a, 0 ≤ w a := fun a => map_cubeIndicator_nonneg E hn a
  have hw_sum : ∑ a : Fin n → Bool, w a = 1 := by
    have h1 : (∑ a : Fin n → Bool,
        (⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_cubeIndicator_le a).trans (by omega))⟩ :
          restrictTotalDegree (Fin n) ℝ d)) = ⟨1, one_mem_restrictTotalDegree d⟩ := by
      ext1
      simpa using sum_cubeIndicator (n := n)
    calc ∑ a, w a = E.toLinearMap (∑ a, ⟨cubeIndicator a, (mem_restrictTotalDegree _ _ _).mpr
          ((totalDegree_cubeIndicator_le a).trans (by omega))⟩) := (map_sum _ _ _).symm
      _ = E.toLinearMap ⟨1, one_mem_restrictTotalDegree d⟩ := by rw [h1]
      _ = 1 := E.map_one
  have hw_zero : ∀ a, a ∉ feasibleSet q → w a = 0 := by
    intro a ha
    obtain ⟨j, hj⟩ := not_forall.mp ha
    have hqj_deg : (multilinearize (q j)).totalDegree + n ≤ d := by
      have hsup : (multilinearize (q j)).totalDegree ≤
          Finset.univ.sup (fun k => (multilinearize (q k)).totalDegree) :=
        Finset.le_sup (f := fun k => (multilinearize (q k)).totalDegree) (Finset.mem_univ j)
      omega
    have hmul_zero := E.map_constraint_mul j (cubeIndicator a)
      (by have := totalDegree_cubeIndicator_le a; omega)
    have hmul_eval := map_mul_cubeIndicator E a (multilinearize (q j)) hqj_deg
    have hprod : eval (fun i => bit ℝ (a i)) (multilinearize (q j)) * w a = 0 := by
      rw [← hmul_eval]
      exact hmul_zero
    rw [eval_multilinearize] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hj
  have hmp_deg : (multilinearize p).totalDegree ≤ n :=
    totalDegree_le_of_degreeOf_le_one fun i =>
      degreeOf_le_iff.mpr fun e he => exponent_le_one_of_mem_multilinearize_support he i
  have hE_eq : E.toLinearMap ⟨multilinearize p, hd.multilinearize_mem_restrictTotalDegree⟩ =
      ∑ a : Fin n → Bool, eval (fun i => bit ℝ (a i)) p * w a := by
    have hsum_p : (⟨multilinearize p, hd.multilinearize_mem_restrictTotalDegree⟩ :
        restrictTotalDegree (Fin n) ℝ d) =
        ∑ a : Fin n → Bool, ⟨multilinearize p * cubeIndicator a, mul_mem_restrictTotalDegree
          (by have := totalDegree_cubeIndicator_le a; omega)⟩ := by
      ext1
      simp only [Submodule.coe_sum]
      rw [← Finset.mul_sum, sum_cubeIndicator, mul_one]
    rw [hsum_p, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul_cubeIndicator E a (multilinearize p) (by omega), eval_multilinearize]
  let F : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ feasibleSet q)
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hzero : ∀ a : Fin n → Bool, w a = 0 := fun a => by
      refine hw_zero a fun ha => ?_
      have : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
      simp [hF_empty] at this
    have : (∑ a : Fin n → Bool, w a) = 0 := Finset.sum_eq_zero fun a _ => hzero a
    linarith
  obtain ⟨a₀, ha₀F, ha₀_max⟩ := Finset.exists_max_image F
    (fun a => eval (fun i => bit ℝ (a i)) p) hF_ne
  have ha₀_mem : a₀ ∈ feasibleSet q := (Finset.mem_filter.mp ha₀F).2
  have hle : E.toLinearMap ⟨multilinearize p, hd.multilinearize_mem_restrictTotalDegree⟩ ≤
      eval (fun i => bit ℝ (a₀ i)) p := by
    rw [hE_eq]
    calc ∑ a, eval (fun i => bit ℝ (a i)) p * w a
        ≤ ∑ a, eval (fun i => bit ℝ (a₀ i)) p * w a := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a ∈ feasibleSet q
          · exact mul_le_mul_of_nonneg_right
              (ha₀_max a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)) (hw_nonneg a)
          · simp [hw_zero a ha]
      _ = eval (fun i => bit ℝ (a₀ i)) p * ∑ a, w a := (Finset.mul_sum _ _ _).symm
      _ = eval (fun i => bit ℝ (a₀ i)) p := by rw [hw_sum, mul_one]
  exact (EReal.coe_le_coe_iff.mpr hle).trans
    (le_iSup₂ (f := fun x (_ : x ∈ feasibleSet q) =>
      ((eval (fun i => bit ℝ (x i)) p : ℝ) : EReal)) a₀ ha₀_mem)

/-- **Exactness at degree $2n$ without constraints.** For a real polynomial $p$ in $n$ variables
with no equality constraints ($m = 0$, so the feasible set is all of $\{0,1\}^n$) and an admissible
degree $d \ge 2n$, the value of the degree-$d$ relaxation is
$\mathrm{SoS}_d = \max_{x \in \{0,1\}^n} p(x)$ in the extended reals, the maximum taken as a
supremum.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm
design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106
revision 3 (June 13, 2020), Lemma 3.35 in Section 3.1.4 (degree $2n$ suffices for nonnegativity
on $\{0,1\}^n$) and Lemma 3.43 in Section 3.2.1 (relaxation, monotonicity, exactness at level
$n + \deg(P)/2$). -/
theorem sosValue_eq_feasibleMax_of_unconstrained {n : ℕ} (p : P[n])
    (q : Fin 0 → P[n]) (d : ℕ) (hd : Admissible p q d) (hdeg : 2 * n ≤ d) :
    sosValue p q d hd = feasibleMax p q :=
  sosValue_eq_feasibleMax p q d hd (by simpa using hdeg)

end Cslib.Logic.LasserreHierarchy
