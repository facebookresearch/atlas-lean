/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LasserreHierarchy
public import CSLibExt.Logics.SumsOfSquares

/-!
# The Lasserre / sum-of-squares hierarchy: exactness and duality

For real polynomials $p, q_1, \dots, q_m$ in $n$ variables with multilinear reductions
$\tilde p$ and $\tilde q_j$, this module states that the value $\mathrm{SoS}_d$ of the degree-$d$
relaxation (`Cslib.Logic.LasserreHierarchy.sosValue`) equals the true maximum
(`Cslib.Logic.LasserreHierarchy.feasibleMax`) for every admissible
$d \ge 2n + \max_j \deg \tilde q_j$, and for every admissible $d \ge 2n$ when there are no
constraints; and that, when the feasible set is nonempty, every real $c > \mathrm{SoS}_d$ has a
degree-$d$ sum-of-squares certificate of $\tilde p \le c$. That $p \le c$ on the feasible set
whenever $\mathrm{SoS}_d \le c$ is proved as `Cslib.Logic.LasserreHierarchy.eval_le_of_sosValue_le`.

The certificate statement asks for $\mathrm{SoS}_d < c$: for $c = \mathrm{SoS}_d$ a degree-$d$
certificate need not exist, as for $p = x_2 - x_1$ and $q_1 = x_1 + x_2 - 2 x_1 x_2$ with
$n = d = 2$ (`CSLibExtTest/Logics/LasserreHierarchy.lean`).

## References

* N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
  Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3
  (June 13, 2020): Section 3.2.1, which traces the hierarchy to Shor, Parrilo and Lasserre,
  Lemma 3.35 (degree $2n$ suffices for nonnegativity on $\{0,1\}^n$) and Lemma 3.43 (relaxation,
  monotonicity, exactness at level $n + \deg(P)/2$).
-/

@[expose] public section

namespace Cslib.Logic.LasserreHierarchy

open MvPolynomial

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ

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
public theorem_wanted sosValue_eq_feasibleMax {n m : ℕ} (p : P[n]) (q : Fin m → P[n]) (d : ℕ)
    (hd : Admissible p q d)
    (hdeg : 2 * n + Finset.univ.sup (fun j => (multilinearize (q j)).totalDegree) ≤ d) :
    sosValue p q d hd = feasibleMax p q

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
public theorem_wanted sosValue_eq_feasibleMax_of_unconstrained {n : ℕ} (p : P[n])
    (q : Fin 0 → P[n]) (d : ℕ) (hd : Admissible p q d) (hdeg : 2 * n ≤ d) :
    sosValue p q d hd = feasibleMax p q

/-- **Sum-of-squares certificates above the relaxation value.** For real polynomials
$p, q_1, \dots, q_m$ in $n$ variables with a nonempty feasible set $F$, an admissible
degree $d$ and a real number $c$ above the value of the degree-$d$ relaxation,
$\mathrm{SoS}_d < c$, there are real polynomials $s$,
$g_1, \dots, g_m$ and $h_1, \dots, h_n$ with

$$s + \sum_j g_j \tilde q_j + \sum_i h_i (x_i^2 - x_i) = c - \tilde p,$$

where $\tilde p$ and $\tilde q_j$ are the multilinear reductions of $p$ and $q_j$, $s$ is a sum
of squares of polynomials, and $s$ and every product $g_j \tilde q_j$ and $h_i (x_i^2 - x_i)$
have total degree at most $d$. This is a degree-$d$ sum-of-squares derivation of
$-\tilde p \ge -c$ from no inequalities and the equations $\tilde q_j = 0$.

Source: N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm
design", Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106
revision 3 (June 13, 2020), Theorem 3.62 in Section 3.2.3.1, proved through Theorem 3.70
in Section 3.3.1.1. Fleming, Kothari and Pitassi state this duality for systems of polynomial
inequalities with the certificate side attained, as a maximum; the statement here asks for
$\mathrm{SoS}_d < c$ and does not claim attainment. -/
public theorem_wanted exists_mixedDerivation_of_sosValue_lt {n m : ℕ} (p : P[n])
    (q : Fin m → P[n]) (hF : (feasibleSet q).Nonempty) (d : ℕ) (hd : Admissible p q d) (c : ℝ)
    (hc : sosValue p q d hd < (c : EReal)) :
    ∃ (s : P[n]) (g : Fin m → P[n]) (h : Fin n → P[n]),
      Cslib.Logic.SoS.MixedDerivation ∅ (fun j => multilinearize (q j)) d (-multilinearize p)
        (-c) s (Fin.elim0 : Fin 0 → P[n]) Fin.elim0 g h

end Cslib.Logic.LasserreHierarchy
