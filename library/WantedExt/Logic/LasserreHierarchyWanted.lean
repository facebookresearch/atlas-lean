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
# The Lasserre / sum-of-squares hierarchy: duality

For real polynomials $p, q_1, \dots, q_m$ in $n$ variables with multilinear reductions
$\tilde p$ and $\tilde q_j$, this module states that, when the feasible set is nonempty, every real
$c > \mathrm{SoS}_d$ has a degree-$d$ sum-of-squares certificate of $\tilde p \le c$. That
$p \le c$ on the feasible set whenever $\mathrm{SoS}_d \le c$, and exactness at degree
$2n + \max_j \deg \tilde q_j$, are proved in `CSLibExt.Logics.LasserreHierarchy`.

The certificate statement asks for $\mathrm{SoS}_d < c$: for $c = \mathrm{SoS}_d$ a degree-$d$
certificate need not exist, as for $p = x_2 - x_1$ and $q_1 = x_1 + x_2 - 2 x_1 x_2$ with
$n = d = 2$ (`CSLibExtTest/Logics/LasserreHierarchy.lean`).

## References

* N. Fleming, P. Kothari, T. Pitassi, "Semialgebraic proofs and efficient algorithm design",
  Foundations and Trends in Theoretical Computer Science 14 (2019), ECCC TR19-106 revision 3
  (June 13, 2020): Section 3.2.3.1, Theorem 3.62, proved through Section 3.3.1.1, Theorem 3.70.
-/

@[expose] public section

namespace Cslib.Logic.LasserreHierarchy

open MvPolynomial

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ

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
