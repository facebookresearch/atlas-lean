# Exponential depth hierarchy inside bounded-depth Frege

For every fixed constant depth $d \ge 1$, depth-$(d+1)$ Frege is superpolynomially (indeed exponentially) stronger than depth-$d$ Frege: there exist families of depth-$d$ tautologies with $\exp(O((\log n)^2))$ depth-$(d+1)$ proofs requiring $\exp(n^{\Omega(1)})$ size at depth $d$.

For each integer $d \ge 1$, let $\mathcal{F}_d$ denote the Frege proof system restricted to formulas of unbounded-fan-in depth at most $d$ (over $\{\neg, \bigvee, \bigwedge\}$).

**Theorem (Krajíček; Impagliazzo–Krajíček).**

1. *Krajíček's depth-$(d+1)$ vs. depth-$d$ separation (1994):* For every fixed integer $d \ge 1$, there exists an explicit family of depth-$d$ tautologies $\{\tau_{d,n}\}_{n \ge 1}$ such that:
   - $\tau_{d,n}$ admits depth-$(d+1)$ Frege proofs of quasipolynomial size $\exp(O((\log n)^2))$; whereas
   - every depth-$d$ Frege proof of $\tau_{d,n}$ requires exponential size $\exp(n^{\Omega(1)})$ (so $\mathcal{F}_d$ does not p-simulate $\mathcal{F}_{d+1}$).
2. *Superpolynomial separation with polynomial upper bound (Impagliazzo–Krajíček 2002):* For every fixed integer $d \ge 2$, there exists a family of constant-depth tautologies with polynomial-size depth-$d$ Frege proofs that require superpolynomial size in depth-$(d-1)$ Frege.

## Depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- J. Krajíček, "Lower bounds to the size of constant-depth propositional proofs", *Journal of Symbolic Logic* 59(1):73–86, 1994, [doi:10.2307/2275250](https://doi.org/10.2307/2275250) (Theorem 4.1: depth-$(d+1)$ vs. depth-$d$ Frege separation).
- R. Impagliazzo and J. Krajíček, "A note on conservativity relations among bounded arithmetic theories", *Mathematical Logic Quarterly* 48(3):375–377, 2002, [doi:10.1002/1521-3870(200204)48:3%3C375::AID-MALQ375%3E3.0.CO;2-L](https://doi.org/10.1002/1521-3870(200204)48:3%3C375::AID-MALQ375%3E3.0.CO;2-L) (superpolynomial separation between consecutive constant-depth Frege levels).
