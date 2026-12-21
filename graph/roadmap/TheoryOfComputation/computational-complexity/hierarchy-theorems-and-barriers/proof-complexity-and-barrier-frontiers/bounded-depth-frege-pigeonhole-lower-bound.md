# Exponential lower bound for bounded-depth Frege proofs of the pigeonhole principle

For every fixed formula depth $d \ge 1$, every depth-$d$ Frege refutation of the pigeonhole principle $\mathrm{PHP}^{n+1}_n$ requires size $\exp(\Omega(n^{\delta_d}))$ for a constant $\delta_d > 0$, separating bounded-depth Frege from unrestricted Frege.

## Statement

For every integer depth $d \ge 1$, there exist constants $\delta_d > 0$ (depending only on $d$) and $n_0(d) \ge 1$ such that for all $n \ge n_0(d)$, every depth-$d$ Frege refutation of the pigeonhole principle $\mathrm{PHP}^{n+1}_n$ has size at least

$$
\exp\bigl(n^{\delta_d}\bigr).
$$

Combined with the existence of polynomial-size unrestricted Frege proofs of $\mathrm{PHP}^{n+1}_n$, this yields an exponential separation between bounded-depth Frege and general Frege systems.

## Expansion

Decompose the Pitassi–Beame–Impagliazzo / Krajíček–Pudlák–Woods lower bound into four modules:

1. *PHP decision trees ($k$-evaluations)*: define branching decision trees querying a pigeon's assigned hole or a hole's assigned pigeon, together with partial matching restrictions $\rho$.
2. *PHP switching lemma*: prove that a small-width disjunction of partial-matching conjunctions simplifies under a random partial matching restriction to a shallow PHP decision tree with exponentially small failure probability.
3. *Depth collapse of a small depth-$d$ Frege proof*: apply $d$ rounds of PHP switching lemmas to represent every formula in a size-$\exp(n^{\delta_d})$ proof by a shallow $k$-evaluation tree satisfying local soundness on every Frege inference rule.
4. *Contradiction at the empty clause*: show that any locally sound $k$-evaluation with $k < n'$ cannot assign $0$ to $\bot$ while assigning $1$ to all surviving $\mathrm{PHP}^{n'+1}_{n'}$ axioms.

## Depends on

- [Bounded-depth Frege proofs](../../../../Logic/proof-theory/proof-complexity/bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Proof depends on

- [Bounded-depth Frege proofs](../../../../Logic/proof-theory/proof-complexity/bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Polynomial-size Frege proofs of the pigeonhole principle](../../../../Logic/proof-theory/proof-complexity/extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/polynomial-size-frege-proofs-of-the-pigeonhole-principle.md)

## Background

- [Polynomial-size Frege proofs of the pigeonhole principle](../../../../Logic/proof-theory/proof-complexity/extended-frege-and-bounded-arithmetic/extended-and-substitution-frege/polynomial-size-frege-proofs-of-the-pigeonhole-principle.md): Unrestricted Frege systems admit polynomial-size proofs of $\mathrm{PHP}^{n+1}_n$.

## Sources

- T. Pitassi, P. Beame, and R. Impagliazzo, "Exponential lower bounds for the pigeonhole principle", *Computational Complexity* 3(2):97–140, 1993, [https://doi.org/10.1007/BF01200117](https://doi.org/10.1007/BF01200117).
- J. Krajíček, P. Pudlák, and A. Woods, "An exponential lower bound to the size of bounded depth Frege proofs of the pigeonhole principle", *Random Structures & Algorithms* 7(1):15–39, 1995, [https://doi.org/10.1002/rsa.3240070103](https://doi.org/10.1002/rsa.3240070103).
