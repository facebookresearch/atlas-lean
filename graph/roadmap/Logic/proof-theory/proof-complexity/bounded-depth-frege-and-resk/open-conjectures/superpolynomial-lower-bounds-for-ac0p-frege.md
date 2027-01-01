# Superpolynomial lower bounds for constant-depth Frege proofs with modular counting gates

Fix a prime $p$. Is there a family of polynomial-size unsatisfiable CNFs for which a superpolynomial lower bound holds: for every fixed depth $d$, every depth-$d$ AC$^0[p]$-Frege refutation of them has size $n^{\omega(1)}$? Exponential bounds are known for AC$^0$-Frege, but none for AC$^0[p]$-Frege.

Fix a prime $p$ and an integer $d \ge 2$. Formulas are built from propositional variables and the constants $0, 1$ with $\neg$, unbounded fan-in $\bigvee$ and $\bigwedge$, and unbounded fan-in connectives $MOD_{p,i}$ for $i \in \{0, \dots, p-1\}$. Variables and constants have depth $0$; a formula that begins with a connective has depth one more than the largest depth among its arguments, and depth $1$ if it has no arguments. On this page $LK_d(MOD_p)$ denotes a variant of the calculus of that name in [Constant-depth Frege systems with $MOD_p$ connectives](../bounded-depth-frege-systems/ac0p-frege-systems.md). The linked calculus has neither constants nor a primitive conjunction, and measures depth by alternations of connectives; the variant has both, and the depth just defined. It is Gentzen's sequent calculus with its structural rules (weakening, contraction, exchange, cut), the initial sequents $0 \Rightarrow$ and $\Rightarrow 1$, and its introduction rules for $\neg$, $\bigvee$ and $\bigwedge$, in which every formula of every sequent has depth at most $d$, extended by the modular counting axiom schemas of Buss, Impagliazzo, Krajíček, Pudlák, Razborov and Sgall: for every list $\Gamma$ of formulas, every formula $\psi$ and every $i \in \{0, \dots, p-1\}$, all instances of depth at most $d$ of

$$
\Rightarrow MOD_{p,0}(\,), \qquad MOD_{p,i}(\,) \Rightarrow \quad (i \ne 0),
$$

$$
MOD_{p,i}(\Gamma, \psi) \Leftrightarrow \big(MOD_{p,i}(\Gamma) \wedge \neg\psi\big) \vee \big(MOD_{p,i-1}(\Gamma) \wedge \psi\big),
$$

with indices taken modulo $p$ and each equivalence given as two sequents. The input CNF $F$ is not a proof line of bounded depth chosen by the prover: each clause $C$ of $F$ enters as the initial sequent $\Rightarrow C$, a disjunction of literals of depth at most $2$. A refutation of $F$ is a derivation of the empty sequent from these initial sequents and the axioms, and its size is the number of symbols in it. The systems $LK_d(MOD_p)$, $d \ge 2$, together form AC$^0[p]$-Frege. Other Frege-style formalizations with a finite set of sound and implicationally complete rules over the same connectives change proof size polynomially and depth by an additive constant, so the question below, which quantifies over every fixed depth, does not depend on that choice. The two calculi called $LK_d(MOD_p)$ are not the same at a fixed $d$: in the linked one $\bigwedge$ must be expressed by $\neg$ and $\bigvee$, which can raise the depth. For lower bounds at every depth this makes no difference (Krajíček 2015, Section 1).

**Open question.** Is there a family $(F_n)_{n \ge 1}$ of unsatisfiable CNFs, where $F_n$ has $n$ variables and size $n^{O(1)}$, such that for every $d \ge 2$ and every $c > 0$, for all sufficiently large $n$, every $LK_d(MOD_p)$ refutation of $F_n$ has size greater than $n^c$?

The question is asked separately for each prime $p$; a family that works for all primes simultaneously would be a stronger result. Composite moduli lead to a different and harder question.

## Depends on

- [Constant-depth Frege systems with $MOD_p$ connectives](../bounded-depth-frege-systems/ac0p-frege-systems.md)

## Proof depends on

- [Lower bounds for constant-depth Frege with $MOD_p$ connectives from search-tree hardness](../modular-counting-principles/ac0p-frege-lower-bounds-from-search-trees.md)

## What would settle it

A superpolynomial lower bound for any explicit family, for one prime $p$ and every fixed depth, settles the question for that $p$; natural candidates include counting principles modulo a number coprime to $p$, Tseitin formulas modulo such a number, weak pigeonhole principles and random CNFs. Krajíček's reduction gives sufficient conditions, the hardness of certain search problems for shallow trees querying low-degree polynomials over $\mathbb{F}_p$, for depth-$d$ Frege lower bounds on the specified bounded-degree polynomial systems; this is one concrete route. Polynomial-size refutations, at some fixed depth, of every candidate family would show that those families cannot witness a positive answer.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Ajtai, and later Krajíček, Pudlák and Woods and Pitassi, Beame and Impagliazzo, proved superpolynomial and then exponential lower bounds for constant-depth Frege refutations of the pigeonhole principle. Lower bounds are known for constant-depth Frege extended by counting axioms modulo $p$ and for algebraic systems such as Nullstellensatz and polynomial calculus over $\mathbb{F}_p$, but not for AC$^0[p]$-Frege itself, even though the corresponding circuit class AC$^0[p]$ has strong lower bounds.

## Sources

- J. Krajíček, "A reduction of proof complexity to computational complexity for AC0[p] Frege systems", *Proceedings of the American Mathematical Society* 143 (2015), https://doi.org/10.1090/S0002-9939-2015-12610-X; arXiv:1311.2501v4.
- J. Krajíček, *Proof Complexity*, Encyclopedia of Mathematics and its Applications 170, Cambridge University Press, 2019.
- S. Buss, R. Impagliazzo, J. Krajíček, P. Pudlák, A. A. Razborov and J. Sgall, "Proof complexity in algebraic systems and bounded depth Frege systems with modular counting", *Computational Complexity* 6 (1996/1997).
- M. Ajtai, "The complexity of the pigeonhole principle", *Combinatorica* 14 (1994).
