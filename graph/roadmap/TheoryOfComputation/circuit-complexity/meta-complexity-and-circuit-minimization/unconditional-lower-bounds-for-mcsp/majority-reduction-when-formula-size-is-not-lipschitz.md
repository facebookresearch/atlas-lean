# Majority reduces to depth-$d$ formula minimization when formula size is not Lipschitz

Let $d\ge2$. For a positive integer $n$, let $q$ be the smallest power of two such that $n\le\sqrt q/2$. For a power of two $m$ and a real number $c$, say that [depth-$d$ formula size](depth-d-formula-size-and-ac0d-mcsp.md) is *$c$-Lipschitz at length $m$* if changing a single position of a truth table $T\in\{0,1\}^m$ changes $\mathrm{CC}_{\mathrm{AC}^0_d}(T)$ by at most $c$. An *$\mathrm{AC}^0$ truth-table oracle circuit* on $x_1,\dots,x_n$ is a circuit whose inputs are $x_1,\dots,x_n$ and the constants $0$ and $1$, with NOT gates, AND and OR gates of unbounded fan-in, and oracle gates, in which no directed path joins two oracle gates; its *depth* is the largest number of gates on a path from an input to the output, and its size is its number of wires. With oracle $(\mathrm{AC}^0_d)$-MCSP, an oracle gate reads a string $T$ on some of its input wires and a number $s$ written in binary on the others, and outputs $1$ exactly when $(T,s)$ belongs to $(\mathrm{AC}^0_d)$-MCSP.

There are constants $C$ and $n_0$, depending only on $d$, such that the following holds for every $n\ge n_0$. If, for both $m\in\{q^{10},q^{50}\}$, depth-$d$ formula size is not $m^{1/4}$-Lipschitz at length $m$, then:

1. for every $w\in\{1,\dots,n\}$, some depth-$7$ $\mathrm{AC}^0$ truth-table oracle circuit with at most $Cn^{249}$ wires accepts, with oracle [$(\mathrm{AC}^0_d)$-MCSP](depth-d-formula-size-and-ac0d-mcsp.md), exactly the strings in $\{0,1\}^n$ with exactly $w$ ones;
2. some depth-$8$ $\mathrm{AC}^0$ truth-table oracle circuit with at most $Cn^{250}$ wires computes [majority](../../../complexity-classes/time-and-space-complexity-classes/majority-dec.md) on $\{0,1\}^n$ with oracle $(\mathrm{AC}^0_d)$-MCSP.

## Depends on

- [Depth-$d$ formula size and the problem $(\mathrm{AC}^0_d)$-MCSP](depth-d-formula-size-and-ac0d-mcsp.md)
- [The majority language](../../../complexity-classes/time-and-space-complexity-classes/majority-dec.md)

## Proof depends on

- [Negation preserves depth-$d$ formula size](negation-preserves-depth-d-formula-size.md)
- [Direct product theorem for depth-$d$ formula size](direct-product-theorem-for-depth-d-formula-size.md)
- [Bertrand's postulate for consecutive primes](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/bonse-s-inequality/bonse-nth-succ-lt.md)

## Sources

- Rahul Ilango, "Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]", *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, LIPIcs 151, paper 34, https://doi.org/10.4230/LIPIcs.ITCS.2020.34 (Section 2 for $c$-Lipschitz functions and truth-table oracle circuits; Section 4 before Section 4.1 for $q$ and the case split; Section 4.2: Propositions 4.2–4.4, Lemma 4.6, Proposition 4.7, and Theorem 4.8 with its proof, Claims 4.9 and 4.10).
