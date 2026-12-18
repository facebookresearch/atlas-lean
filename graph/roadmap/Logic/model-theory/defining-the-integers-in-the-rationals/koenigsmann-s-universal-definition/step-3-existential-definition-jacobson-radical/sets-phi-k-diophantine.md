# Koenigsmann's Corollary 15(a): the sets $\Phi_k$ are Diophantine

For each $k \in \{1, 3, 5, 7\}$, the set $\Phi_k \subseteq \mathbb{Q}$ is Diophantine over
$\mathbb{Q}$ with coefficients from $\mathbb{Z}$: there are $n \in \mathbb{N}$ and finitely many
polynomials $f_1, \dots, f_m \in \mathbb{Z}[t, y_1, \dots, y_n]$ such that a rational number $p$
lies in $\Phi_k$ if and only if there is $y \in \mathbb{Q}^n$ with $f_i(p, y) = 0$ for all $i$. Here
$\Phi_k$ is the set of rationals $p > 0$ with $p \equiv k \pmod{8\mathbb{Z}_{(2)}}$ such that every
prime $\ell$ at which $v_\ell(p)$ is odd satisfies $\ell \equiv 1$ or $\ell \equiv k \pmod 8$.

## Depends on

- [Koenigsmann's sets $\Phi_k$](sets-phi-k.md)
- [Diophantine subsets of a ring](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)

## Proof depends on

- [A rational number is nonpositive exactly when four rational squares can cancel it](../../poonen-s-universal-existential-definition/nonpositive-rationals-four-squares.md), for $p > 0$
- [Koenigsmann's Proposition 10(a)](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/reduced-trace-sum-set-three-three-add-tw.md), for $p \equiv k \pmod{8\mathbb{Z}_{(2)}}$
- [Koenigsmann's Proposition 10(b), $k = 3$, any class](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r3-eq-or.md)
- [Koenigsmann's Proposition 10(b), $k = 5$, any class](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r5-eq-or.md)
- [Koenigsmann's Proposition 10(b), $k = 7$, any class](../step-2-uniform-definition-of-local-rings/uniform-existential-definition-of-local-rings/koenigsmann-r7-eq-or.md)
- [Units of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$](../step-4-from-existential-to-universal/is-unit-integral-at-primes-subring-iff.md)
- [Koenigsmann's Remark 8(b) for $R^{\lbrack 3\rbrack}$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/is-diophantine-koenigsmann-r3.md)
- [Koenigsmann's Remark 8(b) for $R^{\lbrack 5\rbrack}$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/is-diophantine-koenigsmann-r5.md)
- [Koenigsmann's Remark 8(b) for $R^{\lbrack 7\rbrack}$](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/is-diophantine-koenigsmann-r7.md)
- [Sums $T_{a,b} + T_{c,d}$ with polynomial parameters are Diophantine](../step-2-uniform-definition-of-local-rings/uniform-diophantine-definitions-of-the-rings-r-k/is-diophantine-set-of-mem-reduced-trace.md)
- [Intersections of Diophantine sets are Diophantine](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/inter.md)
- [Projections of Diophantine sets are Diophantine](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/exists-proj.md)
- [Nonzeroness of a coordinate is Diophantine over a field](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set-of-ne-zero.md)

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in arXiv:1011.3424v2: Corollary 15(a), p. 13, states that each $\Phi_k$ is diophantine in $\mathbb{Q}$. Its proof, p. 14, observes that positivity of $p$ is a diophantine condition, that by Proposition 10(a) so is the congruence $p \equiv k \pmod{8\mathbb{Z}_{(2)}}$ for each $k \in \{1, 3, 5, 7\}$, and that when $v_2(p)$ is even and $k' \in \{3, 5, 7\}$, Proposition 10(b) gives $\mathbb{P}^{[k']}(p) = \emptyset$ exactly when $p \in (\mathbb{Q}^\times)^2 \cdot (R^{[k']}_p)^\times$. The numbering of Corollary 15 was not compared with the journal's.
