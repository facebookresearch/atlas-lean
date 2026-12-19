# The residue bound at Kolyvagin primes

Use the imaginary quadratic hypotheses on $E,K,p$ and the prime convention of [Kolyvagin primes controlling the dual Selmer group](kolyvagin-primes-controlling-the-dual-selmer-group.md). Fix a Heegner system $P_n\in E(H_n)$ for $(E,K)$, where $H_n$ is the ring class field of conductor $n$ for $(n,N)=1$. This means the points satisfy the norm and reflection laws of Darmon's Definition 3.12. Put $P_K=\operatorname{Tr}_{H_1/K}P_1$. Suppose $P_K\notin pE(K)$.

For a finite set $S$ of Kolyvagin primes, let $H^1_{(S)}(K,E[p])$ consist of classes satisfying the local Kummer conditions outside $S$. Denote by $H^1_s(K_\ell,E[p])$ the quotient of local cohomology by its unramified subgroup. Let $\partial_S$ collect the residues:

$$
\partial_S:H^1_{(S)}(K,E[p])\longrightarrow\bigoplus_{\ell\in S} H^1_s(K_\ell,E[p]).
$$

There is a finite $S$ controlling the dual Selmer group for which $\partial_S$ is surjective on the $\varepsilon$-eigenspaces of complex conjugation and has cokernel of dimension at most one over $\mathbb F_p$ on the $-\varepsilon$-eigenspaces, where $\varepsilon$ is the sign of $L(E/\mathbb Q,s)$.

## Depends on

- [Kolyvagin primes controlling the dual Selmer group](kolyvagin-primes-controlling-the-dual-selmer-group.md)
- [The Heegner point of an elliptic curve over an imaginary quadratic field](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md), for the trace to $K$ at conductor one
- [Ring Class Field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md), for $H_n$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the coefficients $a_\ell$ and the sign over $\mathbb Q$
- [Kummer Map](../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-kummer-map-of-an-elliptic-curve/kummer-map.md), for the local Kummer maps

## Proof depends on

- [Residue and sign of the Kolyvagin class at one prime](residue-and-sign-of-the-kolyvagin-class.md)
- [Chebotarev density theorem](../../algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md), for the Kolyvagin primes
- Simultaneous choice of the controlling primes with nonzero images of $P_K$ and nonzero values of the same one-prime lift at every other selected prime (Darmon, Proposition 10.23).
- Two-prime comparison of each paired residue with the value of that fixed lift, and the opposite sign on residues (Darmon, Proposition 10.22).

## Expansion

- Fix the Kummer lift at $\ell_1$ by descent from the derived point, with the sign of the inflated cocycle. Verify the simultaneous choice of $S=\{\ell_1,\ldots,\ell_t\}$ with this lift and use it unchanged for every $j>1$. Distinguish the singular residue at $\ell_1$ from the unramified values at the other primes.
- Construct the two-prime classes from the product of the derivatives at $\ell_1$ and $\ell_j$ for $j>1$. Prove the residue comparison with the one-prime class and the opposite sign on residues.
- Calculate both local eigenspace dimensions and establish independence of the single-prime and paired-prime residue vectors in their respective eigenspaces.

## Sources

- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=45), CBMS 101 (2004), author's pagination, §§3.4–3.5, Propositions 3.10–3.11 and Definition 3.12, pp. 35–36, for the norm and reflection conditions; Chapter 10, p. 113, for the trace.
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=124), CBMS 101 (2004), author's pagination, §10.1, pp. 114–116, the singular quotient, Definition 10.12 and the control condition after (10.1).
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=131), CBMS 101 (2004), author's pagination, §10.2, Proposition 10.22, p. 121, for the two-prime input; §10.3, Proposition 10.23 and (10.12), p. 121, for the choice of primes and the residue map; Steps 1–2, p. 122, for its two eigenspace bounds under the hypothesis of Theorem 10.2, p. 113.
