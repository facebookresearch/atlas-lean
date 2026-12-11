# Undecidability of polynomial nonnegativity on the reciprocal grid

Let $S=\{1-1/n : n=1,2,3,\ldots\}$. Given an integer $k\ge 6$ and a polynomial $p\in\mathbb Z[x_1,\ldots,x_k]$, no algorithm decides whether $p(x)\ge 0$ for every $x\in S^k$. Equivalently, no algorithm decides whether $p$ takes a strictly negative value on $S^k$. The number of variables is part of the input, not a fixed constant.

The same decision problem can be written on the unshifted grid $U=\{1/n:n=1,2,\ldots\}$: given $k\ge 6$ and an integer polynomial $q$ in $k$ variables, it is undecidable whether $q(u)<0$ for some $u\in U^k$. Indeed, $p(x)=q(1-x_1,\ldots,1-x_k)$ is an integer polynomial, and the substitution interchanges $U^k$ and $S^k$ in both directions. This is the form used in the tournament reduction.

## Proof sketch

The negative solution to [Hilbert's tenth problem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) gives undecidability of polynomial nonnegativity on positive integer tuples: for an integer-valued polynomial $r$, the polynomial $r^2-1$ is negative exactly at the zeros of $r$. Unused variables can bring an input with fewer than six variables up to six.

To transfer the sign test, let $q$ be the integer polynomial to be tested and let $d$ be its total degree (take $d=0$ for the zero polynomial). Clear denominators after substituting $y_i=1/(1-x_i)$:

$$
p(x)=\left(\prod_{i=1}^k(1-x_i)^d\right)
q\!\left(\frac{1}{1-x_1},\ldots,\frac{1}{1-x_k}\right).
$$

This is an integer polynomial. At $x_i=1-1/n_i$ the factor in parentheses is positive and the arguments of $q$ are exactly $n_1,\ldots,n_k$. Thus the substitution preserves the sign in both directions.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), Lemma 3.1 (the unshifted grid), attributed to Blekherman, Raymond and Wei, Lemma 2.21.
- H. Hatami and S. Norine, “Undecidability of linear inequalities in graph homomorphism densities”, *J. Amer. Math. Soc.* 24 (2011), 547–565, [doi:10.1090/S0894-0347-2010-00687-X](https://doi.org/10.1090/S0894-0347-2010-00687-X). [arXiv:1005.2382v3](https://arxiv.org/abs/1005.2382v3), §5, p. 11: Lemma 5.1 and its proof.
