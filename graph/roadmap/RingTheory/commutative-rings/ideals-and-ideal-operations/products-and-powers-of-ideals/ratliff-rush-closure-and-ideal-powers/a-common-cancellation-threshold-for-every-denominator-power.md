# A common cancellation threshold for every denominator power

Let $I$ be an ideal of a commutative Noetherian ring $R$ with identity. Fix a non-zero-divisor $a\in I$, meaning that multiplication by $a$ is injective on $R$. Use ordinary powers, with $I^0=R$, and write $(J:B)=\{z\in R:zB\subseteq J\}$ for the colon of two ideals.

There is an integer $m\ge 1$ such that

$$
(I^{n+k}:I^k)=I^n\qquad\text{for all integers }n\ge m\text{ and }k\ge 1.
$$

The same $m$ works for every denominator exponent $k$. More precisely, take any Artin–Rees index $c\ge 0$ satisfying

$$
(a)\cap I^t=I^{t-c}\bigl((a)\cap I^c\bigr)\qquad(t\ge c).
$$

In the associated graded ring $G=\bigoplus_{j\ge 0}I^j/I^{j+1}$, write $G_+=\bigoplus_{j\ge 1} I^j/I^{j+1}$. Let $D$ be the largest degree of a nonzero homogeneous element of $G$ annihilated by $G_+$. Set $D=-1$ if the annihilator of $G_+$ is zero. One may take

$$
m=\max\{1,c+D\}.
$$

## Depends on

- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Regular ideal](regular-ideal.md)
- [Colon of two ideals](../../operations-on-ideals/colon-ideal.md)
- [Ordinary powers by submodule multiplication](ordinary-powers-by-submodule-multiplication.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Associated graded ring of the adic filtration](../../../../local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-associated-graded.md)

## Proof depends on

- [Artin–Rees lemma](../../../../local-rings/adic-and-derived-completion/artin-rees-lemma.md), for existence of the index.
- [Eventual exclusion of leading terms killed by the whole ideal](eventual-exclusion-of-leading-terms-killed-by-the-whole-ideal.md), for the graded bound and cancellation by one copy of $I$.
- [Testing a generating set suffices for the colon of a submodule](../../colon-ideals-and-ideal-quotients/testing-a-generating-set.md), for the colon of a product.

## Sources

- L. J. Ratliff, Jr. and David E. Rush, [*Two Notes on Reductions of Ideals*](https://www.iumj.indiana.edu/IUMJ/FTDLOAD/1978/27/27062/pdf), *Indiana University Mathematics Journal* **27** (1978), 929–934, proof of Theorem 2.1, last paragraph of p. 929 and opening display and paragraph of p. 930, with the two exponents renamed; proof of (2.3.2), p. 931 (not read; unverified), for context only.
- The statement with this graded bound is derived here.
