# Extension by zero of a coordinate vector

Let $f:I\to J$ be an injection of sets and let $M$ be a set with a distinguished element $0$. For $i\in I$ and $a\in M$, write $u_{i,a}$ for the function on $I$ with value $a$ at $i$ and $0$ elsewhere, and use the same notation on $J$. For a finitely supported function $x:I\to M$, its extension $f_*x$ takes the value $x(k)$ at $f(k)$ for each $k\in I$ and $0$ off the image of $f$. Then

$$
f_*u_{i,a}=u_{f(i),a}.
$$

For the coordinate vectors $e_j=u_{j,1}$ in the Hurwitz series ring $H(A)$ of a commutative ring $A$ with identity, take $I=J=\{0,1,\ldots\}$ and $M=A$. Extension along $k\mapsto k+1$ on finitely supported sequences is [integration by prepending zero](weight-zero-integration.md), denoted by $P$. This instance reads $P(e_j)=e_{j+1}$ for every nonnegative integer $j$.

## Remarks

The source's claims beyond the statement above.

Zheng gives the iterated form in Proposition 2.1(b), (5) of the preprint. For nonnegative integers $j,n$, with $P^0$ the identity and $P^n$ denoting $n$ integrations,

$$
P^n(e_j)=e_{j+n},\qquad P^n(e_0)=e_n.
$$

## Sources

- Mathlib, [`Finsupp.embDomain_single`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Single.lean#L445 "Finsupp.embDomain_single"), with [`Finsupp.single`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Single.lean#L47 "Finsupp.single") and [`Finsupp.embDomain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Defs.lean#L417 "Finsupp.embDomain").
- S. Zheng, [*Interlacing, integrals of Hurwitz series and differential equations*](https://arxiv.org/pdf/2208.07697v1), arXiv:2208.07697v1 (2022), §2, p. 3, the integral after (1) and the coordinate vectors in (2); §2.1, p. 4, Proposition 2.1(b), (5), for the Hurwitz notation and the iterated shift. The [arXiv listing](https://arxiv.org/abs/2208.07697) gives no journal reference (read 2026-12-23).
