# Multiplication by a nonzerodivisor adds orders

Let $a,b$ belong to a commutative ring $R$ with identity and let $b$ be a nonzerodivisor. Then

$$\operatorname{ord}_R(ab)=\operatorname{ord}_R(a)+\operatorname{ord}_R(b).$$

The order is the $R$-module length of the corresponding principal quotient; the sum is taken in $\mathbb N\cup\{\infty\}$. Only $b$ is required to act injectively by multiplication on $R$.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.121.1, Tag 02MC](https://stacks.math.columbia.edu/tag/02MC), for a semilocal Noetherian ring of dimension one and two nonzerodivisors; the pinned identity does not assume finite lengths or regularity of both factors.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.52.3, Tag 00IV](https://stacks.math.columbia.edu/tag/00IV), for the length identity of the underlying short exact sequence.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.ord_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L108 "Ring.ord_mul").
