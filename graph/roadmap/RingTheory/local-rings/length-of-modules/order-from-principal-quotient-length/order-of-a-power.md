# The order of a power of a nonzerodivisor

In a commutative ring $R$ with identity let $a$ be a nonzerodivisor, and let $n$ be a natural number. With $\operatorname{ord}_R(x)=\ell_R(R/(x))$, one has

$$\operatorname{ord}_R(a^n)=n\,\operatorname{ord}_R(a).$$

Multiplication by $n$ denotes repeated addition in the extended natural numbers; at $n=0$ it is the empty sum, also when the order of $a$ is infinite.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.121.1, Tag 02MC](https://stacks.math.columbia.edu/tag/02MC), for the additive law on products in the one-dimensional semilocal Noetherian case; the pinned formula for powers uses extended lengths.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.ord_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L145 "Ring.ord_pow").
