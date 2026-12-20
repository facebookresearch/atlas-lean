# High iterated images equal the stable image

Let $R$ be a unital semiring, not necessarily commutative, and $M$ a left $R$-semimodule. Suppose $M$ is Artinian: every decreasing sequence of $R$-subsemimodules eventually stays constant.

For an $R$-linear endomorphism $f:M\to M$, there is a natural number $N$ such that for every $n\ge N$,

$$ f^n(M)=\bigcap_{m\ge0} f^m(M). $$

Powers denote iteration, with $f^0$ the identity. The intersection runs over all natural numbers, and $N$ may depend on $f$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (16.26), p. 100, for the descending chain condition on submodules over a commutative ring. The equality with the intersection of the iterated images for semimodules is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LinearMap.eventually_iInf_range_pow_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L196 "LinearMap.eventually_iInf_range_pow_eq").
