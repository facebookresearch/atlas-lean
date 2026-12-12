# Equivalent valuations are trivial on the same base

Let $A$ be a commutative semiring, $B$ a unital ring with an $A$-algebra structure, and $\iota:A\to B$ its structure map. Let $v_1,v_2$ be multiplicative nonarchimedean valuations on $B$. Their targets may be different linearly ordered commutative monoids with zero. Assume they are equivalent in the sense that for all $x,y\in B$,

$$v_1(x)\le v_1(y)\quad\Longleftrightarrow\quad v_2(x)\le v_2(y).$$

Then $v_1$ is trivial on $A$ if and only if $v_2$ is trivial on $A$. On each side this means that every nonzero base scalar has image of value one in the corresponding target.

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, version of 23 September 2026, §1, Proposition 1.17, pp. 11–12, for nontrivial real-valued valuations on a field, where equivalent valuations differ by a positive power. The pinned assertion uses equivalence of value comparisons and does not require either ambient valuation to be nontrivial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.IsEquiv.isTrivialOn_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Basic.lean#L780 "Valuation.IsEquiv.isTrivialOn_iff").
