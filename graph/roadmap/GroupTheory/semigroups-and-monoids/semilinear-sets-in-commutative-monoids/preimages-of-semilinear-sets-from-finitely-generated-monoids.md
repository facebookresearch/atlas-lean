# Preimages of semilinear sets under additive homomorphisms

Let $M$ and $N$ be commutative additive monoids and let $f\colon M\to N$ preserve zero and addition.
Assume that a finite set generates $M$ as an additive monoid. A subset of either monoid is semilinear if it is a finite union of translates of finitely generated additive submonoids. The union may be empty, and an empty generating set generates the zero submonoid.

For every semilinear subset $T$ of $N$, the preimage

$$
f^{-1}(T)=\{x\in M\mid f(x)\in T\}
$$

is semilinear in $M$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsSemilinearSet.preimage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Arithmetic/Presburger/Semilinear/Basic.lean#L234-L242 "IsSemilinearSet.preimage").
