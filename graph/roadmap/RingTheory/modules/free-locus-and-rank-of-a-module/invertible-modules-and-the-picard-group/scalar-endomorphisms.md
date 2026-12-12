# Endomorphisms of an invertible semimodule are scalars

Let $R$ be a commutative semiring with identity. If $L$ is an invertible $R$-semimodule, the scalar-action map

$$
R\longrightarrow\operatorname{End}_R(L),\qquad r\longmapsto (x\mapsto rx)
$$

is bijective. Thus every linear endomorphism of $L$ acts by one uniquely determined scalar, even when no basis of $L$ has been specified.

## Sources

- Charles A. Weibel, [*The K-book*, Chapter I](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.I.pdf), author’s chapter PDF of 1 September 2012, §3, Lemma 3.3 and proof, p. 16, for the scalar endomorphism map of a line bundle over a commutative ring. The declaration also covers commutative semirings.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Invertible.toModuleEnd_bijective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L255 "Module.Invertible.toModuleEnd_bijective").
