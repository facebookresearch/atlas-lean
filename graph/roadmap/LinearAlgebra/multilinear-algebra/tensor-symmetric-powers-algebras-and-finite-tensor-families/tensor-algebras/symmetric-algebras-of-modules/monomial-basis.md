# A basis of a module gives a monomial basis of its symmetric algebra

Let $R$ be a commutative semiring, $M$ an $R$-semimodule with an $R$-basis $(b_i)_{i\in I}$, and $\iota\colon M\to\operatorname{Sym}_R(M)$ the canonical map. Then $\operatorname{Sym}_R(M)$ has an $R$-basis indexed by the finitely supported functions $e\colon I\to\mathbb N$, whose vector at $e$ is the monomial $\prod_{i} \iota(b_i)^{e(i)}$, a finite product. The index set $I$ need not be finite.

## Sources

- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Module.Basis.symmetricAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basis.lean#L71 "Module.Basis.symmetricAlgebra").
