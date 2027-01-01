# Clifford algebra map induced by an isometry

Let $R$ be a commutative ring with identity, let $M_1,M_2$ be $R$-modules and let $Q_i$ be a quadratic form on $M_i$ for $i=1,2$. An $R$-linear map $f:M_1\to M_2$ satisfying $Q_2(f(v))=Q_1(v)$ for every $v\in M_1$ induces a unital $R$-algebra homomorphism

$$
C\ell(f):C\ell(M_1,Q_1)\longrightarrow C\ell(M_2,Q_2),\qquad
\iota_1(v)\longmapsto\iota_2(f(v)),
$$

where $\iota_i$ is the generating linear map into the corresponding Clifford algebra. Neither nondegeneracy of the forms nor injectivity of $f$ is assumed.

## Sources

- Mathlib, [`CliffordAlgebra.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/Basic.lean#L315-L328 "CliffordAlgebra.map") and its action on generators, [`CliffordAlgebra.map_apply_ι`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/Basic.lean#L335-L337 "CliffordAlgebra.map_apply_ι").
