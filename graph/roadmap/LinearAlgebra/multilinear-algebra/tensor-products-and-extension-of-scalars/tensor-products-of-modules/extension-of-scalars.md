# Linear maps out of an extension of scalars

Let $f:R\to S$ be a unital homomorphism of commutative semirings. Let $M$ be an $R$-semimodule and $N$ an $S$-semimodule. Regard $N$ as an $R$-semimodule through $f$, and give $S\otimes_R M$ its $S$-action on the first factor. There is an isomorphism of $S$-semimodules

$$
\operatorname{Hom}_R(M,N)\longrightarrow
\operatorname{Hom}_S(S\otimes_R M,N),\qquad
u\longmapsto\bigl(s\otimes m\mapsto s\,u(m)\bigr).
$$

On the left $S$ acts on the values in $N$. The inverse sends an $S$-linear map $w$ to $m\mapsto w(1\otimes m)$.

## Remarks

Conrad, Theorems 6.30–6.31 (pp. 48–49), gives both maps for commutative rings; Altman and Kleiman, Corollary (8.11), gives the corresponding adjunction.

## Sources

- Keith Conrad, *Tensor Products*, PDF of 25 September 2025, <https://kconrad.math.uconn.edu/blurbs/linmultialg/tensorprod.pdf>, §6, pp. 35–36 (module structures), Theorems 6.30–6.31 and their proofs, pp. 48–49.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Corollary (8.11), p. 50 (extension/restriction adjunction).
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LinearMap.liftBaseChangeEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Lift.lean#L31 "LinearMap.liftBaseChangeEquiv"), [`LinearMap.liftBaseChange_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Lift.lean#L39 "LinearMap.liftBaseChange_tmul"), [`LinearMap.liftBaseChangeEquiv_symm_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Lift.lean#L45 "LinearMap.liftBaseChangeEquiv_symm_apply").
