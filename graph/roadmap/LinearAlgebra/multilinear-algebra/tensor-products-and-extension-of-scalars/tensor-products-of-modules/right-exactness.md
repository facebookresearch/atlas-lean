# Right exactness of tensoring: equality of image and kernel

Let $R$ be a commutative ring with identity. Let $u:L\to M$ and $v:M\to N$ be linear maps of $R$-modules such that $v$ is surjective and $\operatorname{im}(u)=\ker(v)$. For every $R$-module $P$, put $u_P=u\otimes\mathrm{id}_P$ and $v_P=v\otimes\mathrm{id}_P$. Then, inside $M\otimes_R P$,

$$
\operatorname{im}(u_P)=\ker(v_P).
$$

## Remarks

For the assertion about the last arrow of the right-exact sequence, see [Tensor products of surjective module maps are surjective](surjections.md).

## Sources

- The Stacks Project, revision 58aa526, Algebra, Lemma 10.12.10, <https://stacks.math.columbia.edu/tag/00DF>, exactness at the middle term.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`rTensor_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean#L394 "rTensor_exact").
