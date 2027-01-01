# The complemented degrees below a super pr-sparse degree form an effectively dense Σ⁰₂-Boolean algebra

Let $A$ be a [super pr-sparse set](super-pr-sparse-sets.md), let $a=\deg^{pr}_m(A)$ in [$\mathbf C^{pr}_m$](primitive-recursive-m-reducibility-and-degrees.md), and let

$$
B(a)=\{b\in\mathbf C^{pr}_m:\exists c\,(b\wedge c=0\text{ and }b\vee c=a)\}
$$

be the set of complemented elements below $a$. Fix an effective list $(X_e)_{e\in\mathbb N}$ of the primitive recursive sets and let $\mathcal C=(\mathbb N;\vee,\wedge,\overline{\,\cdot\,};\approx)$, where the number $e$ stands for the set $A\cap X_e$: computable operations send $e$ and $e'$ to indices of $X_e\cup X_{e'}$, of $X_e\cap X_{e'}$ and of $\mathbb N\setminus X_e$, and $e\approx e'$ holds when the symmetric difference of $A\cap X_e$ and $A\cap X_{e'}$ is primitive recursive. Then:

1. $\mathcal C$ is an effectively dense [$\Sigma^0_2$-Boolean algebra](sigma-n-boolean-algebras-and-their-ideals.md);
2. the map sending the class of $e$ to $\deg^{pr}_m(A\cap X_e)$, read as $0$ when $A\cap X_e=\emptyset$, is an isomorphism from the quotient of $\mathcal C$ onto $B(a)$ with the order of $\mathbf C^{pr}_m$.

So $B(a)$ is, up to this identification, an effectively dense $\Sigma^0_2$-Boolean algebra.

## Depends on

- [Primitive recursive m-reducibility and the primitive recursive m-degrees](primitive-recursive-m-reducibility-and-degrees.md)
- [Super pr-sparse sets](super-pr-sparse-sets.md)
- [Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density](sigma-n-boolean-algebras-and-their-ideals.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, "Undecidability of the degree structure of primitive recursive $m$-reducibility", *Journal of Logic and Computation* 35(4), article exae074, 2025, doi:10.1093/logcom/exae074; read in arXiv:2311.15253v1, titled "A note on the degree structure of primitive recursive m-reducibility", <https://arxiv.org/abs/2311.15253v1>: Section 2 for $B(a)$, equation (1); Section 3, Proposition 3.2, with Notation 3.4, Lemma 3.5, Proposition 3.6 and Lemma 3.7 and their proofs, and Lemma 1.2.
