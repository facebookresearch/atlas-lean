# Faithfully flat comparison of integrability leaps

**Lemma (Tirado Hernández, Lemma 3.8, §3.2, p. 11).** Let $k\to L$ be a faithfully flat homomorphism of commutative rings, let $A$ be a finitely generated commutative $k$-algebra, and set $A_L=A\otimes_k L$. Write $\operatorname{IDer}_k(A;m)$ for the first components of length-$m$ Hasse–Schmidt derivations of $A$ over $k$, and use the analogous notation over $L$. Assume that for every finite $m\ge 1$ the map

$$
\Phi_m:L\otimes_k\operatorname{IDer}_k(A;m)\longrightarrow\operatorname{IDer}_L(A_L;m),\qquad
u\otimes\delta\longmapsto u\widetilde\delta
$$

is surjective, where $\widetilde\delta(a\otimes v)=\delta(a)\otimes v$ for $a\in A$ and $v\in L$. Then $A$ over $k$ and $A_L$ over $L$ have the same leap set. A leap at $s>1$ means that the module at length $s$ is strictly smaller than the module at length $s-1$.

## Depends on

- [Hasse–Schmidt integrability and leaps](hasse-schmidt-integrability-and-leaps/README.md) gives the terminology for a strict drop in integrability length.
- [Finitely generated algebra](../../generators-and-presentations-of-algebras/finitely-generated-algebra.md) specifies the hypothesis on $A$.
- [Scalar extension of Hasse–Schmidt derivations](scalar-extension-of-hasse-schmidt-derivations.md) shows that extending an $m$-integrable first component preserves $m$-integrability, so the map $\Phi_m$ has the stated codomain (Corollary 3.6 and the comparison map following it, §3.2, p. 10).

## Proof depends on

- [Injectivity of integrable derivation base change](injectivity-of-integrable-derivation-base-change.md) makes the two surjective maps at lengths $s-1$ and $s$ isomorphisms. Their formulas identify the inclusion over $L$ with the tensor of the inclusion over $k$.
- [Faithful flatness tested on nonzero modules](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithful-flatness-and-nonzero-modules.md) detects whether $\operatorname{IDer}_k(A;s-1)/\operatorname{IDer}_k(A;s)$ is zero. By exactness of tensoring, the tensor of this quotient with $L$ is the corresponding quotient over $L$.

## Sources

- María de la Paz Tirado Hernández, [*On the behavior of modules of $m$-integrable derivations in the sense of Hasse-Schmidt under base change*](https://doi.org/10.1016/j.aim.2020.107235), *Advances in Mathematics* **370** (2020), article 107235. [arXiv:1905.01704v1](https://arxiv.org/abs/1905.01704v1): Definition 1.15, p. 5; Lemma 3.8 and its proof, §3.2, p. 11.
