# Injectivity of integrable derivation base change

**Lemma (Tirado Hernández, Lemma 3.7(1), §3.2, p. 11).** Let $k\to L$ be a homomorphism of commutative rings with $L$ flat over $k$, let $A$ be a finitely generated commutative $k$-algebra, and put $A_L=A\otimes_k L$. For a finite integer $m\ge 1$, write $\operatorname{IDer}_k(A;m)$ for the module of first components of length-$m$ Hasse–Schmidt derivations of $A$ over $k$, and define $\operatorname{IDer}_L(A_L;m)$ in the same way. The $A_L$-linear map

$$
\Phi_m:L\otimes_k\operatorname{IDer}_k(A;m)\longrightarrow\operatorname{IDer}_L(A_L;m),\qquad
u\otimes\delta\longmapsto u\widetilde\delta
$$

is injective, where $\widetilde\delta(a\otimes v)=\delta(a)\otimes v$ for $a\in A$ and $v\in L$.

## Depends on

- [Finitely generated algebra](../../generators-and-presentations-of-algebras/finitely-generated-algebra.md) specifies the hypothesis on $A$.
- [Scalar extension of Hasse–Schmidt derivations](scalar-extension-of-hasse-schmidt-derivations.md) shows that extending the first component preserves $m$-integrability (Corollary 3.6, §3.2, p. 10).

## Sources

- María de la Paz Tirado Hernández, [*On the behavior of modules of $m$-integrable derivations in the sense of Hasse-Schmidt under base change*](https://doi.org/10.1016/j.aim.2020.107235), *Advances in Mathematics* **370** (2020), article 107235. [arXiv:1905.01704v1](https://arxiv.org/abs/1905.01704v1): Definition 1.13 and Lemma 1.14(3), pp. 4–5; Corollary 3.6 and the comparison map following it, §3.2, p. 10; Lemma 3.7(1), §3.2, p. 11.
