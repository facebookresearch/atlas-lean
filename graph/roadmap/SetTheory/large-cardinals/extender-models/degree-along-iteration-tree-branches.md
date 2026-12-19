# Degree along iteration-tree branches without model drops

**Theorem (Steel, Theorem 3.8, clauses 1–2).** Let $k\le\omega$ and let $\mathcal T$ be a $k$-maximal iteration tree on a $k$-sound premouse. Write $T$ for its tree order, $D^{\mathcal T}$ for its model-drop set, and $\mathcal M_\gamma$ for the model at each stage $\gamma<\operatorname{lh}(\mathcal T)$, with $\Sigma_0$ code $C_0(\mathcal M_\gamma)$. At a successor stage $\xi+1<\operatorname{lh}(\mathcal T)$, write $E_\xi$ for the extender used and $\mathcal M^*_{\xi+1}$ for the initial segment to which it is applied. Define $\deg^{\mathcal T}(\xi+1)$ to be the largest $n\le\omega$ such that $\mathcal M_{\xi+1}=\operatorname{Ult}_n(\mathcal M^*_{\xi+1},E_\xi)$, and write $i^*_{\xi+1}:C_0(\mathcal M^*_{\xi+1})\to C_0(\mathcal M_{\xi+1})$ for the canonical ultrapower map. Suppose $(\alpha+1)\mathrel T\beta$ and $D^{\mathcal T}\cap(\alpha+1,\beta]_T=\emptyset$, where the interval excludes $\alpha+1$ and includes $\beta$.

1. Every successor stage $\xi+1$ in $(\alpha+1,\beta]_T$ has $\deg^{\mathcal T}(\xi+1)\le\deg^{\mathcal T}(\alpha+1)$.
2. If $\deg^{\mathcal T}(\alpha+1)=n$ and every successor stage in that interval also has degree $n$, then $i_{\alpha+1,\beta}\circ i^*_{\alpha+1}$ is an $n$-embedding from $C_0(\mathcal M^*_{\alpha+1})$ to $C_0(\mathcal M_\beta)$, where $i_{\alpha+1,\beta}$ is the canonical branch map.

The hypothesis permits a model drop at $\alpha+1$ itself: the composite starts at the initial segment used for that ultrapower. Steel points to Mitchell–Steel (1994), §4.7, for the induction on $\beta$, which uses the argument for Lemma 2.23, not just its statement.

## Depends on

- [Iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md)

## Proof depends on

- [The extenders of an iteration tree are close to the models they apply to](extenders-of-an-iteration-tree-are-close.md)
- [Preservation under close fine-structural ultrapowers](preservation-under-close-fine-structural-ultrapowers.md)
- [Canonical embeddings of fine-structural ultrapowers](canonical-embeddings-of-fine-structural-ultrapowers.md)

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf), §2.4, Lemmas 2.21 and 2.23 (pp. 19–20); §3.1, Lemma 3.6, Definition 3.7, and the degree and embedding assertions in clauses 1–2 of Theorem 3.8 and the proof reference following it (p. 26). Published in *Handbook of Set Theory*, Springer, 2010, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); locators refer to the preprint.
