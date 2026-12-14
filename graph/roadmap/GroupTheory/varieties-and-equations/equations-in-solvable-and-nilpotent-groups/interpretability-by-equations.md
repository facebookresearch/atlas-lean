# Diophantine sets and interpretability by equations

Equations in an algebraic structure $\mathcal M$ may contain constants from $\mathcal M$. A subset $D \subseteq \mathcal M^m$ is *Diophantine*, or *definable by equations*, if there is a finite system of equations $\Sigma(x_1, \dots, x_m, y_1, \dots, y_k)$ in the language of $\mathcal M$ with $D = \{(a_1, \dots, a_m) : \mathcal M \models \exists y_1 \dots \exists y_k\, \Sigma(a_1, \dots, a_m, y_1, \dots, y_k)\}$; formulas $\exists \bar y\, \Sigma(\bar x, \bar y)$ with $\Sigma$ a conjunction of equations are *Diophantine* (positive primitive) formulas.

A structure $\mathcal A$ in a language $\mathbb L$ is *interpretable by equations* (e-interpretable) in $\mathcal M$ if there are a subset $D \subseteq \mathcal M^n$ and a surjective *coordinate map* $\varphi \colon D \to \mathcal A$ such that $D$, the $\varphi$-preimage of the equality relation of $\mathcal A$, the $\varphi$-preimages of the graphs of the operations and relations of $\mathbb L$, and the $\varphi$-preimages of its constants are all definable by equations in $\mathcal M$.

## Depends on

- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, 2026, pp. 1–14, doi:10.1142/S0218196726400096; read as arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>, in the numbering of that version: Section 3.1, the definitions of Diophantine sets and of e-interpretability (introduced by Garreta, Miasnikov and Ovchinnikov).
