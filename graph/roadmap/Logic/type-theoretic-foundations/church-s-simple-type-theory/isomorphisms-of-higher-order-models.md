# Isomorphisms of higher-order models

An isomorphism of Σ-models is a typewise bijection that respects application, the evaluation of every term and the truth values.

**Definition.** Let $\mathcal M^1 = (\mathcal D^1, @^1, \mathcal E^1, \upsilon^1)$ and $\mathcal M^2 = (\mathcal D^2, @^2, \mathcal E^2, \upsilon^2)$ be [Σ-models](higher-order-models-and-satisfaction.md). A *homomorphism* from $\mathcal M^1$ to $\mathcal M^2$ is a typed function $\kappa\colon \mathcal D^1 \to \mathcal D^2$ such that

- $\kappa(f) @^2 \kappa(a) = \kappa(f @^1 a)$ for all types $\alpha, \beta$, $f \in \mathcal D^1_{\alpha \to \beta}$ and $a \in \mathcal D^1_\alpha$;
- $\kappa(\mathcal E^1_\varphi(A)) = \mathcal E^2_{\kappa \circ \varphi}(A)$ for every formula $A$ and every assignment $\varphi$ into $\mathcal M^1$;
- $\upsilon^1(a) = \upsilon^2(\kappa(a))$ for every $a \in \mathcal D^1_o$.

A homomorphism $i$ from $\mathcal M^1$ to $\mathcal M^2$ is an *isomorphism* if there is a homomorphism $j$ from $\mathcal M^2$ to $\mathcal M^1$ such that, at each type, $j$ is the inverse of $i$. $\mathcal M^1$ and $\mathcal M^2$ are *isomorphic* if there is such an isomorphism; the relation is symmetric.

## Depends on

- [Higher-order models and satisfaction](higher-order-models-and-satisfaction.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definitions 3.9 (p. 1036, homomorphisms of applicative structures), 3.39 (p. 1044, Σ-homomorphisms) and 3.65 (p. 1053, homomorphisms and isomorphisms of Σ-models).
