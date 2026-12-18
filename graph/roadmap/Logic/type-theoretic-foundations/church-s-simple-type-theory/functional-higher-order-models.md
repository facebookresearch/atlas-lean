# Functional higher-order models

A Σ-model is functional when objects of function type are determined by their values under application; this property is generally associated with functional extensionality.

**Definition.** An applicative structure $(\mathcal D, @)$ is *functional* if, for all types $\alpha$ and $\beta$ and all $f, g \in \mathcal D_{\alpha \to \beta}$, $f = g$ whenever $f @ a = g @ a$ for every $a \in \mathcal D_\alpha$. A [Σ-model](higher-order-models-and-satisfaction.md) $\mathcal M = (\mathcal D, @, \mathcal E, \upsilon)$ is *functional*, or has *property $\mathfrak f$*, if its applicative structure $(\mathcal D, @)$ is functional.

## Depends on

- [Higher-order models and satisfaction](higher-order-models-and-satisfaction.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definition 3.5 (pp. 1035–1036, functional applicative structures), the last paragraph of Definition 3.41 (p. 1045, functional Σ-models) and property $\mathfrak f$ of Definition 3.46 (p. 1046).
