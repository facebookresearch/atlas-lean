# Extensional higher-order models

The class $\mathfrak M_{\beta\mathfrak{fb}}$ consists of the Σ-models that represent identity at every type, are functional, and have at most two truth values; it is the class of models with both functional and Boolean extensionality.

**Definition.** Let $\mathcal M = (\mathcal D, @, \mathcal E, \upsilon)$ be a [Σ-model](higher-order-models-and-satisfaction.md). $\mathcal M$ has

- *property $\mathfrak q$* if for every type $\alpha$ there is some $q^\alpha \in \mathcal D_{\alpha \to \alpha \to o}$ with $\upsilon(q^\alpha @ a @ b) = \mathsf T$ if and only if $a = b$, for all $a, b \in \mathcal D_\alpha$;
- *property $\mathfrak b$* if $\mathcal D_o$ has at most two elements.

$\mathfrak M_{\beta\mathfrak{fb}}$ is the class of Σ-models that have property $\mathfrak q$, property $\mathfrak b$ and property $\mathfrak f$ (they are [functional](functional-higher-order-models.md)). In a model with property $\mathfrak b$ one may take $\mathcal D_o = \{\mathsf T, \mathsf F\}$ with $\upsilon$ the identity.

## Depends on

- [Higher-order models and satisfaction](higher-order-models-and-satisfaction.md)
- [Functional higher-order models](functional-higher-order-models.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definition 3.40 with Figure 2 (p. 1044, the property $\mathfrak L^\alpha_=$), Definition 3.46 (pp. 1045–1046, properties $\mathfrak q$, $\mathfrak f$ and $\mathfrak b$, with the normalization of $\mathcal D_o$ after property $\mathfrak b$) and Definition 3.49 with Figure 4 (p. 1048, the class $\mathfrak M_{\beta\mathfrak{fb}}$).
