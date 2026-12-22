# Languages of restricted LAVASS are closed under union, intersection and projections

The languages of restricted labelled affine VASS are closed under union, intersection, projections and inverses of projections.

Let $V_1, V_2$ be [restricted LAVASS](restricted-labelled-affine-vass.md) over a common alphabet, and let $h : \Gamma^* \to \Sigma^*$ be a projection, as defined in the [closure properties of LAVASS languages](closure-properties-of-lavass-languages.md). Then there are restricted LAVASS with languages $L(V_1) \cup L(V_2)$ and $L(V_1) \cap L(V_2)$; for every restricted LAVASS $V$ over $\Gamma$ there is one with language $h(L(V))$; and for every restricted LAVASS $V$ over $\Sigma$ there is one with language $h^{-1}(L(V))$.

## Depends on

- [Restricted labelled affine VASS](restricted-labelled-affine-vass.md)
- [Closure properties of LAVASS languages](closure-properties-of-lavass-languages.md)

## Proof depends on

None.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 3, Proposition 7.
