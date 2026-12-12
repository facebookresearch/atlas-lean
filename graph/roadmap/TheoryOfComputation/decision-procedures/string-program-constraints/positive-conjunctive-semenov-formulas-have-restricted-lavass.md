# Positive conjunctive formulas of Semënov arithmetic have restricted LAVASS

Every positive conjunction of linear equations and exponential equations $x_i = 2^{y_i}$ has a restricted LAVASS, of dimension twice the number of exponential equations, whose language encodes exactly its solutions.

Let

$$
\Phi(\boldsymbol{x}) \equiv A \cdot \boldsymbol{x} = \boldsymbol{b} \wedge \bigwedge_{i \in I} x_i = 2^{y_i},
$$

where $A \in \mathbb{Z}^{m \times n}$, $\boldsymbol{b} \in \mathbb{Z}^m$, $I$ is a finite index set, and $x_i$ and $y_i$ are variables from $\boldsymbol{x}$; this is a positive conjunctive formula of Semënov arithmetic, as defined for [generalised Semënov arithmetic](generalised-semenov-arithmetic.md). Then there is a [restricted LAVASS](restricted-labelled-affine-vass.md) $V$ of dimension $2|I|$ over the alphabet $\{0, 1\}^n$ and of size $(\|A\|_{1,\infty} + \|\boldsymbol{b}\|_\infty + 2)^{O(m + |I|)}$ such that $[\![L(V)]\!] = [\![\Phi]\!]$, where the size of an LAVASS is as defined in [labelled affine vector addition systems with states](labelled-affine-vector-addition-systems-with-states.md) and $\|A\|_{1,\infty}$, $\|\boldsymbol{b}\|_\infty$ are as in the [lemma on linear equation systems](linear-equation-systems-have-zero-closed-dfas.md).

## Depends on

- [Generalised Semënov arithmetic](generalised-semenov-arithmetic.md)
- [Restricted labelled affine VASS](restricted-labelled-affine-vass.md)
- [Labelled affine vector addition systems with states](labelled-affine-vector-addition-systems-with-states.md)
- [Solution sets of linear equation systems are recognised by zero-closed DFAs](linear-equation-systems-have-zero-closed-dfas.md)

## Proof depends on

- [A fixed restricted LAVASS defines the power relation](fixed-restricted-lavass-for-the-power-relation.md)
- [Closure properties of LAVASS languages](closure-properties-of-lavass-languages.md)
- [Languages of restricted LAVASS are closed under union, intersection and projections](languages-of-restricted-lavass-are-closed-under-union-intersection-and-projections.md)

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 3 (the opening paragraph for the alphabet of the system, and Lemma 8, which the source derives from Lemma 4, Lemma 6 and Proposition 7).
