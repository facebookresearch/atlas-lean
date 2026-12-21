# Emptiness of restricted LAVASS is in nondeterministic exponential space

Language emptiness of a restricted labelled affine VASS with $2d$ counters is decidable in nondeterministic space $|V| \cdot 2^{O(d)}$.

Let $V$ be a [restricted LAVASS](restricted-labelled-affine-vass.md) with $2d$ counters and size $|V|$, as defined for [LAVASS](labelled-affine-vector-addition-systems-with-states.md). Whether $L(V) = \emptyset$ is decidable in $\mathrm{NSPACE}(|V| \cdot 2^{O(d)})$, the [nondeterministic space class](../../complexity-classes/time-and-space-complexity-classes/nspace.md) with bound $|V| \cdot 2^{O(d)}$.

## Depends on

- [Restricted labelled affine VASS](restricted-labelled-affine-vass.md)
- [Labelled affine vector addition systems with states](labelled-affine-vector-addition-systems-with-states.md)
- [Nondeterministic space classes](../../complexity-classes/time-and-space-complexity-classes/nspace.md)

## Proof depends on

- [Witnessing certificates for restricted LAVASS](witnessing-certificates-for-restricted-lavass.md)

## Remarks

The source's claims beyond the statement above. Draghici, Haase and Manea write: "Finally, for technical convenience, we assume that for a restricted LAVASS, we have $|Q| \ge 2$. This is with no loss of generality, since if $|Q| = 1$ then deciding non-emptiness is trivial (the restricted LAVASS has non-empty language if and only if the only control state is accepting)." (Section 3, before Proposition 9).

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 3, Proposition 9, and its proof at the end of Section 5; the assumption $|Q| \ge 2$ is in Section 3, after Lemma 8.
