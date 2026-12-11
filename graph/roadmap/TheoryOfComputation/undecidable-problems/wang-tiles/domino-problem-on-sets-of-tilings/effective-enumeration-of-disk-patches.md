# Effective enumeration of the patches used in the disk test

Specify the finite representation of patterns and the effective finite search needed in the local test. For a fixed finite rhombus shapeset, the inputs in the source are a radius $n$, a finite list of forbidden geometric patterns, and a finite colored tileset. The required output is the list of matching minimal-radius-$n$ patches, up to translation, whose color-erasures avoid that list.

## Depends on

- [The finite disk test for a rhombus tiling](finite-disk-test-for-rhombus-tilings.md)

## Proof depends on

None.

## Expansion

The proposed procedure first lists patches of the given radius and then filters them by pattern occurrence. The expansion must account for how the finite list is computed and how its completion is detected for the stated geometric data.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and C. Noûs, [“The Domino Problem Is Undecidable on Every Rhombus Subshift”](https://doi.org/10.1007/978-3-031-33264-7_9), DLT 2023, LNCS 13911, pp. 100–112; §2.1, the minimal-radius convention, and §3.1, Lemma 15 and its use in Proposition 16 of [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1).
