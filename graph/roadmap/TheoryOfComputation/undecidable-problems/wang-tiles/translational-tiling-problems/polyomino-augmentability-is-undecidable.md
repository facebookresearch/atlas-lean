# Polyomino augmentability is undecidable

No algorithm decides, from a finite polyomino tileset and a finite planar region, whether the region can be augmented by that tileset.

**Theorem (Yang).** An input consists of a finite set $\mathcal T$ of simply connected polyominoes and a finite region $\Gamma\subseteq\mathbb Z^2$, each given by finite lists of cells. It is undecidable whether $\Gamma$ is [augmentable by $\mathcal T$](augmentability-of-a-finite-region-by-polyominoes.md). Tiles may only be translated, and both the added part and the enlarged region must be tiled by the same $\mathcal T$.

This is a theorem about finite regions in the plane, not tilings in an arbitrary group or in higher dimension. The source claims no bound on the number or area of the input polyominoes.

## Depends on

- [Augmentability of a finite region by polyominoes](augmentability-of-a-finite-region-by-polyominoes.md)

## Proof depends on

- [Polyomino augmentability with a fixed tileset is undecidable](polyomino-augmentability-with-a-fixed-tileset-is-undecidable.md)

## Expansion

The fixed-tileset theorem immediately implies this result by allowing its one fixed tileset among the inputs. Yang also gives a direct reduction in Section 6: a finite input region encodes the initial tape word, while machine, border and filler tiles force an augmentation exactly when a one-way-infinite-tape Turing machine halts. The manuscript's Lemmas A.1 and B.1 supply proof detail for the Wang-tile-to-polyomino conversion and the machine simulation; no statement-level claim here rests on either appendix alone.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Locators use the author manuscript, arXiv:1212.3380v1: Theorem 6.1 and its general-case proof in Section 6, pp. 9–10; Lemma A.1 in Appendix A, pp. 14–15, and Lemma B.1 in Appendix B, p. 16, are proof detail only.
