# Conservative extensions in description logics

A deductive conservative extension adds axioms without changing what follows about concepts in a chosen signature. For ALCQIO, which adds qualified number restrictions, inverse roles, and nominals to ALC, the decision problem is undecidable. The reduction encodes tilings of finite rectangles with prescribed border tiles.

Without nominals, the deductive problem for ALCQI is 2EXPTIME-complete. The model-theoretic variant instead requires each model of the original TBox to expand, on the same domain and with the original names fixed, to a model of the union. Deciding model conservative extension of ALC TBoxes is already $\Pi^1_1$-hard.

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO interpretations](alcqio-interpretations.md)
- [ALCQIO TBoxes](alcqio-tboxes.md)
- [Deductive conservative extensions in ALCQIO](deductive-conservative-extensions.md)
- [Witness concepts characterize non-conservativity](witness-concepts-characterize-nonconservativity.md)
- [Finite-rectangle domino tiling reduces to ALCQIO non-conservativity](domino-tiling-reduces-to-nonconservativity.md)
- [Conservative extensions in ALCQIO are undecidable](alcqio-conservative-extensions-are-undecidable.md)
- [Geometric axioms for the domino encoding](tiling-grid-geometry-axioms.md)
- [The tile axioms enforce unique labels and local matching](tiling-tbox-local-matching.md)
- [Infinite forward paths or unequal square endpoints admit an expansion](tiling-defects-admit-expansion.md)
- [The square-closing concept in the domino reduction](tiling-square-closure-concept.md)

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §2.1, Definition 2 and Theorem 3, p. 455 (model-conservative extension and its hardness); §3, Theorem 4, p. 455 (ALCQI); §4, Definition 16 and Theorem 17, pp. 457–458 (ALCQIO and the reduction).
