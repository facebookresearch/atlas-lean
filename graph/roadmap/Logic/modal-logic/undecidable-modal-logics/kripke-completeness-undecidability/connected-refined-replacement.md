# A general frame refuting a formula can be replaced by a connected, refined one

Let $S$ be a finite set of positive integers, $\mathcal L_S$ the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $S$, $(\mathbf W, P)$ a [general frame](general-frames-for-polymodal-logics.md) for $\mathbf K_S$, and $\alpha \in \mathcal L_S$ a formula that is not valid on $(\mathbf W, P)$. Then some [connected](connected-general-frame.md), [refined](refined-general-frame.md) general frame $(\mathbf W', P')$ for $\mathbf K_S$ has both of the following properties: each formula of $\mathcal L_S$ valid on $(\mathbf W, P)$ is also valid on $(\mathbf W', P')$, while $\alpha$ is not valid on $(\mathbf W', P')$.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)
- [Connected general frame](connected-general-frame.md)
- [Refined general frame](refined-general-frame.md)

## Proof depends on

- [The valid formulas of a general frame form a normal polymodal logic](frame-validities-are-normal.md) — the choice of $L$ for the canonical construction.
- [Canonical worlds and accessibility for a normal polymodal logic](canonical-worlds.md) — the sets $\widehat\varphi$ and the test for $X R_i Y$.
- [The canonical general frame validates exactly the given polymodal logic](canonical-general-frame.md) — validity for all admissible valuations, not only the canonical one.
- [Point-generated subframes of an n-frame](../products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/point-generated-subframes.md) — reachability from a world refuting $\alpha$.
- [Validity on a generated subframe of a general frame](generated-subframe-validity.md) — restriction of the relations and the admissible sets to those reachable worlds.

## Sources

- S. K. Thomason, [*Undecidability of the Completeness Problem of Modal Logic*](https://matwbn.icm.edu.pl/ksiazki/bcp/bcp9/bcp9132.pdf), in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, especially pp. 341–342. Thomason states the replacement without proof on p. 342, pointing to bibliography items [4] for refinement and [7] for replacement (p. 345). The statement here restricts $S$ to finite sets, including the empty set.
- The proof dependencies use a different source for the constructions in the nonempty signature case: Marcus Kracht, [*Tools and Techniques in Modal Logic*](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf), Elsevier, 1999, author's corrected version, §2.1, p. 45 (nonzero number of modalities), §2.3, pp. 60–61 (frame theories), §2.8, pp. 86–88 (canonical frame) and §3.3, p. 112 (worlds reachable from a point and traces of admissible sets).
