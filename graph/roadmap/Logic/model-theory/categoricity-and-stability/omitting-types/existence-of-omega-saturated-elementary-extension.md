# Every first-order structure has an ω-saturated elementary extension

Let $L$ be a first-order language with equality (in particular, a countable first-order language) and $M$ a nonempty $L$-structure.

Then there exist an [$\omega$-saturated](omega-saturated-structure.md) nonempty $L$-structure $N$ and an elementary embedding $e \colon M \hookrightarrow_e N$.

The statement holds for arbitrary first-order languages $L$ and includes finite structures $M$.

## Proof sketch

At each stage choose an infinite cardinal bounding the sizes of the language, the current model and its set of complete $1$-types. Apply [simultaneous realization](../saturated-models/exists-elementary-embedding-forall-is-re.md) to obtain the next elementary extension. This also realizes types over any subset of the current model: by compactness, each such type extends to a complete type over the whole model. The union of this elementary $\omega$-chain is elementary, and every finite parameter set lies in some stage, so every complete $1$-type over it is realized at the next stage.

## Depends on

- [ω-saturated first-order structure](omega-saturated-structure.md)

## Proof depends on

- [Realizing all types over a model](../saturated-models/exists-elementary-embedding-forall-is-re.md)
- [Tarski–Vaught elementary chain theorem](../elementary-chains-and-their-unions/to-elementary-embedding.md)
- [Exists comp eq](../elementary-chains-and-their-unions/exists-comp-eq-2.md)
- [Compactness for types](../saturated-models/exists-forall-param-sentence-mem.md)
- [Comp elementary Embedding](../saturated-models/comp-elementary-embedding.md)

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 10 (`syllabus_week_8.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_8.pdf), University of Amsterdam, Spring 2016, §2, Theorem 10.4, pp. 2–3 (proved for $\kappa = \omega$ as the colimit of an $\omega$-indexed elementary chain iterating Lemma 10.5; Definition 10.1 on p. 1 assumes infinite structures, whereas Theorem 10.4 states the result for every structure).
