# Weihrauch reductions preserve computable solutions on computable inputs

Let $F$ and $G$ be partial multivalued functions between represented spaces with $F\le_W G$. If $G$ has a realizer sending every computable input name in its domain of instances to a computable output name, then $F$ has such a realizer as well. The hypothesis does not require the realizer itself to be computable.

## Proof sketch

For a realizer $g$ with this property, the proof uses the computable preprocessing and postprocessing of the reduction. On a computable input name $p$, both the transformed input and the answer of $g$ on it are computable, so postprocessing that answer together with $p$ gives a computable output.

## Depends on

- [Represented spaces, problems and realizers](../represented-spaces-and-realizers.md)
- [Weihrauch reducibility](../weihrauch-reducibility-of-problems.md)

## Proof depends on

None.

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Lemma 4.4(2) and its proof (p. 19).
