# Derivations and square-zero lifts

Start with an algebra map into a ring $B$ and reduce it modulo a square-zero ideal $I$. How many maps have that same reduction? Relative to the original map, each lift is specified by a derivation with values in $I$. This question is different from asking whether a map given only in $B/I$ lifts at all.

## Derivations and their values

- [A relative derivation with values in a semimodule](relative-derivation.md)
- [Where two relative derivations agree](agreement-on-generators.md)
- [Postcomposing a derivation with a linear map](changing-the-target-semimodule.md)

## Differences and lifts

- [The difference of two algebra maps with the same reduction](difference-in-the-ideal.md)
- [Adding an ideal-valued derivation to an algebra map](adding-a-derivation.md)
- [Derivations parametrize the lifts of a fixed reduction](all-lifts-of-the-fixed-reduction.md)

## Related results

- [Unique correction of a standard étale root across a square-zero ideal](https://github.com/facebookresearch/atlas-lean/blob/a3061733fbbbe8281788cc2b1ae5d38f298106d2/graph/roadmap/RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/square-zero-root-correction.md)
- [Formal étaleness by unique lifting through square-zero ideals](https://github.com/facebookresearch/atlas-lean/blob/5bb65a28233edf84873b13f38951b158a86fe5d6/graph/roadmap/RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/formal-etaleness-by-unique-lifting.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [definition of relative derivations and change of target](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L33794-L33820), for derivations in the ring case.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 17.28.11 (Tag 01UP), statement and proof](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/modules.tex#L5007-L5051), for the description of sections relative to a chosen section.
