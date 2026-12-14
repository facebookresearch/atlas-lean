# Simultaneous execution of the two word-problem searches

For the [encoded inputs and Boolean outputs](uniform-word-problem-inputs-and-outputs.md), fix the searches described in [identity-word detection by relators](identity-word-detection-by-relators.md) and [nonidentity-word detection by finite morphisms](nonidentity-word-detection-by-finite-morphisms.md). Their simultaneous execution is a uniform partial computable procedure on presentation–word pairs $(P,w)$.

It halts with $\mathrm{true}$ when the identity search detects its outcome, and with $\mathrm{false}$ when the finite-morphism search detects its outcome. If either search would detect its outcome after finitely many steps, the simultaneous procedure eventually detects that outcome and halts. No termination assertion is made when neither search detects its outcome.

## Depends on

- [Inputs and outputs for the uniform word problem](uniform-word-problem-inputs-and-outputs.md)
- [Identity-word detection by relator consequences](identity-word-detection-by-relators.md)
- [Nonidentity-word detection by finite morphisms](nonidentity-word-detection-by-finite-morphisms.md)

## Proof depends on

- [Inputs and outputs for the uniform word problem](uniform-word-problem-inputs-and-outputs.md)
- [Identity-word detection by relator consequences](identity-word-detection-by-relators.md)
- [Nonidentity-word detection by finite morphisms](nonidentity-word-detection-by-finite-morphisms.md)

## Expansion

Specify effective interleaving of the two searches, with both searches allowed to advance, and separate the partial-computability and finite-detection guarantees. The proof of Lemma 4.3 says to run the procedures simultaneously but does not separately state an interleaving lemma.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, *Decision problems for 3-manifolds and their fundamental groups*, Geom. Topol. Monogr. **19** (2015), 201–236, [doi:10.2140/gtm.2015.19.201](https://doi.org/10.2140/gtm.2015.19.201), [arXiv:1405.6274](https://arxiv.org/abs/1405.6274), Section 4, proof of Lemma 4.3, PDF p. 15.
