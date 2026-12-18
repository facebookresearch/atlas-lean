# Building the Scott-encoded initial configuration

Fix a machine $M$ and its input alphabet $A$. Write $C_{\mathrm{in}}(w)$ for its initial configuration on a word $w\in A^*$. There is an initialization term that takes a continuation value $k$ and the Scott code $\ulcorner w\urcorner_A$ and passes $\ulcorner C_{\mathrm{in}}(w)\urcorner_M$ to $k$. The number of β-steps to this application is linear in $|w|$. The input word is converted to its tape-alphabet representation before it is packaged into the configuration.

## Depends on

- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md)
- [Scott encoding of symbols and words](scott-encoding-of-symbols-and-words.md)
- [Scott encoding of a tape configuration](scott-encoding-of-a-tape-configuration.md)
- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

- [Changing the alphabet of a Scott word](changing-the-alphabet-of-a-scott-word.md)

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (the initialization term, its cost and the change of alphabet).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §5, Lemma 5.1.
