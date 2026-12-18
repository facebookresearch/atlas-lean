# Extracting a Scott word from a final configuration

Fix a machine $M$ with input/output alphabet $A$. For an output word $w\in A^*$, let $C_{\mathrm{fin}}(w)$ be its designated final configuration for $w$. There is a finalization term that takes a continuation value $k$ and $\ulcorner C_{\mathrm{fin}}(w)\urcorner_M$ and passes $\ulcorner w\urcorner_A$ to $k$. Extraction takes time linear in the size of the final configuration. It converts the represented output from the tape alphabet to $A$.

## Depends on

- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md)
- [Scott encoding of symbols and words](scott-encoding-of-symbols-and-words.md)
- [Scott encoding of a tape configuration](scott-encoding-of-a-tape-configuration.md)
- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

- [Changing the alphabet of a Scott word](changing-the-alphabet-of-a-scott-word.md)

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (the finalization term, its cost in the size of the configuration, and alphabet conversion).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §5, Lemma 5.2 (extraction from a final configuration for the output word).
