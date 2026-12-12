# Changing the alphabet of a Scott word

Fix an enumerated finite input alphabet $A$ and its extension $\Gamma=A\sqcup\{\square\}$, with the blank last. For every $w\in A^*$ write $\ulcorner w\urcorner_A$ and $\ulcorner w\urcorner_\Gamma$ for its two Scott representations. There are terms $\mathsf{lift}$ and $\mathsf{flat}$ which, for a continuation value $k$, perform the conversions

$$
\begin{aligned}
\mathsf{lift}\,k\,\ulcorner w\urcorner_A &\longrightarrow^* k\,\ulcorner w\urcorner_\Gamma,\\
\mathsf{flat}\,k\,\ulcorner w\urcorner_\Gamma &\longrightarrow^* k\,\ulcorner w\urcorner_A.
\end{aligned}
$$

Each conversion takes time linear in $|w|$, measured in β-steps up to the displayed application of $k$.

## Depends on

- [Scott encoding of symbols and words](scott-encoding-of-symbols-and-words.md)
- [Terms and weak reduction of the deterministic λ-fragment](terms-and-weak-reduction-of-the-deterministic-lambda-fragment.md)

## Proof depends on

- [Bounded unfolding of the call-by-value fixpoint](bounded-unfolding-of-the-call-by-value-fixpoint.md)
- [Prefixing a Scott word in constant time](prefixing-a-scott-word-in-constant-time.md)

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, pp. 35–36 (linear-time change of alphabet and the continuation parameter).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §4, Lemmas 4.2 and 4.3 (the two conversions for the blank extension).
