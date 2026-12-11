# Scott encoding of a tape configuration

Fix a Turing machine $M$ with enumerated tape alphabet $\Gamma$ (including its blank) and enumerated state set $Q$. In a configuration $C=(u,a,v,q)$, $u$ and $v$ are the words to the left and right of the head in tape order, $a$ is the scanned symbol and $q$ is the state. Its representation is

$$
\ulcorner C\urcorner_M = \lambda k.\, k\,\ulcorner u^{\mathrm{rev}}\urcorner_\Gamma\,\langle a\rangle_\Gamma\,\ulcorner v\urcorner_\Gamma\,\langle q\rangle_Q .
$$

Here $u^{\mathrm{rev}}$ reverses the left word; the right word is not reversed. The corner brackets encode words and the angle brackets select individual symbols or states.

## Depends on

- [Input, output and resources of the single-tape simulation](input-output-and-resources-of-the-single-tape-simulation.md)
- [Scott encoding of symbols and words](scott-encoding-of-symbols-and-words.md)

## Proof depends on

Definition only; no proof prerequisites.

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (the configuration encoding).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §5, p. 10.
