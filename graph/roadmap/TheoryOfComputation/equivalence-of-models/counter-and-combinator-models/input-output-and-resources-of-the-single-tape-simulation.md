# Input, output and resources of the single-tape simulation

The machine has one tape, a finite tape alphabet with a distinguished blank, a finite state set, an initial state, a final state and a transition function. A configuration records the word to the left of the head, the scanned symbol, the word to the right and the state.

## Expansion

Specify the two boundary configurations used in the construction: for a word $w$ they are $(\varepsilon,\square,w,q_{\mathrm{in}})$ on input and $(\varepsilon,\square,w,q_{\mathrm{fin}})$ on output. Here $\varepsilon$ is the empty word and $\square$ the blank. Record the left, right and stationary transitions, including moves beyond either represented tape end, and the time and tape-space measures of a run. In particular, distinguish the input/output alphabet from the tape alphabet and the final configuration for a given output from an arbitrary configuration in the final state. The convention to match is the single-tape construction used in the proof of Forster, Kunze and Roth’s Theorem 5.1, not a machine with separate input and output tapes.

## Depends on

No prerequisite beyond finite alphabets and words.

## Proof depends on

This is a model specification, not a theorem.

## Sources

- Beniamino Accattoli and Ugo Dal Lago, [“On the Invariance of the Unitary Cost Model for Head Reduction”](https://doi.org/10.4230/LIPIcs.RTA.2012.22), RTA 2012, §6, p. 36 (machine and four components of a configuration).
- Yannick Forster, Fabian Kunze and Marc Roth, [“The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space”](https://doi.org/10.1145/3371095), POPL 2020, §5, p. 27:14, Theorem 5.1 and its proof (machine used for the time and space bounds).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §5, p. 9 (transition convention and the designated boundary configurations).
