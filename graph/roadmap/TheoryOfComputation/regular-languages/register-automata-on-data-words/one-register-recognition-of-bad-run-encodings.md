# One register recognizes the complement of the run encodings

Given a four-counter lossy counter machine $M$, one can construct a nondeterministic register automaton $A$ with one register whose language is

$$
L(A)=(\Sigma\times\mathbb A)^*\setminus L_M,
$$

where $\Sigma$ consists of the locations, instructions and counters of $M$, $\mathbb A$ is the set of equality atoms, and $L_M$ is the language of reversal-encodings of runs from the initial zero configuration. The register stores input atoms; the nondeterminism does not guess new atoms.

## Depends on

- [Reversal-encodings of four-counter runs](reversal-encodings-of-lossy-counter-runs.md)
- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

None.

## Expansion

Separate the construction into the finite-alphabet check for the projected word and its control transitions, the check for a repeated atom in one valuation block, and the counter-specific checks between adjacent blocks. Establish that the resulting one-register automaton accepts the complement of the union over actual runs.

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4#page=30), *Logical Methods in Computer Science* 18(2), article 9 (2022), §8.2.1, construction preceding Lemma 8.2 and conditions (F1)–(F3.4), p. 9:30; §3 for the register model.
