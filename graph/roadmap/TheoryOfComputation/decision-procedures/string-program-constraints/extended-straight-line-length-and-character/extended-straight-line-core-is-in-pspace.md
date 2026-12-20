# The concatenation-free extended straight-line core is in PSPACE

Satisfiability of a concatenation-free extended straight-line constraint $\Psi\in\mathrm{SL}_r^e$ is in PSPACE in the explicit size $|\Psi|$ of that formula.

The decision procedure guesses the relevant integer values, lengths, letter counts, and a letter for each character term. It checks the integer and Boolean character constraints against those guesses. It then checks for the guessed data by following the solution transducer for the string part on the fly. It stores the current transducer state and binary counts of lengths and letters. To realize the character constraint, each guessed letter must also be checked on its own track at its guessed valid position; checking the guessed Boolean equalities without this track check is not sufficient. Acceptance requires a final transducer state and agreement with the guessed counts. The procedure does not store the exponentially long words. The small-model bounds give polynomial-size guesses and counters, and Savitch's theorem converts the nondeterministic polynomial-space procedure to a deterministic one.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)
- [The complexity class PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Small models for the concatenation-free extended straight-line core](small-models-for-extended-straight-line-core.md)
- [Acyclic transducer constraints are PSPACE-complete](../acyclic-transducer-constraints-are-pspace-complete.md) (the solution transducer in its expansion, with the polynomial-space state and transition checks of Proposition 14).
- [Savitch's theorem](../../../complexity-classes/savitch.md)

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5.1.3 (Proposition 14 and its use in the on-the-fly algorithm) and §5 (the position guard and interpretation of character terms).
