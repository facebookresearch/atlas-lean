# The language of an ε-NFA is the untimed language of an automaton with delay blocks

**Proposition (Chatterjee, Henzinger and Prabhu).** Let $\Sigma$ be a finite alphabet, let $A$ be a [nondeterministic finite automaton with $\epsilon$-moves](../../../automata-and-formal-languages/regular-languages-and-finite-automata/epsilon-nfa.md) over $\Sigma$ with a single initial state, and write $\mathcal L(A)$ for the language that $A$ accepts. The [automaton with delay blocks](automata-with-delay-blocks.md) $\mathcal A'$ with the same locations, starting location and accepting locations, output alphabet $\Sigma$, the set of delays $D = \{0\}$, and the transitions $\delta'(l, \sigma, 0) = \delta_A(l, \sigma)$ and $\delta'(l, \epsilon) = \delta_A(l, \epsilon)$ and no other transitions satisfies $U(\mathcal A') = \mathcal L(A)$.

## Depends on

- [Automata with delay blocks](automata-with-delay-blocks.md)
- [Nondeterministic automata with ε-moves](../../../automata-and-formal-languages/regular-languages-and-finite-automata/epsilon-nfa.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Every [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) over a finite alphabet is the untimed language of some ADB, and some ADBs have untimed languages that are not regular (Theorem 1 (1), p. 12).

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*, Proceedings of the Tenth ACM International Conference on Embedded Software (EMSOFT 2012), ACM, 2012, pp. 43–52, doi:10.1145/2380356.2380370 (not read; unverified), read as the extended version arXiv:1207.7019v4, <https://arxiv.org/abs/1207.7019v4>, whose numbering is used here: Proposition 2 and its proof, p. 10, and Theorem 1 (1), p. 12.
