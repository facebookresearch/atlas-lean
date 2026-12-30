# Automata with delay blocks are closed under union

**Proposition (Chatterjee, Henzinger and Prabhu).** For [automata with delay blocks](automata-with-delay-blocks.md) $\mathcal A_1$ and $\mathcal A_2$ over the same output alphabet $\Sigma$ there is an ADB $\mathcal A$ with output alphabet $\Sigma$ such that $L(\mathcal A) = L(\mathcal A_1) \cup L(\mathcal A_2)$ and $U(\mathcal A) = U(\mathcal A_1) \cup U(\mathcal A_2)$.

## Depends on

- [Automata with delay blocks](automata-with-delay-blocks.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*, Proceedings of the Tenth ACM International Conference on Embedded Software (EMSOFT 2012), ACM, 2012, pp. 43–52, doi:10.1145/2380356.2380370 (not read; unverified), read as the extended version arXiv:1207.7019v4, <https://arxiv.org/abs/1207.7019v4>, whose numbering is used here: Proposition 5 and its proof, p. 12, for the timed languages, and Theorem 2, p. 15, for the closure of the untimed languages under union. The source states Proposition 5 for any two ADBs; the page states the special case of a common output alphabet.
