# Proof obligation: recognition of invalid reversed runs

Almagor and Yeshurun encode a configuration $\langle\ell,(a_1,\ldots,a_n)\rangle$ by the word $\ell z_1^{a_1}\cdots z_n^{a_n}$ over the locations and counter letters. They concatenate the configuration words of a finite run in order. For a lossy counter machine $M$ and location $\ell_0$, let $L_{M,\ell_0}$ be the encodings of runs from $\langle\ell_0,(0,\ldots,0)\rangle$.

## Expansion

The construction required by Lemma 4 is a one-counter net that accepts a word from counter zero exactly when its reversal is not in $L_{M,\ell_0}$. The correctness obligation includes pairs of locations joined by more than one instruction: a proposed step is legal if **some** instruction between those locations permits it. Both acceptance of invalid encodings and rejection of all valid encodings need justification for that instruction relation.

## Depends on

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [One-counter nets and their languages](determinization-notions-for-one-counter-nets.md)

## Proof depends on

None.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4 and §4.1, encoding and Lemma 4, pp. 18:5–18:6; Appendix A.3, in particular Figure 8 and the construction indexed by transitions on pp. 18:19–18:21.
