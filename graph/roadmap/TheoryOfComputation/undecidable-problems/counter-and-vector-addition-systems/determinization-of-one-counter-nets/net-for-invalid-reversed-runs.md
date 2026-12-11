# A one-counter net recognizes invalid reversed runs

Let $M$ be a lossy counter machine with locations $\mathrm{Loc}$ and counters $Z=(z_1,\ldots,z_n)$. Over the alphabet $\Sigma=\mathrm{Loc}\cup\{z_1,\ldots,z_n\}$, encode a configuration $\langle\ell,(a_1,\ldots,a_n)\rangle$ by the word $\ell z_1^{a_1}\cdots z_n^{a_n}$. Encode a finite run by concatenating its configuration words in order. For a location $\ell_0$, let $L_{M,\ell_0}$ be the set of encodings of runs starting at $\langle\ell_0,(0,\ldots,0)\rangle$.

From $M$ and $\ell_0$ one can construct a one-counter net $A$ over $\Sigma$ such that

$$
\mathcal L(A,0)=\Sigma^*\setminus\{w^R:w\in L_{M,\ell_0}\},
$$

where $w^R$ is the reversal of the entire word $w$ and $\mathcal L(A,0)$ is the language accepted by $A$ from counter zero.

## Depends on

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [One-counter nets and their languages](determinization-notions-for-one-counter-nets.md)

## Proof depends on

None.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4.1, encoding and Lemma 4, pp. 18:5–18:6; Appendix A.3, pp. 18:19–18:21 (construction and correctness).
