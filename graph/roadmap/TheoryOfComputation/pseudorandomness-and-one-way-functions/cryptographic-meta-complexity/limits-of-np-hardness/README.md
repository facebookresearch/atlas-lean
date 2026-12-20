# Limits on NP-Hardness of Meta-Complexity

Cryptographic evidence that gap versions of MCSP and time-bounded Kolmogorov complexity are not NP-hard under Levin or local reductions.

- [Mazor–Pass: gap versions of time-bounded Kolmogorov complexity are not NP-hard under Levin reductions if iO exists](gap-mktp-not-levin-np-hard-in-obfustopia.md)
- [Mazor–Pass: GapMCSP is not NP-hard under Levin reductions if iO exists](gapmcsp-not-levin-np-hard-in-obfustopia.md)
- [Levin reductions (witness-preserving many-one reductions)](is-levin-reduction.md)
- [The instance map of a Levin reduction is a Karp reduction](is-karp-reduction.md)
- [Honest reductions](is-honest.md)
- [NP-hardness under Levin reductions](levin-nphard.md)
- [Levin reductions between promise problems](is-promise-levin-reduction.md)
- [Randomized Levin reductions with $\epsilon$-error](is-randomized-levin-reduction.md)
- [Ilango–Ren–Santhanam: NC0 one-way functions rule out randomized local reductions from SAT to GapMCSP](no-randomized-local-reductions-from-sat-to-gapmcsp.md)

## Witnesses for gap problems

For a relation $R$ on bitstrings write $L(R)=\{x:\exists w,\ (x,w)\in R\}$. A pair $R_Y\subseteq R_N$ describes a promise problem with yes-instances $L(R_Y)$ and no-instances $\{0,1\}^*\setminus L(R_N)$. Thus a witness for $R_N$ rules out a no-instance, but need not certify a yes-instance.

Cook reductions use an oracle, Karp reductions map instances, and Levin's original notion additionally maps witnesses; most natural NP-completeness proofs, including the PCP theorem, are Levin reductions, and constructive applications such as zero-knowledge proofs of knowledge for all of NP need the witness maps. For a gap problem like GapMCSP the natural relations are: $R_Y$ pairs a truth table with a circuit of size at most the yes-threshold computing it, and $R_N$ pairs it with a circuit of size at most the no-threshold.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definitions 7, 9 and 10, Remark 8).
