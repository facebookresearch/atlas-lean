# A language in E that differs from every SUBEXP language

There is a language in $\mathrm{E}$ that, for every language in $\mathrm{SUBEXP}=\bigcap_{\epsilon>0}\mathrm{DTIME}(2^{n^{\epsilon}})$, differs from it on at least one input of every sufficiently large length; so $\mathrm{BPP}\subseteq\mathrm{SUBEXP}$ at infinitely many input lengths implies $\mathrm{BPP}\ne\mathrm{E}$.

## Expansion

Kabanets and Cai use this diagonalization in one sentence of the proof of their Corollary 19: "we can diagonalize against SUBEXP with a Turing machine in E so that this diagonalizing machine differs from every machine in SUBEXP on at least one input for all sufficiently large input lengths". A good expansion proves the diagonalization (a time-hierarchy argument against the machines $M_i$ clocked at $2^{n^{1/i}}$, the diagonal machine running within $2^{O(n)}$) from a source that can be read, and derives the implication on $\mathrm{BPP}$ at infinitely many lengths.

## Depends on

- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)

## Proof depends on

None.

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999 (ECCC TR99-045), whose numbering is used here: Corollary 19 and its proof.
