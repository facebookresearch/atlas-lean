# Finite-word realizability of the MITL channel-machine encoding

For a deterministic channel machine whose only state without outgoing transitions is the halting state, the MITL encoding formula $\Omega(\mathcal{S})$ is finite-word realizable over the trivial plant precisely when the machine either halts or executes an infinite non-halting computation.

**Proposition (Brihaye, Estiévenart, Geeraerts, Ho, Monmege and Sznajder).** Let $\mathcal{S} = \langle S, s_0, s_{\mathrm{halt}}, M, \Delta \rangle$ be a [deterministic channel machine](deterministic-channel-machines.md) such that $s_{\mathrm{halt}}$ is the only state in $S$ with no outgoing transition in $\Delta$. Let $\Omega(\mathcal{S})$ and $\mathcal{P}_{\mathrm{triv}}$ be the [MITL encoding formula and trivial plant associated with $\mathcal{S}$](mitl-channel-machine-encoding-formulas.md). Then $\Omega(\mathcal{S})$ is finite-word realizable for [$\mathrm{RS}^\star_d(\mathrm{MITL})$](reactive-synthesis-problems-for-timed-logics.md) with plant $\mathcal{P}_{\mathrm{triv}}$ if and only if either:

1. $\mathcal{S}$ has a halting computation; or
2. $\mathcal{S}$ has an infinite computation not reaching $s_{\mathrm{halt}}$.

## Depends on

- [Deterministic channel machines](deterministic-channel-machines.md)
- [MITL encoding formulas for deterministic channel machines](mitl-channel-machine-encoding-formulas.md)
- [Reactive synthesis problems for timed logics](reactive-synthesis-problems-for-timed-logics.md)

## Proof depends on

None.

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3, Proposition 2 and footnote 9, p. 11, and Appendix A (Proof of Proposition 2), pp. 16-17 of arXiv:1606.07124v1.
