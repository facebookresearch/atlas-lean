# Channel-machine halting reduces to finite-word MITL realizability

A deterministic channel machine whose only state without outgoing transitions is the halting state halts if and only if the first MITL encoding formula $\Omega(\mathcal{S})$ is finite-word realizable over the trivial plant while the non-halting formula $\Omega'(\mathcal{S})$ is not.

**Corollary (Brihaye, Estiévenart, Geeraerts, Ho, Monmege and Sznajder).** Let $\mathcal{S} = \langle S, s_0, s_{\mathrm{halt}}, M, \Delta \rangle$ be a [deterministic channel machine](deterministic-channel-machines.md) such that $s_{\mathrm{halt}}$ is the only state in $S$ with no outgoing transition in $\Delta$. Let $\Omega(\mathcal{S})$, $\Omega'(\mathcal{S})$, and $\mathcal{P}_{\mathrm{triv}}$ be the [MITL encoding formulas and trivial plant associated with $\mathcal{S}$](mitl-channel-machine-encoding-formulas.md). Then $\mathcal{S}$ has a halting computation if and only if $\Omega(\mathcal{S})$ is finite-word realizable for [$\mathrm{RS}^\star_d(\mathrm{MITL})$](reactive-synthesis-problems-for-timed-logics.md) with plant $\mathcal{P}_{\mathrm{triv}}$ and $\Omega'(\mathcal{S})$ is not finite-word realizable for $\mathrm{RS}^\star_d(\mathrm{MITL})$ with plant $\mathcal{P}_{\mathrm{triv}}$.

## Depends on

- [Deterministic channel machines](deterministic-channel-machines.md)
- [MITL encoding formulas for deterministic channel machines](mitl-channel-machine-encoding-formulas.md)
- [Reactive synthesis problems for timed logics](reactive-synthesis-problems-for-timed-logics.md)

## Proof depends on

- [Finite-word realizability of the MITL channel-machine encoding](mitl-encoding-of-nonblocking-channel-machine-runs.md)
- [Finite-word realizability of the non-halting MITL channel-machine encoding](mitl-encoding-of-nonhalting-channel-machine-runs.md)

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3, Corollary 1, p. 11.
