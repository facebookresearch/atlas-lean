# Monadic Datalog≠-rewritability of ABox inconsistency

Let $\mathcal T$ be an [$\mathcal{ALCFI}$-TBox](../tboxes-of-alc-alci-alcf-and-alcfi.md) and $\Sigma$ a [signature](../aboxes-under-the-standard-name-assumption.md).

- The *inconsistency of $\Sigma$-ABoxes w.r.t. $\mathcal T$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable* if there exists a Boolean monadic [$\mathrm{Datalog}^{\neq}$ program](../datalog-programs-with-inequalities.md) $\Pi$ such that, for every $\Sigma$-ABox $\mathcal A$, $\mathcal A \models \Pi()$ if and only if $\mathcal A$ is not consistent w.r.t. $\mathcal T$.
- The *inconsistency of ABoxes w.r.t. $\mathcal T$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable* if there exists a Boolean monadic $\mathrm{Datalog}^{\neq}$ program $\Pi$ such that, for every ABox $\mathcal A$, $\mathcal A \models \Pi()$ if and only if $\mathcal A$ is not consistent w.r.t. $\mathcal T$.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [Datalog programs with inequalities over ABoxes](../datalog-programs-with-inequalities.md)

## Proof depends on

None.

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 7, p. 38 (monadic $\mathrm{Datalog}^{\neq}$-rewritability of inconsistency of ($\Sigma$-)ABoxes).
