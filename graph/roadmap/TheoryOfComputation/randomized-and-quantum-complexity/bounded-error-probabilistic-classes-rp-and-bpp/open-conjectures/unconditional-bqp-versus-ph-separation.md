# BQP vs. PH (Unconditional Separation)

Is $\mathrm{BQP} \not\subseteq \mathrm{PH}$ without oracles? Raz and Tal construct an oracle relative to which BQP is not contained in the polynomial hierarchy, but an unrelativized proof would separate the polynomial hierarchy from PSPACE, and hence P from PSPACE.

$\mathrm{PH} = \bigcup_{k \ge 0} \Sigma_k^{\mathrm{p}}$ is the polynomial hierarchy, and $\mathrm{BQP}$ is the class of languages decided with error at most $1/3$ by polynomial-time uniform families of polynomial-size quantum circuits over a fixed universal gate set.

**Conjecture.** There is a language $L \in \mathrm{BQP}$ with $L \notin \Sigma_k^{\mathrm{p}}$ for every $k \ge 0$.

Because $\mathrm{BQP} \subseteq \mathrm{PSPACE}$, the conjecture implies $\mathrm{PH} \ne \mathrm{PSPACE}$ and therefore $\mathrm{P} \ne \mathrm{PSPACE}$; it also implies $\mathrm{P} \ne \mathrm{BQP}$. Its negation says that every language $L \in \mathrm{BQP}$ lies in $\Sigma_{k}^{\mathrm{p}}$ for some $k$, where $k$ may depend on $L$; that is, $\mathrm{BQP} \subseteq \mathrm{PH}$.

## Depends on

- [BQP](../../../complexity-classes/time-and-space-complexity-classes/bqp.md)
- [The polynomial hierarchy](../../../complexity-classes/time-and-space-complexity-classes/ph.md)

## Proof depends on

- [The polynomial hierarchy is contained in PSPACE](../../../complexity-classes/polynomial-hierarchy/ph-subset-pspace.md)
- [BQP is contained in PSPACE](../../quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pspace.md)
- [Raz-Tal: an oracle relative to which BQP is not contained in PH](../../../computational-complexity/hierarchy-theorems-and-barriers/forrelation-and-bqp-versus-ph/oracle-separation-of-bqp-and-ph.md)
- [Oracles relative to which P = NP yet BQP escapes the polynomial hierarchy](../../../computational-complexity/hierarchy-theorems-and-barriers/forrelation-and-bqp-versus-ph/oracles-with-p-equal-np-but-bqp-larger.md)

## What would settle it

A proof is a $\mathrm{BQP}$ language shown to lie outside every level of the polynomial hierarchy, which would in particular prove $\mathrm{P} \ne \mathrm{PSPACE}$. A refutation is a proof that $\mathrm{BQP} \subseteq \mathrm{PH}$, that is, that each $\mathrm{BQP}$ language lies in some level of the hierarchy, the level allowed to depend on the language. Oracle separations, including the Raz and Tal oracle, do not settle the unrelativized question.

## Status

As of 2026-12-12, the cited sources pose the unrelativized relation between $\mathrm{BQP}$ and $\mathrm{PH}$ as open in the versions cited; this page does not certify its present status. Raz and Tal give an oracle relative to which $\mathrm{BQP} \not\subseteq \mathrm{PH}$, through the forrelation problem and a Fourier bound for constant-depth circuits, answering the relativized question Aaronson raised.

## Sources

- R. Raz and A. Tal, "Oracle separation of BQP and PH", *Journal of the ACM* 69(4), 2022, doi:10.1145/3530258.
- S. Aaronson, "BQP and the polynomial hierarchy", *Proceedings of the 42nd ACM STOC*, 2010, arXiv:0910.4698.
