# Pairing functions on the von Neumann universe

Let $V = \bigcup_{\gamma \in \mathrm{On}} V_\gamma$ be the von Neumann [cumulative hierarchy](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md) of sets, with $V_0 = \emptyset$, $V_{\gamma + 1} = \mathcal P(V_\gamma)$ for each ordinal $\gamma$, and $V_\lambda = \bigcup_{\mu < \lambda} V_\mu$ for each limit ordinal $\lambda$. Let $\pi$ be a binary operation on $V$: it assigns to all $u, v \in V$ a set $\pi(u, v) \in V$. For $u, v \in V$, the *Cartesian product of $u$ and $v$ relative to $\pi$* is

$$
u \times_\pi v = \{\pi(u', v') : u' \in u \text{ and } v' \in v\}.
$$

The operation $\pi$ is a *pairing function* if

1. for all $u, u', v, v' \in V$, $\pi(u, v) = \pi(u', v')$ holds exactly when $u = u'$ and $v = v'$, and
2. $u \times_\pi v$ is a set of $V$ for all $u, v \in V$.

## Remarks

The source's claims beyond the statement above. The source describes $V$ as the class of all pure sets, the sets built up from $\emptyset$ alone (p. 226). By the axiom of replacement, condition 2 holds automatically whenever $\pi(u, v)$ is given by a set-theoretic term, as it is for Kuratowski's pairs $\pi_{\mathrm{Kur}}(u, v) = \{\{u\}, \{u, v\}\}$ (p. 227). The page [Ordered pair of sets](../../../SetTheory/axiomatic-set-theory/ordered-pair.md) defines the Kuratowski pair.

## Depends on

- [The cumulative hierarchy in ZF](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the file EPTCS deposited, with its published page numbers: §2, pp. 225–227.
