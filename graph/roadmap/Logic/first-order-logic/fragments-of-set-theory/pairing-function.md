# Pairing functions on the von Neumann universe

Let $V = \bigcup_{\gamma \in \mathrm{On}} V_\gamma$ be the von Neumann [cumulative hierarchy](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md) of sets, with $V_0 = \emptyset$, $V_{\gamma + 1} = \mathcal P(V_\gamma)$ for each ordinal $\gamma$, and $V_\lambda = \bigcup_{\mu < \lambda} V_\mu$ for each limit ordinal $\lambda$. Let $\pi$ be a binary operation on $V$: it assigns to all $u, v \in V$ a set $\pi(u, v) \in V$. For $u, v \in V$, the *Cartesian product of $u$ and $v$ relative to $\pi$* is

$$
u \times_\pi v = \{\pi(u', v') : u' \in u \text{ and } v' \in v\}.
$$

The operation $\pi$ is a *pairing function* if

1. $\pi(u, v) = \pi(u', v')$ holds if and only if $u = u'$ and $v = v'$, for all $u, u', v, v' \in V$, and
2. $u \times_\pi v$ is a set of $V$ for all $u, v \in V$.

## Remarks

The source defines: "Let $\pi(\cdot, \cdot)$ be a binary operation over the universe $V$. The Cartesian product $u \times_\pi v$ of two sets $u, v \in V$, relative to $\pi$, is defined as $u \times_\pi v =_{\mathrm{Def}} \{\pi(u', v') : u' \in u \wedge v' \in v\}$. [...] A binary operation $\pi$ over sets in $V$ is said to be a pairing function if (i) $\pi(u, v) = \pi(u', v') \iff u = u' \wedge v = v'$, for all $u, u', v, v' \in V$, and (ii) the Cartesian product $u \times v$ (relative to $\pi$) is a set of $V$, for all $u, v \in V$." (pp. 226–227), where $V$ is "the von Neumann standard cumulative hierarchy of sets $V$, which is the class containing all the pure sets (i.e., all sets whose members are recursively based on the empty set $\emptyset$)", with $V_0 = \emptyset$, $V_{\gamma+1} = \mathcal P(V_\gamma)$ "for each ordinal $\gamma$", $V_\lambda = \bigcup_{\mu < \lambda} V_\mu$ "for each limit ordinal $\lambda$" and $V = \bigcup_{\gamma \in \mathit{On}} V_\gamma$ (p. 226).

The source's claims beyond the statement above. "In view of the replacement axiom, condition (ii) is obvioulsy met when $\pi(u, v)$ is expressible by a set-theoretic term. This, for instance, is the case for Kuratowski's ordered pairs, defined by $\pi_{\mathrm{Kur}}(u, v) =_{\mathrm{Def}} \{\{u\}, \{u, v\}\}$, for all $u, v \in V$." (p. 227). The page [Ordered pair of sets](../../../SetTheory/axiomatic-set-theory/ordered-pair.md) defines the Kuratowski pair.

## Depends on

- [The cumulative hierarchy in ZF](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the file EPTCS deposited, with its published page numbers: §2, pp. 225–227.
