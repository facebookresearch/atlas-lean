# A controller and asymmetric broadcast are equally powerful

**Theorem (after Aminof, Rubin, Spegni and Zuleger; item 1 restricted here to nonempty executions).** For a set $A$ of atomic propositions, an atom $a \in A$, a subset $A' \subseteq A$ and a finite or infinite word $\xi$ over $2^A$, let $(\xi)_a$ be the subsequence of the letters of $\xi$ that contain $a$, and let $\xi|_{A'}$ be the word obtained from $\xi$ by intersecting every letter with $A'$. Let $\varepsilon$ denote the empty word.

1. From two [RB-templates](rb-systems.md) $P_C$ and $P$ with atomic propositions $AP$ one computes an [RBA-template](controllers-and-asymmetric-broadcast.md) $P'$ with atomic propositions $AP \cup \{c, p\}$, where $c, p \notin AP$, and with two broadcast actions, such that $\mathrm{exec}(P_C \cup P^\infty)_C = \{(\xi)_c|_{AP} : \xi \in \mathrm{exec}(P'^\infty)\} \setminus \{\varepsilon\}$ and $\mathrm{exec}(P_C \cup P^\infty) = \{(\xi)_p|_{AP} : \xi \in \mathrm{exec}(P'^\infty)\} \setminus \{\varepsilon\}$.
2. From an RBA-template $P$ with atomic propositions $AP$ one computes RB-templates $P'_C$ and $P'$ with atomic propositions $AP \cup \{p\}$, where $p \notin AP$, such that $\mathrm{exec}(P^\infty) = \{(\xi)_p|_{AP} : \xi \in \mathrm{exec}(P'_C \cup P'^\infty)\}$. The templates $P'_C$ and $P'$ have more [rendezvous actions](rb-systems.md) than $P$, some of them with two participants, and their number of processes per rendezvous is $k' = \max(k, 2)$, where $k$ is that of $P$.

Here $P_C \cup P^\infty$ is the [RB-system with a controller](controllers-and-asymmetric-broadcast.md) of $P_C$ and $P$, with non-controller executions $\mathrm{exec}(P_C \cup P^\infty)$ and controller executions $\mathrm{exec}(P_C \cup P^\infty)_C$.

## Depends on

- [Rendezvous–broadcast systems](rb-systems.md)
- [Rendezvous–broadcast systems with a controller process, and asymmetric-broadcast systems](controllers-and-asymmetric-broadcast.md)

## Proof depends on

- [Electing a controller by an asymmetric broadcast](electing-a-controller-by-an-asymmetric-broadcast.md), for item 1

## Expansion

The first construction, the election of a controller by an initial asymmetric broadcast, has a page of its own with the identities of item 1 on nonempty executions, listed under Proof depends on. A good expansion adds a page for the second one, the simulation of an asymmetric broadcast by rendezvous with the controller followed by a symmetric broadcast, and for the identity of item 2.

## Remarks

The source's claims beyond the statement above. Both constructions take linear time, the size of a template being its number of states plus its number of edges (Theorem 3.10, p. 27:14; §2.1, p. 27:6).

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §2.1, p. 27:7 (the operations $(\xi)_a$ and $\xi|_{A'}$); §3.2, pp. 27:10–27:11 (rendezvous of fewer than $k$ processes); and §3.5, Theorem 3.10 and its proof, pp. 27:14–27:17. The source states the identities for all executions; item 1 fails at the empty word. Aminof, Rubin, Spegni and Zuleger supply the base constructions (Theorem 3.10 and its proof, pp. 27:14–27:16); the restriction of item 1 to nonempty executions is derived here. The printed statement of item 2 has $\mathrm{exec}(P'^\infty)$ on the left; its proof (p. 27:16) argues $\mathrm{exec}(P^\infty)$, which the page states.
