# Discrete timed networks

A *timed-network template* $T = \langle A, C, \mathrm{grd}, \mathrm{rst}, CP\rangle$ consists of a finite labeled transition system $A = \langle AP, \Sigma_{\mathrm{rdz}}, S, I, R, \lambda\rangle$, given like a [process template](rb-systems.md), with its own number $k$ and rendezvous actions with their numbers of participants, but with rendezvous labels only, a finite set $C$ of clocks, a finite set $CP$ of clock predicates $x > c$ and $x = c$ with $x \in C$ and $c \in \mathbb{N}$, and, for each edge $t \in R$, a guard $\mathrm{grd}(t)$, built from clock predicates with the Boolean connectives, and a set $\mathrm{rst}(t) \subseteq C$ of clocks to reset. Each process of a network is in a local configuration $(q, K)$, made of a state $q \in S$ and a clock valuation $K : C \to \mathbb{N}$.

The network of $n$ copies of $T$ is $T^n = (P_T)^n$, built like an [RB-system](rb-systems.md) from the following template $P_T$, which meets the definition of an RB-template except that its set of states may be infinite; its atomic propositions are $AP \cup CP$. Its states are the local configurations; the initial ones are the pairs $(q, K)$ with $q \in I$ and $K(x) = 0$ for every clock $x$; a state $(q, K)$ is labeled by $\lambda(q)$ together with the clock predicates in $CP$ that $K$ satisfies. Its edges are the broadcast edges from $(q, K)$ to $(q, K')$ with $K'(x) = K(x) + 1$ for every clock $x$, and, for each edge $t$ of $A$ from $q$ to $q'$ with label $\sigma$ and each valuation $K$ that satisfies $\mathrm{grd}(t)$, an edge labeled $\sigma$ from $(q, K)$ to $(q', K')$, where $K'(x) = 0$ for $x \in \mathrm{rst}(t)$ and $K'(x) = K(x)$ otherwise. So a global step is either a rendezvous on an action $a$, in which $k_a$ processes whose guards hold take matching edges and reset their clocks, or a time step, in which every clock of every process advances by one. The network $T^\infty$ is $(P_T)^\infty$. For timed-network templates $T_C$ and $T$ with the same atomic propositions $AP$, the same clock predicates $CP$, the same number $k$ and the same rendezvous actions with their numbers of participants, the *network with a controller* $T_C \cup T^n$ is the [RB-system with a controller](controllers-and-asymmetric-broadcast.md) $P_{T_C} \cup (P_T)^n$, and $T_C \cup T^\infty$ is defined in the same way.

Executions are those of these RB-systems, words over $2^{AP \cup CP}$; with a controller, they are taken for a non-controller process. The *parameterized model-checking problem* for timed networks asks, with or without a controller and given the templates, with their number $k$ and rendezvous actions with their numbers of participants, and a specification $W$ of a set of infinite (respectively finite) words over $2^{AP \cup CP}$ in one of the [four specification formalisms](parameterized-model-checking-problem.md), whether every infinite (respectively finite) execution belongs to $W$. The size of a template counts the states and edges of $A$ and the sizes of its guards, reset sets and clock predicates, with the constants of the clock predicates written in unary.

## Depends on

- [Rendezvous–broadcast systems](rb-systems.md)
- [Rendezvous–broadcast systems with a controller process, and asymmetric-broadcast systems](controllers-and-asymmetric-broadcast.md)
- [The parameterized model-checking problem for rendezvous–broadcast systems](parameterized-model-checking-problem.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §4, Definition 4.1 and the size of a template, p. 27:19, the induced RB-template $P_T$ and the networks $T^n$ and $T^\infty$, pp. 27:20–27:21, Definition 4.2, p. 27:21, and the networks with a controller, p. 27:24.
