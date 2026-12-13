# Partial and total traces over the natural numbers

A partial trace is an [interpretation with constant domains](../modal-free-description-logics-with-non-rigid.md) based on the frame $(\mathbb N, <)$, where $\mathbb N$ is the set of natural numbers, whose elements are called instants, and $<$ is their usual strict linear order. Unfolded, a partial trace is a triple $\mathfrak M = ((\mathbb N, <), \Delta, \mathcal I)$ in which $\Delta$ is a nonempty set, the domain, and $\mathcal I$ assigns to each instant $t \in \mathbb N$ a partial interpretation $\mathcal I_t = (\Delta, \cdot^{\mathcal I_t})$ of the names of [LTL over ALCO with the universal role and definite descriptions](ltl-alco-u-iota-concepts-and-formulas.md) that maps

- each concept name $A \in \mathsf{N_C}$ to a subset $A^{\mathcal I_t}$ of $\Delta$,
- each role name $r \in \mathsf{N_R}$ to a subset $r^{\mathcal I_t}$ of $\Delta \times \Delta$, and the universal role $u$ to $\Delta \times \Delta$,
- each individual name $a$ in some subset of $\mathsf{N_I}$, which may depend on $t$, to an element $a^{\mathcal I_t}$ of $\Delta$.

So $\cdot^{\mathcal I_t}$ is total on concept and role names and partial on individual names, and all instants share the domain $\Delta$. On concept and role names, each $\mathcal I_t$ is an [ALC interpretation](../../alc-description-logic/interpretation.md) with domain $\Delta$; unlike there, individual names may have no value. An individual name $a$ denotes in $\mathcal I_t$ if $a^{\mathcal I_t}$ is defined; whether $a$ denotes at an instant, and its value there, may differ from instant to instant. A partial trace is total if every $\mathcal I_t$ maps every individual name to an element of $\Delta$.

## Remarks

The source states: "Given an epistemic frame $\mathfrak F = (W, \sim)$, with $W$ being a non-empty set of worlds (or states) and $\sim \subseteq W \times W$ being an equivalence relation on $W$, a partial epistemic interpretation based on $\mathfrak F$ is a triple $\mathfrak M = (\mathfrak F, \Delta, \mathcal I)$, where: $\mathfrak F$ is the frame of $\mathfrak M$; $\Delta$ is a non-empty set, called the domain of $\mathfrak M$ (we adopt the so-called constant domain assumption [27]); and $\mathcal I$ is a function associating with every $w \in W$ a partial interpretation $\mathcal I_w = (\Delta, \cdot^{\mathcal I_w})$ that maps every $A \in \mathsf N_C$ to a subset of $\Delta$, every $r \in \mathsf N_R$ to a subset of $\Delta \times \Delta$, the universal role $u$ to the set $\Delta \times \Delta$ itself, and every $a$ in a subset of $\mathsf N_I$ to an element in $\Delta$. In other words, every $\cdot^{\mathcal I_w}$ is a total function on $\mathsf N_C \cup \mathsf N_R$ and a partial function on $\mathsf N_I$. We say that $\mathfrak M = (\mathfrak F, \Delta, \mathcal I)$ is a total epistemic interpretation if every $\mathcal I_w$, with $w \in W$, is a total interpretation, meaning that $\cdot^{\mathcal I_w}$ is defined as above, except that it maps every $a \in \mathsf N_I$ to an element of $\Delta$." and "An individual name $a \in \mathsf N_I$ is said to denote in $\mathcal I_w$ if $a^{\mathcal I_w}$ is defined" (Section 2, p. 2), and "The flow of time is $\mathfrak F = (\mathbb N, <)$, where $\mathbb N$ is the set of natural number and $<$ is the linear order on $\mathbb N$. A partial temporal interpretation, or partial trace, based on $\mathfrak F$, is a triple $\mathfrak M = (\mathfrak F, \Delta, \mathcal I)$, defined as in the epistemic case. We similarly define the notion of total trace." (Section 2, p. 3).

## Depends on

- [Concepts and formulas of LTL over ALCO with the universal role and definite descriptions](ltl-alco-u-iota-concepts-and-formulas.md)
- [Modal free description logics with non-rigid designators](../modal-free-description-logics-with-non-rigid.md)
- [Interpretation](../../alc-description-logic/interpretation.md)

## Proof depends on

None.

## Sources

- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Abstract)", in O. Kutz, C. Lutz and A. Ozaki (eds.), *Proceedings of the 36th International Workshop on Description Logics (DL 2023)*, CEUR Workshop Proceedings 3515, 2023, paper 4 of the extended abstracts; read in the open-access PDF at <https://ceur-ws.org/Vol-3515/abstract-4.pdf>, which has 7 pages and no printed page numbers, counted here from its first page: Section 2, pp. 2–3. The extended version, [arXiv:2308.08640v1](https://arxiv.org/abs/2308.08640v1), defines partial and total traces in Sections 2.1 and 2.2, pp. 3–4.
