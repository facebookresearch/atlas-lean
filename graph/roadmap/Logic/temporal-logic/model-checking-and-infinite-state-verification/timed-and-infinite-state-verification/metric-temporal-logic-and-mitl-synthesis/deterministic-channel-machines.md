# Deterministic channel machines

A deterministic channel machine is a finite-state automaton equipped with a single unbounded reliable first-in, first-out (FIFO) channel of messages whose transitions either append a message to the tail of the channel or remove a message from its head.

**Definition.** A *deterministic channel machine* (DCM) is a tuple $\mathcal{S} = \langle S, s_0, s_{\mathrm{halt}}, M, \Delta \rangle$, where:

- $S$ is a [finite set](../../../../../SetTheory/finite-sets/finite-set.md) of control states;
- $s_0 \in S$ is the initial state;
- $s_{\mathrm{halt}} \in S$ is the halting state, with $s_{\mathrm{halt}} \neq s_0$;
- $M$ is a finite set of messages;
- $\Delta \subseteq S \times \{m!, m? \mid m \in M\} \times S$ is the transition relation, satisfying the two determinism conditions:
  1. if $(s, a, s') \in \Delta$ and $(s, a, s'') \in \Delta$, then $s' = s''$;
  2. if $(s, m!, s') \in \Delta$ for some $m \in M$, then $(s, m!, s')$ is the only outgoing transition from $s$ in $\Delta$.

The halting state may have outgoing transitions.

**Operational semantics.** The [transition graph](computations-of-deterministic-channel-machines/transition-graph.md) $G(\mathcal{S})$ of $\mathcal{S}$ has vertices $(s, x) \in S \times M^\star$, where $s \in S$ is the current control state and $x \in M^\star$ is the finite word of messages currently stored in the FIFO channel (from head on the left to tail on the right; $\varepsilon$ denotes the empty word). Its labelled edges are:

- $(s, x) \xrightarrow{m!} (s', x m)$ whenever $(s, m!, s') \in \Delta$ (writing $m$ to the tail of the channel);
- $(s, m x) \xrightarrow{m?} (s', x)$ whenever $(s, m?, s') \in \Delta$ (reading $m$ from the head of the channel).

A *computation* of $\mathcal{S}$ is a [finite](computations-of-deterministic-channel-machines/is-finite-computation.md) or [infinite](computations-of-deterministic-channel-machines/is-infinite-computation.md) path in $G(\mathcal{S})$ starting from $(s_0, \varepsilon)$. A [*halting computation*](computations-of-deterministic-channel-machines/is-halting-computation.md) of $\mathcal{S}$ is a finite computation ending at $(s_{\mathrm{halt}}, x)$ for some $x \in M^\star$. A configuration $(s, x)$ reachable from $(s_0, \varepsilon)$ is [*blocking*](computations-of-deterministic-channel-machines/is-blocking-configuration.md) when $s \neq s_{\mathrm{halt}}$ has only read outgoing transitions in $\Delta$, possibly none, and either $x = \varepsilon$ or the first letter of $x$ labels no outgoing transition from $s$ in $\Delta$; $\mathcal{S}$ is [*blocking*](computations-of-deterministic-channel-machines/is-blocking.md) if a computation of $\mathcal{S}$ reaches a blocking configuration.

The [*halting problem for deterministic channel machines*](computations-of-deterministic-channel-machines/has-halting-computation.md) asks, given a deterministic channel machine $\mathcal{S}$, whether $\mathcal{S}$ has a halting computation.

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3 (Deterministic channel machines), pp. 8-9 (where p. 9 right after Proposition 1 notes that $\mathcal{S}$ has a unique maximal computation starting from $(s_0, \varepsilon)$, whereas finite prefixes of it also count as computations here), and Appendices C and D, pp. 17 and 19. Section 3 leaves $s_{\mathrm{halt}} \neq s_0$ unstated in the initial tuple; this page includes $s_{\mathrm{halt}} \neq s_0$ in the definition following Appendices C and D and the second source below.
- H.-M. Ho, R. Zhou and T. M. Jones, "On Verifying Timed Hyperproperties", in *26th International Symposium on Temporal Representation and Reasoning (TIME 2019)*, LIPIcs 147, article 20, pp. 20:1-20:18, 2019, doi:[10.4230/LIPIcs.TIME.2019.20](https://doi.org/10.4230/LIPIcs.TIME.2019.20): Section 4, p. 20:11 (definition of a DCM with $s_{\mathrm{halt}} \neq s_0$, transition graph $G(\mathcal{S})$, and halting).
