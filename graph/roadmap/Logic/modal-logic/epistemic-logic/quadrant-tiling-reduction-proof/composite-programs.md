# Composite programs on a two-agent epistemic model

Fix two agents, the square agent $s$ and the edge agent $e$, and the labels $\Lambda = \{u, d, \ell, r, \heartsuit, \clubsuit, \diamondsuit, \spadesuit\}$, which are atoms. *Composite programs* are given by the grammar

$$
\pi ::= a \mid A? \mid \pi;\pi \qquad (a \in \{s, e\},\ A \in \Lambda).
$$

In an [epistemic model](../model.md) $M = (S, \sim, V)$ for these agents, each program denotes a binary relation $R(\pi)$ on $S$:
- $R(a)$ is the accessibility relation $\sim_a$;
- $R(A?)$ is the identity relation on the worlds where $A$ is true;
- $R(\pi;\pi')$ is the relational composition of $R(\pi)$ and $R(\pi')$: the pairs $(x, z)$ with some $y$ such that $(x, y) \in R(\pi)$ and $(y, z) \in R(\pi')$.

Write $xR(\pi)$ for the set of worlds $z$ with $(x, z) \in R(\pi)$. For example, $xR(s; r?; e; \ell?; s)$ is the set of worlds in the square agent's class of an $\ell$-world that the edge agent cannot tell apart from an $r$-world in $x$'s class.

## Depends on

- [Epistemic models](../model.md)

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5, Definition 5.1 and the paragraph after it, p. 21, with the labels $\Lambda$ of p. 18.
