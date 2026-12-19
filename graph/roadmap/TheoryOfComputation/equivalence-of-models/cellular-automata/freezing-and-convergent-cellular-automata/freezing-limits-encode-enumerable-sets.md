# Limits of freezing tile-assembly automata encode recursively enumerable sets

The terminal assemblies of directed tile assembly systems, read as limits of two-dimensional freezing cellular automata from a finite seed configuration, can encode any recursively enumerable set along a computable sequence of cells.

**Theorem (Lathrop, Lutz, Patitz and Summers, as read by Ollinger and Theyssier).** There is a computable function $f:\mathbb N\to\mathbb N$ such that for every recursively enumerable set $A\subseteq\mathbb N$ there are a two-dimensional [freezing](freezing-cellular-automata.md) cellular automaton $F$ with a state $\epsilon$, a configuration $c$ in which all but finitely many cells are in state $\epsilon$, and a state $t\ne\epsilon$, such that for every $n\in\mathbb N$

$$
F^\omega(c)_{(f(n),0)}=\begin{cases}t&\text{if }n\in A,\\ \epsilon&\text{if }n\notin A.\end{cases}
$$

## Expansion

Ollinger and Theyssier present an abstract tile assembly system (aTAM) as a freezing cellular automaton $F_R$: its states are the tiles together with the empty state $\epsilon$, every tile lies below $\epsilon$ in the order, the neighborhood is the von Neumann neighborhood, and a local compatibility rule, monotone in the order, says when a tile may be added at an empty cell. A system is directed when it has a unique terminal assembly, which is then $F_R^\omega(c_0)$ for the configuration $c_0$ holding the seed tile at the origin and $\epsilon$ elsewhere. The theorem is the main construction of Lathrop, Lutz, Patitz and Summers (Ollinger and Theyssier's Theorem 10), read through this presentation; that the cell $(f(n),0)$ stays empty when $n\notin A$ comes from that construction rather than from the statement of their Theorem 4.1. A good expansion adds pages for the abstract tile assembly model at a temperature $\tau$, with glue types and strengths, directed systems and terminal assemblies, the freezing automaton of a system with the identification of its unique terminal assembly as a limit, and the construction itself.

## Depends on

- [Freezing cellular automata](freezing-cellular-automata.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, “Computability and complexity in self-assembly”, *Theory of Computing Systems* 48(3) (2011), 617–647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0), Theorem 4.1 and the construction of Section 4, as recalled by Ollinger and Theyssier.
- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Example 5, Section 2, pp. 5–6, and Theorem 10 and the proof of Corollary 1, Section 5.3, pp. 33–34.
