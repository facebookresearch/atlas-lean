# Limits of freezing tile-assembly automata encode recursively enumerable sets

The terminal assemblies of directed tile assembly systems, read as limits of two-dimensional freezing cellular automata from a finite seed configuration, encode every recursively enumerable subset of $\mathbb{N}$ along a fixed computable sequence of cells on the horizontal axis.

**Theorem (Lathrop, Lutz, Patitz and Summers; Ollinger and Theyssier).** There exists a computable function $f : \mathbb{N} \to \mathbb{N}$ such that for every recursively enumerable set $A \subseteq \mathbb{N}$, there exist a two-dimensional [freezing](freezing-cellular-automata.md) cellular automaton $F$ on $Q^{\mathbb{Z}^2}$ with a state $\epsilon \in Q$, a configuration $c \in Q^{\mathbb{Z}^2}$ in which all but finitely many cells are in state $\epsilon$, and a state $t \in Q$ with $t \ne \epsilon$, such that for every $n \in \mathbb{N}$,

$$
F^\omega(c)_{(f(n), 0)} = \begin{cases}
t & \text{if } n \in A, \\
\epsilon & \text{if } n \notin A.
\end{cases}
$$

## Depends on

- [Freezing cellular automata](freezing-cellular-automata.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The unique terminal assembly of a directed tile assembly system is the limit of its freezing automaton](terminal-assembly-of-directed-atam-as-freezing-limit.md)
- [Directed tile assembly systems encode recursively enumerable sets along the positive x-axis](directed-atam-encoding-of-recursively-enumerable-sets.md)

## Remarks

The source's claims beyond the statement above. In the directed tile-assembly automaton of the construction, every state is either minimal or maximal with respect to the freezing order, so by [Limit configurations from computable configurations are Δ⁰₂](arithmetical-bounds-on-limit-configurations.md) each level set $\chi_q(F_R^\omega(c))$ lies at the first level of the arithmetical hierarchy (Ollinger and Theyssier 2022, Section 5.3, p. 33).

## Sources

- Nicolas Ollinger and Guillaume Theyssier, "Freezing, Bounded-Change and Convergent Cellular Automata", *Discrete Mathematics & Theoretical Computer Science* 24(1) (2022), paper 2 (5734), doi:[10.46298/dmtcs.5734](https://doi.org/10.46298/dmtcs.5734) (same numbering and pagination as [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4)): Example 5, Section 2 (pp. 5-6), and Theorem 10 and the proof of Corollary 1, Section 5.3 (pp. 33-34).
- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 1 (p. 2) and Section 4 (Theorem 4.1, p. 6; the width-$2$ gap and halting indicator tile, pp. 17-18 and p. 23; Lemma 4.9, p. 26).
