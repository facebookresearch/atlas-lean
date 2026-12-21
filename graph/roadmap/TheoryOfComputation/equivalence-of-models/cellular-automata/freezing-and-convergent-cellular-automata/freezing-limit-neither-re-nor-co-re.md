# A two-dimensional freezing limit set that is neither r.e. nor co-r.e.

There is a two-dimensional freezing cellular automaton and a finite configuration such that, in the limit, the set of cells in some state is neither recursively enumerable nor co-recursively enumerable.

**Theorem (Ollinger and Theyssier).** There are a two-dimensional [freezing](freezing-cellular-automata.md) cellular automaton $F$ on $Q^{\mathbb Z^2}$, a configuration $c$ in which all but finitely many cells are in one state, and a state $q\in Q$, such that the set

$$
\chi_q(F^\omega(c))=\{z\in\mathbb Z^2: F^\omega(c)_z=q\},
$$

read as a set of natural numbers through a computable bijection between $\mathbb Z^2$ and $\mathbb N$, is neither recursively enumerable nor co-recursively enumerable.

The proof fixes a computable bijection $\phi:\mathbb N\to\mathbb N^2$ and the halting set $H$, which is recursively enumerable and not co-recursively enumerable, and applies the [encoding of recursively enumerable sets by freezing tile-assembly limits](freezing-tile-assembly-limits-encode-recursively-enumerable-sets.md) to the sets $\{n:\pi_1(\phi(n))\in H\}$ and $\{n:\pi_2(\phi(n))\in H\}$, with the same function $f$. The product of the two automata, with the product order, is freezing, and in its limit from the pair of configurations the cell $(f(n),0)$ is in the state $q=(t_1,\epsilon_2)$ exactly when $\phi(n)=(i,j)$ with $i\in H$ and $j\notin H$. Were that set of cells recursively enumerable, fixing $i\in H$ would make the complement of $H$ recursively enumerable; were it co-recursively enumerable, fixing $j\notin H$ would do the same. By [Limit configurations from computable configurations are Δ⁰₂](arithmetical-bounds-on-limit-configurations.md), every such set is in $\Delta^0_2$; and in a single directed tile-assembly automaton each state is minimal or maximal, so such a set is recursively enumerable or co-recursively enumerable there.

## Depends on

- [Freezing cellular automata](freezing-cellular-automata.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Limits of freezing tile-assembly automata encode recursively enumerable sets](freezing-tile-assembly-limits-encode-recursively-enumerable-sets.md)
- [The halting problem is recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Corollary 1 and its proof, and the remark after Theorem 10, Section 5.3, pp. 33–34.
