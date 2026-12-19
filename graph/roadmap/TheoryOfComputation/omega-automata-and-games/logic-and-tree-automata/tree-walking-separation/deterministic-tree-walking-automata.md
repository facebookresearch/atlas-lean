# Deterministic tree-walking automata

A deterministic tree-walking automaton has one head on a finite, ordered tree. Over a finite ranked alphabet $\Sigma$, a node labeled $a$ has exactly as many children as the arity of $a$. The automaton has a finite set of states $Q$, an initial state $q_0$, and a transition table for each letter. For $a$ of arity $n$, the table is

$$
\delta_a : Q\times\{\mathrm{root},1,\ldots,m\}
\longrightarrow \{\mathrm{accept},\mathrm{reject}\}
\mathbin{\cup} \bigl(Q\times\{\mathrm{parent},1,\ldots,n\}\bigr),
$$

where $m$ is the largest arity of an input letter. The run starts at the root in state $q_0$. At the root the head sees $\mathrm{root}$; elsewhere it sees its position among its parent's children, counted from the left. The table for the current label either halts with a decision or gives the next state and a move to the parent or the indicated child. The recognized language consists of the trees on which the run reaches $\mathrm{accept}$. A run that loops or moves above the root does not accept.

## Depends on

- [Ranked alphabets and their finite trees](../bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §2, the displayed transition table and run semantics.
