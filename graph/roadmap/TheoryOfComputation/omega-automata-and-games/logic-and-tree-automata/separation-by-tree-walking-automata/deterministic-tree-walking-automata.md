# Deterministic tree-walking automata

A deterministic tree-walking automaton reads a finite ranked tree by moving from node to node, choosing each step from its current state, the label of the current node and whether that node is the root or which child it is.

Trees are finite, sibling-ordered and labeled by a finite ranked alphabet $\Sigma$, each node having as many children as the arity of its label, as for [bottom-up finite tree automata](../bottom-up-finite-tree-automata.md). A *deterministic tree-walking automaton* over $\Sigma$ consists of a finite set $Q$ of states and an initial state $q_0 \in Q$; every letter $a \in \Sigma$, say of arity $n$, comes with a map

$$
\delta_a : Q \times \{\mathrm{root}, 1, \dots, m\} \to \big( Q \times \{\mathrm{parent}, 1, \dots, n\} \big) \cup \{\mathrm{accept}, \mathrm{reject}\},
$$

where $m$ is the largest arity of a letter of $\Sigma$.

On a tree, a *configuration* is a pair of a state and a node, and the run starts in the configuration of $q_0$ and the root. In a configuration $(q, v)$ where $v$ is labeled $a$, the automaton evaluates $\delta_a$ at $q$ and at the position of $v$, which is $\mathrm{root}$ when $v$ is the root of the tree and $i$ when $v$ is the $i$-th child of its parent. It then accepts, rejects, or passes to the returned state and moves to the parent of $v$ or to the returned child of $v$; a move to the parent of the root ends the run without acceptance. The automaton *accepts* a tree if its run on it reaches $\mathrm{accept}$; a run that never reaches $\mathrm{accept}$ or $\mathrm{reject}$, by looping for ever, does not accept. The tree language the automaton *recognizes* is the set of trees it accepts.

## Remarks

The source's claims beyond the statement above. By a result of Muscholl, Samuelides and Segoufin, each deterministic tree-walking automaton has an equivalent one, computable in polynomial time, whose runs always end in $\mathrm{accept}$ or $\mathrm{reject}$ (Section 2, p. 3).

## Depends on

- [Bottom-up finite tree automata](../bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: Section 2, trees over a ranked alphabet (p. 2) and deterministic tree-walking automata (p. 3).
- Anca Muscholl, Mathias Samuelides and Luc Segoufin, *Complementing deterministic tree-walking automata*, Information Processing Letters 99(1), 2006, pp. 33–39 (not read; unverified); cited in the paper above.
