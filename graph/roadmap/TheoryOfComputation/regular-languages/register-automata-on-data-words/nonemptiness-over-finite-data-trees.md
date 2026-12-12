# Nonemptiness of alternating tree register automata over finite data trees is decidable but not primitive recursive

Whether a forward alternating tree automaton with one register accepts some finite data tree can be decided, but by no primitive recursive algorithm.

Fix the automata of [forward alternating tree automata with one register](forward-alternating-tree-register-automata.md): an ATRA$_1$ is a tuple $A = \langle \Sigma, Q, q_I, F, \delta \rangle$, and $L^{\mathrm{fin}}(A)$ is the set of finite data trees with alphabet $\Sigma$ on which $A$ has a final run. The *nonemptiness problem over finite data trees* asks, given such an $A$, whether $L^{\mathrm{fin}}(A) \neq \emptyset$.

**Theorem (Jurdziński and Lazić, Theorem 3.1).** Nonemptiness of ATRA$_1$ over finite data trees is decidable and not primitive recursive: some algorithm decides, for every ATRA$_1$ $A$, whether $L^{\mathrm{fin}}(A) \neq \emptyset$, and no primitive recursive function is the characteristic function of that problem, so no primitive recursive algorithm decides it.

## Depends on

- [Forward alternating tree automata with one register](forward-alternating-tree-register-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- M. Jurdziński and R. Lazić, "Alternating automata on data trees and XPath satisfiability", *ACM Transactions on Computational Logic* 12(3), 2011, article 19, pp. 1–21, doi:[10.1145/1929954.1929956](https://doi.org/10.1145/1929954.1929956); read in arXiv:0805.0330v4 ([arXiv](https://arxiv.org/abs/0805.0330v4)), whose numbering is used here: the abstract, the introduction and Theorem 3.1 with its proof, which obtains the lower bound from one-way co-nondeterministic automata with one register over finite data words and the upper bound by translation into tree automata with incrementing counters.
