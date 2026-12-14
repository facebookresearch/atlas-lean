# Inclusion of safety alternating tree register automata is decidable

For forward alternating tree automata with one register read in safety mode over data trees that may be infinite, language inclusion is decidable; already its two subproblems are hard, nonemptiness not elementary and nonuniversality not primitive recursive.

Fix the automata of [forward alternating tree automata with one register](forward-alternating-tree-register-automata.md). A *safety* ATRA$_1$ is such an automaton $A = \langle \Sigma, Q, q_I, F, \delta \rangle$ read in safety mode: its language is the set $L^{\mathrm{saf}}(A)$ of data trees with alphabet $\Sigma$, finite or infinite, on which $A$ has a final run. For safety ATRA$_1$ over a common alphabet $\Sigma$, the *inclusion problem* asks, given $A_1$ and $A_2$, whether $L^{\mathrm{saf}}(A_1) \subseteq L^{\mathrm{saf}}(A_2)$; the *nonemptiness problem* asks, given $A$, whether $L^{\mathrm{saf}}(A) \neq \emptyset$; and the *nonuniversality problem* asks, given $A$, whether $L^{\mathrm{saf}}(A)$ is not the set of all data trees with alphabet $\Sigma$.

**Theorem (Jurdziński and Lazić, Theorem 4.1).** For safety ATRA$_1$, inclusion is decidable, nonemptiness is not elementary, and nonuniversality is not primitive recursive. That is: some algorithm decides inclusion; no algorithm decides nonemptiness within a time bound that is a tower of exponentials of some fixed height in the size of the input; and no primitive recursive algorithm decides nonuniversality.

## Depends on

- [Forward alternating tree automata with one register](forward-alternating-tree-register-automata.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- M. Jurdziński and R. Lazić, "Alternating automata on data trees and XPath satisfiability", *ACM Transactions on Computational Logic* 12(3), 2011, article 19, pp. 1–21, doi:[10.1145/1929954.1929956](https://doi.org/10.1145/1929954.1929956); read in arXiv:0805.0330v4 ([arXiv](https://arxiv.org/abs/0805.0330v4)), whose numbering is used here: the abstract, the introduction, Section 2.2 (safety acceptance) and Section 4 with Theorem 4.1 and its proof, whose nonelementary lower bound uses the automata of Example 2.4.
