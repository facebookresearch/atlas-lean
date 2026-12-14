# Nonemptiness of alternating tree register automata over finite data trees is decidable but not primitive recursive

Whether a forward alternating tree automaton with one register accepts some finite data tree can be decided, but by no primitive recursive algorithm.

Fix the automata of [forward alternating tree automata with one register](forward-alternating-tree-register-automata.md): an ATRA$_1$ is a tuple $A = \langle \Sigma, Q, q_I, F, \delta \rangle$, and $L^{\mathrm{fin}}(A)$ is the set of finite data trees with alphabet $\Sigma$ on which $A$ has a final run. The *nonemptiness problem over finite data trees* asks, given such an $A$, whether $L^{\mathrm{fin}}(A) \neq \emptyset$.

**Theorem (Jurdziński and Lazić, Theorem 3.1).** Nonemptiness of ATRA$_1$ over finite data trees is decidable and not primitive recursive: some algorithm decides, for every ATRA$_1$ $A$, whether $L^{\mathrm{fin}}(A) \neq \emptyset$, and no primitive recursive function is the characteristic function of that problem, so no primitive recursive algorithm decides it.

## Remarks

The source's claims beyond the statement above. "By lower-bound results for register automata on data words in [Neven et al. 2004; David 2004; Demri and Lazić 2009], we have that ATRA$_1$ nonemptiness is not primitive recursive, and that it becomes undecidable (more precisely, r.e.-hard) if any of the following is added: upward moves, leftward moves, or one more register." (the "Contribution" part of the introduction, which also states this in the abstract). The source defines none of those three extended models, and neither its runs nor its acceptance conditions are given for them, so this part of the claim has no page of its own.

## Depends on

- [Forward alternating tree automata with one register](forward-alternating-tree-register-automata.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- M. Jurdziński and R. Lazić, "Alternating automata on data trees and XPath satisfiability", *ACM Transactions on Computational Logic* 12(3), 2011, article 19, pp. 1–21, doi:[10.1145/1929954.1929956](https://doi.org/10.1145/1929954.1929956); read in arXiv:0805.0330v4 ([arXiv](https://arxiv.org/abs/0805.0330v4)), whose numbering is used here: the abstract, the introduction and Theorem 3.1 with its proof, which obtains the lower bound from one-way co-nondeterministic automata with one register over finite data words and the upper bound by translation into tree automata with incrementing counters.
- The lower-bound results named in the quotation above are F. Neven, T. Schwentick and V. Vianu, "Finite state machines for strings over infinite alphabets", *ACM Transactions on Computational Logic* 5(3), 2004, pp. 403–435, doi:[10.1145/1013560.1013562](https://doi.org/10.1145/1013560.1013562); C. David, "Mots et données infinies", M.S. thesis, Laboratoire d'Informatique Algorithmique: Fondements et Applications, Paris, 2004; and S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, article 16, doi:[10.1145/1507244.1507246](https://doi.org/10.1145/1507244.1507246). They are cited by the source beside the copy read, and were not read here.
