# Lambek grammars with special non-logical axioms

An *alphabet* is a finite nonempty set $\Sigma$ of letters. A *Lambek grammar* over $\Sigma$ is a tuple $\mathcal G = \langle \Sigma, \mathcal A, H, \triangleright \rangle$ in which $\mathcal A$ is a set of special non-logical axioms, $H$ is a type of the [calculus $\mathbf{L} + \mathcal A$](special-nonlogical-axioms.md), and $\triangleright$, the type assignment, is a finite relation between types of that calculus and letters of $\Sigma$. A word $a_1 \cdots a_n$ over $\Sigma$ belongs to the language of $\mathcal G$ when there are types $A_1, \ldots, A_n$ with $A_i \triangleright a_i$ for $i = 1, \ldots, n$ such that $A_1, \ldots, A_n \to H$ is derivable in $\mathbf{L} + \mathcal A$. Antecedents of sequents are nonempty, so the empty word never belongs to the language. An *$\mathbf{L}_{/}$-grammar* is defined in the same way with the right-division fragment $\mathbf{L}_{/} + \mathcal A$ in place of $\mathbf{L} + \mathcal A$, so that $H$ and the assigned types are built from primitive types by $/$ alone.

## Depends on

- [The Lambek calculus with special non-logical axioms](special-nonlogical-axioms.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §8, pp. 16–17 (alphabets, Lambek grammars with non-logical axioms and their languages, and $\mathbf{L}_{/}$-grammars).
