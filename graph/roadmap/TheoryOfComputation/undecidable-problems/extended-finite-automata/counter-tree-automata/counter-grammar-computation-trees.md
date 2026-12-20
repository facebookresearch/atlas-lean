# Computation trees preserve nonemptiness of R-mode indexed counter grammars

There is an algorithm that, given the finite description of an indexed counter grammar $G$, outputs a finite description of a global one-counter tree automaton $\mathcal A_G$ such that

$$
L_R(G)\ne\varnothing \quad\Longleftrightarrow\quad L(\mathcal A_G)\ne\varnothing.
$$

The grammar generates **words**; the automaton recognizes **trees of productions**. The equivalence is about the existence of a word and the existence of a tree, not equality of these languages. The empty word counts as a word.

## Proof sketch

Herrmann and Mörbitz erase terminals from right-hand sides: success then means deriving the empty word by some sequence of productions. A tree node is labeled by the production used there; its rank is the number of nonterminal occurrences on that production’s right-hand side. Preorder lists the productions in leftmost derivation order. In particular a start rule $S\to\varepsilon$ gives a rank-zero tree label, not an empty tree.

A read transition tests zero for a bottom rule, decrements a positive counter for a pop rule, and leaves the counter alone for a rule that does not inspect it. When the traversal reaches a child, its auxiliary state adds the number of $\gamma$ symbols attached to that child; the bottom marker contributes zero. Thus both $\gamma^n$ and $\gamma^n\#$ give the update $+n$. The two inductions in the proof read an accepting computation as a successful derivation and recover an accepting computation from a successful derivation.

## Depends on

- [R-mode languages of indexed counter grammars](r-mode-indexed-counter-grammar.md)
- [Global one-counter tree automata and their languages](global-one-counter-tree-automaton.md)

## Proof depends on

None.

## Sources

- L. Herrmann and R. Mörbitz, [“Global one-counter tree automata”](https://doi.org/10.1016/j.tcs.2026.115840), *Theoretical Computer Science* 1071 (2026), 115840. [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1), Appendix C.1, Lemma 8, pp. 21–24 (production alphabet, transition construction, and the two directions in Properties 5 and 6).
