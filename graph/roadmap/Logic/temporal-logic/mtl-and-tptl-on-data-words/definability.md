# Definability over ω-data words

Let $P$ be a finite set of propositions and $W_P$ the set of all $\omega$-data words over $P$. For an MTL or TPTL formula $\varphi$ over $P$, write $L_P(\varphi)$ for the set of words in $W_P$ satisfying $\varphi$ at position $0$, with all TPTL registers initialised to the first datum of the word.

For a class $\mathcal C$ of MTL or TPTL formulas over $P$, the predicate of *definability in $\mathcal C$* is

$$
D_{\mathcal C}(\varphi)\quad\Longleftrightarrow\quad
\exists\psi\in\mathcal C,\quad L_P(\psi)=L_P(\varphi).
$$

The same witness $\psi$ must agree with $\varphi$ on every word, including words whose data decrease. Only the witness has to belong to $\mathcal C$.

## Depends on

- [ω-data words over the natural numbers](omega-data-words.md)
- [MTL satisfaction on ω-data words](mtl-satisfaction.md)
- [TPTL satisfaction on ω-data words](tptl-satisfaction.md)

## Proof depends on

None.

## Sources

Definitions and conventions in the preliminaries:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
