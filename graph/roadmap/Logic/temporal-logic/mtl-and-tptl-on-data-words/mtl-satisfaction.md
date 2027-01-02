# MTL satisfaction on ω-data words

Let $P$ be a finite set of propositions and $w=(P_i,d_i)_{i\in\mathbb N}$ an $\omega$-data word over $P$. Write $w,i\models\varphi$ for satisfaction of an MTL formula $\varphi$ at position $i$.

- An atom $p$ holds exactly when $p\in P_i$. Negation and conjunction have their usual Boolean meanings.
- The formula $\alpha\,\mathsf U_I\,\beta$ holds exactly when there is a position $j>i$ such that $d_j-d_i\in I$, $w,j\models\beta$ and $w,h\models\alpha$ for every $i<h<j$. Subtraction takes place in $\mathbb Z$. When $j=i+1$ there is no condition on $\alpha$.

The word satisfies $\varphi$ if and only if $w,0\models\varphi$.

## Depends on

- [ω-data words over the natural numbers](omega-data-words.md)
- [MTL formulas with integer intervals](mtl-formulas.md)

## Proof depends on

None.

## Sources

Definitions and conventions in the preliminaries:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
