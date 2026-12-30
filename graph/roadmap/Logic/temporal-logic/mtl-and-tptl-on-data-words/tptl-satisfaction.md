# TPTL satisfaction on ω-data words

Let $w=(P_i,d_i)_{i\in\mathbb N}$ be an $\omega$-data word over a finite set $P$ of propositions. A valuation $\nu:X\to\mathbb N$ assigns a datum to each register in the set $X$ of register names. Write $w,i,\nu\models\varphi$ for satisfaction of a TPTL formula at position $i$ with this valuation.

- An atom $p$ holds exactly when $p\in P_i$. Negation and conjunction have their usual Boolean meanings.
- The test $x\in I$ holds exactly when $d_i-\nu(x)\in I$, with the difference taken in $\mathbb Z$.
- The formula $x.\alpha$ holds exactly when $w,i,\nu[x\mapsto d_i]\models\alpha$, where the new valuation agrees with $\nu$ on every other register.
- The formula $\alpha\,\mathsf U\,\beta$ holds exactly when some $j>i$ satisfies $w,j,\nu\models\beta$ and every $h$ with $i<h<j$ satisfies $w,h,\nu\models\alpha$. The latter condition is empty for $j=i+1$.

The word satisfies $\varphi$ if and only if $w,0,\nu_0\models\varphi$, where $\nu_0(x)=d_0$ for every $x\in X$.

## Depends on

- [ω-data words over the natural numbers](omega-data-words.md)
- [TPTL formulas with registers](tptl-formulas.md)

## Proof depends on

None.

## Sources

Definitions and conventions in the preliminaries:

- C. Carapelle, S. Feng, O. Fernández Gil and K. Quaas, "On the expressiveness of TPTL and MTL over ω-data words", in *Proceedings of the 14th International Workshop on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, pp. 174–187, 2014, doi:[10.4204/EPTCS.151.12](https://doi.org/10.4204/EPTCS.151.12); read in arXiv:1311.6250v2 ([arXiv](https://arxiv.org/abs/1311.6250v2)), whose numbering is used: the definitions of data words, MTL, TPTL and their fragments in the preliminaries, Theorem 3 with its proof, and Propositions 5, 8 and 12.
