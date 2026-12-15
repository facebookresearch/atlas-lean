# Matrix relations and affine automaton relations

Let $d\ge1$ be an integer and let $\mathcal M$ be a finite nonempty set of nonzero $d\times d$ integer matrices. Fix the complete [S-automaton](automaton-semigroups.md) $\mathcal T_{\mathcal M}$ given by [the affine transformation automata](affine-transformation-automata.md), with states $m_{M,v}$ indexed by $M\in\mathcal M$ and $v\in V_M$.

For any nonnegative integers $k,l$ and sequences $M_1,\ldots,M_k$ and $N_1,\ldots,N_l$ from $\mathcal M$,

$$
M_1\cdots M_k=N_1\cdots N_l
\quad\Longleftrightarrow\quad
\exists v_1\in V_{M_1},\ldots,v_k\in V_{M_k},\
w_1\in V_{N_1},\ldots,w_l\in V_{N_l}:
m_{M_1,v_1}\cdots m_{M_k,v_k}
=
m_{N_1,w_1}\cdots m_{N_l,w_l}.
$$

Equality on the right means equality of the maps induced by the state sequences. An empty matrix product is the $d\times d$ identity matrix $I_d$, and an empty state sequence acts as the identity map.

In particular, for any nonnegative integer $k$ and $M_1,\ldots,M_k\in\mathcal M$,

$$
M_1\cdots M_k=I_d
\quad\Longleftrightarrow\quad
\exists v_1\in V_{M_1},\ldots,v_k\in V_{M_k}:
m_{M_1,v_1}\cdots m_{M_k,v_k}
\text{ acts as the identity}.
$$

(Lemma 3.6 as printed omits "nonempty" and "nonzero"; it fails for the zero matrix, whose $V_M$ is empty.)

## Depends on

- [Automaton semigroups and monoids](automaton-semigroups.md)
- [Affine transformation automata](affine-transformation-automata.md)

## Sources

- D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237 (2020), 15–52, doi:10.1007/s11856-020-1972-5; read as arXiv:1712.07408v3, <https://arxiv.org/abs/1712.07408v3>: Section 3, Lemma 3.6.
