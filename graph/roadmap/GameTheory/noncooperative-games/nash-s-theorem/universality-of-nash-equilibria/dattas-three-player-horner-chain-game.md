# Datta's three-player Horner-chain game

Let $F_1, \dots, F_r$ be real polynomials in $n$ variables, none of them constant, whose common zeros all lie in the open simplex $\{x : x_i > 0 \text{ for all } i,\ \sum_i x_i < 1\}$, let $d_{ij}$ be the highest power of $x_i$ in $F_j$, and set $D = \sum_{j=1}^r \bigl(\prod_{i=1}^n (1 + d_{ij}) - 1\bigr)$. Use these degree bounds throughout the recursive coefficient expansions, including for coefficients that vanish. Expanding each $F_j$ by Horner's rule one variable at a time gives a chain of $D - r$ intermediate polynomials, each obtained from earlier ones (or from constants) by multiplying one of them by a variable and adding another or a constant; this yields $D$ equations, $D - r$ *chain equations* equating each intermediate value to the step that produces it and the $r$ final equations $F_j = 0$. *Datta's Horner-chain game* is the three-player game in which

- the first player has $n + 1$ pure strategies, whose weights $a_1, \dots, a_n$ play the role of $x_1, \dots, x_n$ (with slack weight $a_0 = 1 - \sum_i a_i$);
- the second player has $D - r + 1$ pure strategies, whose weights $b_1, \dots, b_{D-r}$ are fixed affine rescalings of the intermediate values (value $= s_k b_k + \delta_k$ with constants $s_k \ne 0$ and $\delta_k$ chosen so that $b_k > 0$ and $\sum_k b_k < 1$ at every common zero), with slack weight $b_0$;
- the third player has $D + 1$ pure strategies, with weights $c_0, \dots, c_D$.

Index the third player's non-slack strategies by all Horner steps and the second player's non-slack strategies by the intermediate steps. The slack strategy of each player has cost zero. For a step $t$ that multiplies its first operand by $x_i$ and adds its second operand, prescribe the third player's cost for $t$ as the target value minus $a_i$ times the first operand minus the second operand. Substitute $s_u b_u+\delta_u$ for an intermediate step $u$ wherever it occurs as an operand. The target is $s_t b_t+\delta_t$ at an intermediate step and zero at the final step of a chain. The second player's cost for $t$ is $c_t-1/(D+1)$. For $1\le i\le\min(n,r)$ the first player's cost for strategy $i$ is $c_t-1/(D+1)$ at the final step $t$ of the chain for $F_i$; its remaining strategies have cost zero. At a pure profile, evaluate these prescribed cost polynomials with each player's chosen strategy given weight one and all their other strategies given weight zero.

Source's version: the proof of Theorem 5 (pp. 5–6 of arXiv:math/0301001) builds $\prod_i(1+d_{ij})-1$ equations for each $F_j$, and $D$ here is their total; when every $d_{ij}=d$ it is $r((1+d)^n-1)$, the count of Theorem 2 (p. 2). The statement of Theorem 5 (p. 4) prints $D=-1+\sum_j\prod_i(1+d_{ij})$ instead, which exceeds this total by $r-1$. The proof pins the third player's weights at $1/D$, which leaves its slack weight positive only when $r>n$; this page pins them at $1/(D+1)$, which leaves room for a positive slack weight even if every non-slack weight is pinned.

## Depends on

- [Any block-affine polynomials are realized as expected pure-strategy costs](any-block-affine-polynomials-are-realized-as-expected-pure-strategy-costs.md)

## Sources

- Ruchira S. Datta, "Universality of Nash Equilibria", Mathematics of Operations Research 28(3) (2003), 424–432. Lemma 4 and proof of Theorem 5 (arXiv:math/0301001 numbering).
