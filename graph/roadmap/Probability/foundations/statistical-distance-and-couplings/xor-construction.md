# XOR construction of two distributions

Let $p_0, p_1$ be distributions on a finite set $X$, $k \ge 1$ and $c \in \{0,1\}$. The *XOR construction* $\mathrm{XOR}_k(p_0, p_1; c)$ is the distribution on $X^k$ obtained by drawing a selector string $b \in \{0,1\}^k$ uniformly among the strings with $b_1 \oplus \dots \oplus b_k = c$ and then drawing $x_i \sim p_{b_i}$ independently for $i = 1, \dots, k$.

## Remarks

Sahai and Vadhan define the construction for distributions given by sampling circuits $C_0$ and $C_1$: "$D_0$: Uniformly select $(b_1, \dots, b_k) \in \{0, 1\}^k$ such that $b_1 \oplus \cdots \oplus b_k = 0$, and output a sample of $C_{b_1} \otimes \cdots \otimes C_{b_k}$", and $D_1$ likewise with $b_1 \oplus \cdots \oplus b_k = 1$ (Lemma 3.5, the XOR Lemma, p. 210). The lemma states: "There is a polynomial-time computable function that maps a triple $(C_0, C_1, 1^k)$, where $C_0$ and $C_1$ are circuits, to a pair of circuits $(D_0, D_1)$ such that $\|D_0 - D_1\| = \|C_0 - C_1\|^k$" (p. 210), by Proposition 3.6 and an induction (pp. 210–211). That the construction is an image of uniform seeds whenever $p_0$ and $p_1$ are is stated in [the XOR construction from uniform seeds of different types](map-uniform-xor-seed-prod.md).

## Expansion

The following is derived here, not stated in the source. The construction can be sampled from uniform bits by drawing $b_1, \dots, b_{k-1}$ uniformly and setting $b_k = c \oplus b_1 \oplus \dots \oplus b_{k-1}$, which gives the uniform distribution on the strings of parity $c$.

## Sources

- A. Sahai and S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", Journal of the ACM 50(2), 2003, 196–249, Lemma 3.5 (p. 210) and Proposition 3.6 (p. 211), <https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf>.
