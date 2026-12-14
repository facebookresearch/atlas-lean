# The grid data structure on a torus of even side

Let $m \ge 1$ and $\Sigma_{\mathrm{grid}} = \{X_0, X_1, Y_0, Y_1\}$. The *grid data structure* $\mathfrak A_{2m} = (G_{2m}, (P_\sigma)_{\sigma \in \Sigma_{\mathrm{grid}}}, f_1, f_2)$ is the [$2$-data structure](../local-first-order-logic-with-data.md) over $\Sigma_{\mathrm{grid}}$ whose universe is the set $G_{2m} = \mathbb Z_{2m} \times \mathbb Z_{2m}$ of the [torus grid](torus-grid.md) $\mathcal G_{2m}$, with $\mathbb Z_{2m} = \{0, \ldots, 2m - 1\}$, and

- for $k \in \{0, 1\}$, $P_{X_k} = \{(i, j) \in G_{2m} : i \equiv k \pmod 2\}$ and $P_{Y_k} = \{(i, j) \in G_{2m} : j \equiv k \pmod 2\}$;
- for $i, j \in \{0, \ldots, 2m - 1\}$, $f_1(i, j) = (\lfloor i/2 \rfloor \bmod m) + m \cdot (\lfloor j/2 \rfloor \bmod m)$;
- for $i, j \in \{1, \ldots, 2m\}$, $f_2(i \bmod 2m, j \bmod 2m) = f_1(i - 1, j - 1)$.

## Remarks

The source defines: "For $k \in \{0, 1\}$, we have $P_{X_k} = \{(i, j) \in G_{2m} \mid i \equiv k \bmod 2\}$ and $P_{Y_k} = \{(i, j) \in G_{2m} \mid j \equiv k \bmod 2\}$. For all $i, j \in \{0, \ldots, 2m - 1\}$, we set $f_1(i, j) = ((i/2) \bmod m) + m * ((j/2) \bmod m)$ (where $/$ stands for the Euclidian division). Finally, for all $i, j \in \{1, \ldots, 2m\}$, set $f_2(i \bmod (2m), j \bmod (2m)) = f_1(i - 1, j - 1)$." (p. 1:23).

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [The torus grid](torus-grid.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 3.2.1, the definition of $\mathfrak A_{2m}$, Figure 6 and Example 3.22 (pp. 1:23–1:25).
