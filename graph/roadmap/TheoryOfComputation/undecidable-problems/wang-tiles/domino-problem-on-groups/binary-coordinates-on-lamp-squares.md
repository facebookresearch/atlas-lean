# Binary coordinates on finite lamp squares

Fix an integer $n\ge 0$ and a bit sequence $b:J\to\{0,1\}$ on the lamp positions $J=\mathbb Z+\tfrac12$. For $h\in\mathcal H_n$ and $v\in\mathcal V_n$, identify the values in $\mathbb Z/2$ with the digits $0,1$, and let $\oplus$ denote addition modulo $2$ with the result read as an integer digit. Define the horizontal and vertical coordinate maps by

$$
\begin{aligned}
\eta_{b,n}(h)&=\sum_{j=0}^{n-1}2^j\bigl(h(-j-\tfrac12)\oplus b(-j-\tfrac12)\bigr),\\
\nu_{b,n}(v)&=\sum_{j=0}^{n-1}2^j\bigl(v(j+\tfrac12)\oplus b(j+\tfrac12)\bigr).
\end{aligned}
$$

The empty sums are zero. The product coordinate map identifies $\mathcal S_n$ bijectively with $\{0,\ldots,2^n-1\}^2$.

## Depends on

- [Finite sea-level lamp subgroups](finite-sea-level-lamp-subgroups.md)

## Proof depends on

None.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", Transactions of the American Mathematical Society (2026), doi:10.1090/tran/9765; arXiv:2402.14508v1, Section 5, Equation (4).
