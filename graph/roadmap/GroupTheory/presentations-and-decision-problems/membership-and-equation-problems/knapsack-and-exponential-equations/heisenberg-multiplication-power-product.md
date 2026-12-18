# A Heisenberg power-product block encodes multiplication

Let $\mathbb{H}$ be the group of upper triangular $3\times 3$ integer matrices with diagonal entries $1$. Let $I$ be the $3\times 3$ identity matrix and let $E_{jk}$ be the $3\times 3$ matrix whose only nonzero entry is a $1$ in position $(j,k)$. For $1\le i\le 8$, define $a_i,b_i,c_i$ in $\mathbb{H}^8$ by taking their $i$th components to be $I+E_{12}$, $I+E_{23}$ and $I-E_{13}$, respectively, and every other component to be $I$. Use the fourteen letters

$$
\begin{aligned}
g_1&=a_1c_1a_7, & g_2&=a_2c_2,\\
g_3&=a_1^{-1}a_3c_3, & g_4&=a_2^{-1}a_4c_4b_7,\\
g_5&=a_3^{-1}a_5c_5a_7^{-1}, & g_6&=a_4^{-1}a_6c_6,\\
g_7&=a_5^{-1}, & g_8&=a_6^{-1}b_7^{-1},\\
g_9&=a_8c_8c_7, & g_{10}&=a_8^{-1},\\
f_1&=b_1b_2, & f_2&=b_3b_4,\\
f_3&=b_5b_6, & f_4&=b_8.
\end{aligned}
$$

Among finite words in these fourteen letters evaluating to $b_1b_2b_3b_4b_5b_6b_8$, the possible vectors of occurrence counts, in the order $(g_1,\ldots,g_{10},f_1,\ldots,f_4)$, are precisely $(x,y,x,y,x,y,x,y,z,z,1,1,1,1)$ for nonnegative integers $x,y,z$ satisfying $xy=z$.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

- [A single Heisenberg coordinate forces the order of letters](heisenberg-single-coordinate-word.md)
- [Six Heisenberg coordinates transmit two exponents](heisenberg-six-coordinate-power-products.md)

## Sources

- V. Roman'kov, "Undecidability of the submonoid membership problem for a sufficiently large finite direct power of the Heisenberg group", Siberian Electronic Mathematical Reports 20 (2023), no. 1, 293–305; arXiv:2209.14786v1, Section 3, Lemma 3.4, equation (11) and Table 4 (coordinate form).
