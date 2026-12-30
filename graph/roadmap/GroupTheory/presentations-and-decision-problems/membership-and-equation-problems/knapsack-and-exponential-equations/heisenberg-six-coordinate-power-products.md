# Six Heisenberg coordinates transmit two exponents

Let $\mathbb{H}$ be the group of upper triangular $3\times 3$ integer matrices with diagonal entries $1$. For $1\le i\le 6$, let $a_i,b_i,c_i$ in $\mathbb{H}^6$ have $i$th component $I+E_{12}, I+E_{23}, I-E_{13}$, respectively, and identity components elsewhere, with $I$ the identity and $E_{jk}$ the matrix unit at $(j,k)$. Take the letters

$$
\begin{aligned}
u_1&=a_1c_1, & u_2&=a_2c_2, & u_3&=a_1^{-1}a_3c_3, & u_4&=a_2^{-1}a_4c_4,\\
u_5&=a_3^{-1}a_5c_5, & u_6&=a_4^{-1}a_6c_6, & u_7&=a_5^{-1}, & u_8&=a_6^{-1},\\
f_r&=b_{2r-1}b_{2r} &&(1\le r\le 3).
\end{aligned}
$$

A finite word in these letters evaluates to $b_1b_2b_3b_4b_5b_6$ if and only if there are nonnegative integers $x,y$ with the following property. For each $r=1,2,3$, retain only the letters $u_{2r-1},u_{2r},f_r,u_{2r+1},u_{2r+2}$ in the word. The resulting subword has $x$ copies of $u_{2r-1}$ and $y$ copies of $u_{2r}$ in any order, then one $f_r$, then $x$ copies of $u_{2r+1}$ and $y$ copies of $u_{2r+2}$ in any order.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

- [A single Heisenberg coordinate forces the order of letters](heisenberg-single-coordinate-word.md)

## Sources

- V. Roman'kov, "Undecidability of the submonoid membership problem for a sufficiently large finite direct power of the Heisenberg group", Siberian Electronic Mathematical Reports 20 (2023), no. 1, 293–305; arXiv:2209.14786v1, Section 3, Lemma 3.3, equation (10) and Table 3.
