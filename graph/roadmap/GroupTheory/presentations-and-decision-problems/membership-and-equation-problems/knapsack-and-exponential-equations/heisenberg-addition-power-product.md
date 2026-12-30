# A Heisenberg power-product block encodes addition

Let $\mathbb{H}$ be the group of upper triangular $3\times 3$ integer matrices with diagonal entries $1$. For $1\le i\le 4$, let $a_i,b_i,c_i$ be the elements of $\mathbb{H}^4$ with $i$th component $I+E_{12}, I+E_{23}, I-E_{13}$, respectively, and identity components elsewhere. Here $I$ is the identity and $E_{jk}$ is the matrix unit at $(j,k)$. Use the letters

$$
\begin{aligned}
u_1&=a_1c_1c_4, & u_2&=a_2c_2c_4, & u_3&=a_3c_3c_4^{-1},\\
v_1&=a_1^{-1}, & v_2&=a_2^{-1}, & v_3&=a_3^{-1},\qquad f=b_1b_2b_3.
\end{aligned}
$$

A finite word in these seven letters evaluates to $b_1b_2b_3$ if and only if it consists of a word using only $u_1,u_2,u_3$ with $x,y,z$ occurrences, respectively, followed by one $f$, followed by a word using only $v_1,v_2,v_3$ with $x,y,z$ occurrences, respectively, where $x,y,z$ are nonnegative integers satisfying $x+y=z$. The letters within either of the two subwords may appear in any order.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

- [A single Heisenberg coordinate forces the order of letters](heisenberg-single-coordinate-word.md)

## Sources

- V. Roman'kov, "Undecidability of the submonoid membership problem for a sufficiently large finite direct power of the Heisenberg group", Siberian Electronic Mathematical Reports 20 (2023), no. 1, 293–305; arXiv:2209.14786v1, Section 3, Lemma 3.2 and equation (9).
