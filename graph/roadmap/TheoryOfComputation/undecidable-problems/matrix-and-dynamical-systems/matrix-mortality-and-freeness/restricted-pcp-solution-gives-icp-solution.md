# A restricted Post correspondence solution gives an identity correspondence solution

Let $W$ be the [Bell–Potapov encoding](identity-correspondence-encoding.md) of a restricted instance $P$ with $n$ pairs, and let $l_1, \dots, l_k$ be a solution of $P$. Then $w_0 w_1 \cdots w_{15}$ is a solution of $W$, where $w_y$ is the element of $W_y$ for even $y$, and $w_y$ is the product of the elements of $W_y$ with indices $j = l_1, \dots, l_k$ in this order for $y \equiv 1 \pmod 4$ and in the reverse order $l_k, \dots, l_1$ for $y \equiv 3 \pmod 4$. In particular $W$ has a solution whenever $P$ has one (Lemma 8 of the source).

## Depends on

- [Bell–Potapov encoding of a restricted Post correspondence instance](identity-correspondence-encoding.md)

## Proof depends on

None.

## Proof sketch

The factors of type $1$ multiply to the first word $x_8\, v_{11}^{-1} u_{11} u_{1 l_1} \cdots u_{1 l_k} u_{1n} v_{1n}^{-1} v_{1 l_k}^{-1} \cdots v_{1 l_1}^{-1}\, x_2^{-1}$, which is $x_8 x_2^{-1}$ because $u_1 u_{l_1} \cdots u_{l_k} u_n = v_1 v_{l_1} \cdots v_{l_k} v_n$, and to the second word $x_8\, b_1 \varphi_1(l_1) \cdots \varphi_1(l_k)\, b_1^{-1} \psi_1(l_k) \cdots \psi_1(l_1)\, x_2^{-1} = x_8 x_2^{-1}$. The factors of types $2$, $3$ and $4$ give $x_2 x_4^{-1}$, $x_4 x_6^{-1}$ and $x_6 x_8^{-1}$ in both words in the same way, and the product is $(\varepsilon, \varepsilon)$.

## Sources

- P. C. Bell and I. Potapov, "On the undecidability of the identity correspondence problem and its applications for word and matrix semigroups", *International Journal of Foundations of Computer Science* 21(6):963–978, 2010, doi:10.1142/S0129054110007660; read in arXiv:0902.1975v3, <https://arxiv.org/abs/0902.1975v3>: Section 2, Lemma 8 with its proof.
