# Second words of a part reduced to its borders are palindromic

Let $W$ be the [Bell–Potapov encoding](identity-correspondence-encoding.md) of a restricted instance with $n$ pairs, let $1 \le j \le 4$, and let $X$ be a part of type $j$ of a product of elements of $W$. If the second word of $X$ reduces to its initial and final border letters $x_p x_q^{-1}$, then, with the border letters between consecutive factors cancelled, this second word is

$$x_p \cdot b_j\, \varphi_j(z_1)\, \varphi_j(z_2) \cdots \varphi_j(z_k) \cdot b_j^{-1} \cdot \psi_j(z_k) \cdots \psi_j(z_2)\, \psi_j(z_1) \cdot x_q^{-1}$$

for some $k \ge 0$ and $2 \le z_1, \dots, z_k \le n - 1$ (Lemma 7 of the source).

## Depends on

- [Bell–Potapov encoding of a restricted Post correspondence instance](identity-correspondence-encoding.md)

## Proof depends on

None.

## Proof sketch

Take $j = 1$. A part beginning with the element of $W_0$ continues with elements of $W_1$, giving the second word $b_1 \varphi_1(z_1) \cdots \varphi_1(z_k)$ between the border letters; its final $b_1$ can only be cancelled by the element of $W_2$, the only element whose second word begins with $b_1^{-1}$. The letters $a_1$ must then be cancelled by elements of $W_3$, and only the order $\psi_1(z_k), \dots, \psi_1(z_1)$ cancels every $b_1^{-1}$, since an element of $W_1$ cannot follow one of $W_3$ within the part. A part not beginning with the element of $W_0$ cannot reduce to its border letters, since no $b_1$ is available to cancel the last letter of the elements of $W_2$ or $W_3$. The other types are alike.

## Sources

- P. C. Bell and I. Potapov, "On the undecidability of the identity correspondence problem and its applications for word and matrix semigroups", *International Journal of Foundations of Computer Science* 21(6):963–978, 2010, doi:10.1142/S0129054110007660; read in arXiv:0902.1975v3, <https://arxiv.org/abs/0902.1975v3>: Section 2, Lemma 7 with its proof.
