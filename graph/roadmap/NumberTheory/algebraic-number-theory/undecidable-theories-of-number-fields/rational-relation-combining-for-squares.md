# One rational witness can certify simultaneous squareness of nonzero rationals

**Theorem (Zhang and Sun, Theorem 1.2).** Let $k\ge 1$ be an integer. For indeterminates $X_1,\ldots,X_k$, set

$$
W(X_1,\ldots,X_k)=\left(k+\sum_{s=1}^k X_s^2\right)\left(1+\sum_{s=1}^k X_s^{-2}\right).
$$

The expression

$$
J_k(X_1,\ldots,X_k,Y)=\left(\prod_{s=1}^k X_s^{(k-1)2^{k+1}}\right)\prod_{\varepsilon\in\{-1,1\}^{k}}\left(Y+\sum_{s=1}^k\varepsilon_s\sqrt{X_s}\,W(X_1,\ldots,X_k)^{s-1}\right)
$$

is an integer-coefficient polynomial in $X_1,\ldots,X_k,Y$. For nonzero rationals $A_1,\ldots,A_k$, every $A_s$ is a square in $\mathbb Q$ if and only if $J_k(A_1,\ldots,A_k,y)=0$ for some $y\in\mathbb Q$.

The sign product is even in each formal square root, and the prefactor clears the negative powers contributed by $W$. The proof of the converse uses the bound in (2.1): if an automorphism changes the sign of the last square root, the change in its weighted term is too large to be canceled by changes in the earlier terms. Once that square root is rational, the proof removes its term and applies induction.

## Sources

- G.-R. Zhang and Z.-W. Sun, "$\mathbb{Q} \setminus \mathbb{Z}$ is diophantine over $\mathbb{Q}$ with 32 unknowns", Bulletin of the Polish Academy of Sciences Mathematics 70 (2022), no. 2, 93–106, https://doi.org/10.4064/ba221231-19-3; arXiv:2104.02520v4, Theorem 1.2, p. 2, and its proof in Section 2, pp. 3–5, especially (2.1)–(2.2).
