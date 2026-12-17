# A Post correspondence instance as a morphism into 6×6 matrices

Let $(u_\alpha, v_\alpha)_{\alpha \in [d]}$ be pairs of words over an alphabet $\Sigma$ of size $b$, an instance of the Post correspondence problem, and for a word $w = w_1 \cdots w_n$ over $[d]$ write $U(w) = u_{w_1} \cdots u_{w_n}$ and $V(w) = v_{w_1} \cdots v_{w_n}$. Fix a bijection $\sigma_\Sigma : \Sigma \to [b]$ and let $\sigma(x) = \sum_{j=1}^{\lvert x\rvert} \sigma_\Sigma(x_j)\, b^{\lvert x\rvert - j}$ be the numeric value of a word $x$ over $\Sigma$, so that $\sigma(x) = \sigma(y)$ only when $x = y$. Let $\lambda$ be a rational number.

This is the statement that there are matrices $A^{(1)}, \dots, A^{(d)}$ with nonnegative integer entries, of size $6 \times 6$, such that, with $\lvert L\rangle = \lvert 6\rangle$ and $\lvert R\rangle = \lvert 1\rangle - \lvert 2\rangle + \lvert 3\rangle - (\lambda + 1)\lvert 6\rangle$, every word $w$ over $[d]$ satisfies

$$
\langle L \rvert A^{(w_1)} \cdots A^{(w_n)} \lvert R\rangle = \bigl(\sigma(U(w)) - \sigma(V(w))\bigr)^2 - (\lambda + 1).
$$

In particular the value is $-(\lambda + 1)$ when $U(w) = V(w)$ and at least $-\lambda$ otherwise.

## Expansion

1. Define $A(u, v) \in \mathbb{N}^{6\times 6}$ for words $u, v$ over $\Sigma$ from $\sigma(u)$, $\sigma(v)$, $b^{\lvert u\rvert}$ and $b^{\lvert v\rvert}$, and set $A^{(\alpha)} = A(u_\alpha, v_\alpha)$ (Kliesch, Gross and Eisert, 2014, arXiv:1404.4466v2, Appendix C, proof of Lemma 11, p. 6).
2. Prove that $A(u_1, v_1)\, A(u_2, v_2) = A(u_1 u_2, v_1 v_2)$ for all words $u_1, u_2, v_1, v_2$ over $\Sigma$ (stated without proof in Kliesch, Gross and Eisert, 2014, arXiv:1404.4466v2, Appendix C, Equation (C4), p. 6).
3. Prove that $\langle L \rvert A(u, v) \lvert R\rangle = (\sigma(u) - \sigma(v))^2 - (\lambda + 1)$ for all words $u, v$, which with step 2 gives the displayed identity (stated without proof in Kliesch, Gross and Eisert, 2014, arXiv:1404.4466v2, Appendix C, Equation (C5), p. 6).
4. Prove that $\sigma(x) = \sigma(y)$ only when $x = y$ (stated without proof in Kliesch, Gross and Eisert, 2014, arXiv:1404.4466v2, Appendix C, proof of Lemma 11, p. 6).
5. Deduce from the displayed identity and step 4 that the value is $-(\lambda + 1)$ when $U(w) = V(w)$ and at least $-\lambda$ otherwise (stated without proof in Kliesch, Gross and Eisert, 2014, arXiv:1404.4466v2, Appendix C, proof of Lemma 11, p. 6).

## Depends on

- [The Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Sources

- M. Kliesch, D. Gross and J. Eisert, "Matrix-product operators and states: NP-hardness and undecidability", *Physical Review Letters* 113(16), 160503, 2014, doi:[10.1103/PhysRevLett.113.160503](https://doi.org/10.1103/PhysRevLett.113.160503). Numbering of the version read, arXiv:1404.4466v2: Lemma 11 (p. 4) and its proof in Appendix C, Equations (C1)–(C5) (pp. 5–6).
