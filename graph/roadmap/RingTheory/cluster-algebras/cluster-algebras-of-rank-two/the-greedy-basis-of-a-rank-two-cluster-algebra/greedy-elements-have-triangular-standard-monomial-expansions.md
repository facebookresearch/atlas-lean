# Greedy elements have triangular expansions in standard monomials

**Lemma (Lee–Li–Zelevinsky, Lemma 6.1).** Let $b,c$ be positive integers and let $(x_m)_{m\in\mathbb Z}$ be the cluster variables of the coefficient-free rank-two cluster algebra $\mathcal A(b,c)$, indexed so that $x_0x_2=1+x_1^b$ and $x_1x_3=1+x_2^c$. For an integer $t$ put $[t]_+=\max(t,0)$. For $v=(v_1,v_2)\in\mathbb Z^2$ write $d(v)=[v_1]_+ + [v_2]_+$ and denote the standard monomial at $v$ by

$$
z[v]=x_0^{[v_2]_+}x_1^{[-v_1]_+}x_2^{[-v_2]_+}x_3^{[v_1]_+}.
$$

If $a=(a_1,a_2)$ has $a_1,a_2>0$, then the greedy element $x[a_1,a_2]$ for the initial cluster $\{x_1,x_2\}$ has the following expansion in the standard-monomial basis:

$$
x[a_1,a_2]=z[a]+\sum_{\substack{v\in\mathbb Z^2\\d(v)<d(a)}}u(v;a)z[v],
$$

where the coefficients $u(v;a)$ are integers and only finitely many are nonzero.

## Depends on

- [Existence and uniqueness for the greedy coefficient recurrence](pointed-coefficients-determine-a-greedy-element.md)
- [Acyclicity characterizes the standard monomial basis](../../upper-and-lower-bounds-for-acyclic-cluster-algeb/basis-criterion.md)

## Sources

- Kyungyong Lee, Li Li and Andrei Zelevinsky, [*Greedy elements in rank 2 cluster algebras*](https://doi.org/10.1007/s00029-012-0115-1), *Selecta Mathematica (N.S.)* **20** (2014), no. 1, 57–82. [arXiv:1208.2391v3](https://arxiv.org/pdf/1208.2391v3), §6, definition of the standard monomials and (6.1), p. 21; order (6.4) and Lemma 6.1, (6.5), p. 22.
