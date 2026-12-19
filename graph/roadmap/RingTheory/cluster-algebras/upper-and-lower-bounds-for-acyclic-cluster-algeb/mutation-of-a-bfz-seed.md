# Mutation of a BFZ seed

Let $\Sigma=(\mathbf x,\mathbf p,B)$ be a seed over $D=\mathbb Z[\mathbb P]$, where $\mathbb P$ is a torsion-free abelian group written multiplicatively. Fix a direction $k$ in the rank-$n$ cluster. A seed $\Sigma'=(\mathbf x',\mathbf p',B')$ is a **mutation of $\Sigma$ in direction $k$** if its cluster replaces $x_k$ by $P_k(\mathbf x)/x_k$ and leaves the other variables unchanged, and its matrix and coefficients satisfy the following rules. Here $P_k$ is the two-term exchange polynomial of $\Sigma$.

The matrix entries are

$$
b'_{ij}=\begin{cases}
-b_{ij}, & i=k\text{ or }j=k,\\
b_{ij}+\bigl(|b_{ik}|b_{kj}+b_{ik}|b_{kj}|\bigr)/2, & i,j\ne k.
\end{cases}
$$

At $k$ the two coefficients exchange places: $(p_k^{\prime+},p_k^{\prime-})=(p_k^-,p_k^+)$. At every $i\ne k$ the coefficients belong to $\mathbb P$ and satisfy

$$
\frac{p_i^{\prime+}}{p_i^{\prime-}}=\frac{p_i^+}{p_i^-}
\begin{cases}
(p_k^+)^{b_{ki}}, & b_{ki}\ge0,\\
(p_k^-)^{b_{ki}}, & b_{ki}<0.
\end{cases}
$$

A mutation exists exactly when $B'$ is sign-skew-symmetric. Only a ratio is prescribed at each of the other $n-1$ indices: both coefficients there may be multiplied by the same element of $\mathbb P$. Seeds are **mutation equivalent** if one can be obtained from the other by finitely many such steps, including zero steps. For fixed mutation directions, the resulting upper and lower bounds do not depend on these choices of coefficient pairs.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double Bruhat cells*, Duke Math. J. **126** (2005), 1–52. In the [final arXiv:math/0305434v3](https://arxiv.org/pdf/math/0305434v3), §1.1, (1.2)–(1.3), p. 3, and §1.2, Definitions 1.2–1.3, (1.4)–(1.5) and the ensuing paragraphs, p. 4.
