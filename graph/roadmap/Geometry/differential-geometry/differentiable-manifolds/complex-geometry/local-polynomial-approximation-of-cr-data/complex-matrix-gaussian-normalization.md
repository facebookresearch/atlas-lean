# Complex matrix Gaussian normalization

**Lemma (Lebl, §3.3, Lemma 3.3.4, pp. 118–119).** Let $n\ge 1$ and let $A=R+iS$ be an $n\times n$ complex matrix with real matrices $R,S$. Suppose $x^{\mathsf T}Rx>0$ and $\|Sx\|<\|Rx\|$ for every nonzero $x\in\mathbb R^n$, where the norm is Euclidean. Write $q(v)=\sum_{j=1}^n v_j^2$ for $v\in\mathbb C^n$. With Lebesgue measure $dx$ on $\mathbb R^n$, the integral is absolutely convergent and satisfies

$$
\int_{\mathbb R^n} e^{-q(Ax)}\det A\,dx=\pi^{n/2}.
$$

## Proof depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof

Let $W$ be the set of matrices satisfying the two strict inequalities. The minima of $x^{\mathsf T}Rx$ and $\operatorname{Re}q(Ax)=\|Rx\|^2-\|Sx\|^2$ on the real unit sphere are positive. This makes $W$ open and gives, locally uniformly in $A\in W$, a constant $c>0$ with $\operatorname{Re}q(Ax)\ge c\|x\|^2$. The integrand and its first derivatives in the matrix entries are thus bounded locally by a polynomial in $\|x\|$ times $e^{-c\|x\|^2}$. This proves absolute convergence and justifies differentiation under the integral, so the integral is holomorphic on $W$.

The path $R+itS$, $0\le t\le1$, joins $A$ to $R$ inside $W$, and the real segment from $R$ to the identity stays in $W$ by positivity of the quadratic form. Thus $W$ is connected. On the real part of $W$, positive definiteness implies invertibility, and the same real segment shows that the determinant is positive. The real change of variables $u=Rx$ then reduces the integral to a product of $n$ ordinary Gaussian integrals, giving $\pi^{n/2}$. The integral is therefore constant on a real neighborhood of the identity. Its Taylor series there has no nonconstant coefficients, since they can be computed by differentiation along the real entries. The holomorphic identity principle extends the equality throughout $W$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5, §3.3, Lemma 3.3.4, pp. 118–119; Exercises 3.3.2–3.3.4, p. 119, for the uniform bound, the matrix domain, and differentiation under the integral.
