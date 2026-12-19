# Contracting homotopy for bounded cochains on a set

**Lemma (Frigerio, Lemma 4.21).** Let $S$ be a nonempty set acted on by a discrete group $\Gamma$, and let $V$ be a real normed space with a left action of $\Gamma$ by linear isometries. For $n\ge 0$, let $C^n=\ell^\infty(S^{n+1};V)$ be the space of bounded functions with the supremum norm and the action $(g\cdot f)(\mathbf{s})=g\cdot f(g^{-1}\mathbf{s})$, where $g^{-1}$ acts on every coordinate of the tuple $\mathbf{s}$. Set $C^{-1}=V$, let $\delta^{-1}:C^{-1}\to C^0$ send each vector to the corresponding constant function, and let $\delta^n:C^n\to C^{n+1}$ for $n\ge 0$ be the alternating sum over deletions of one input coordinate, starting with a plus sign for the first deletion.

Fix $t\in S$. The maps $k^n:C^n\to C^{n-1}$ given by $k^0 f=f(t)$ and, for $n\ge 1$, by

$$
(k^n f)(s_1,\ldots,s_n)=f(t,s_1,\ldots,s_n)
$$

have norm at most one and satisfy

$$
k^0\delta^{-1}=\mathrm{id}_V,\qquad
\delta^{n-1}k^n+k^{n+1}\delta^n=\mathrm{id}_{C^n}\quad(n\ge 0).
$$

They give a contracting homotopy of the underlying normed-space complex; equivariance of the homotopy is not required for a strong resolution.

## Depends on

- [Relatively injective Banach G-module and strong resolution](relatively-injective-banach-g-module-and-strong-resolution.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Section 4.9, Lemma 4.21 and its proof, p. 57.
