# The symplectic isoperimetric implication for symmetric Mahler volume

Fix an integer $n\ge 1$. On $\mathbb R_q^n\times\mathbb R_p^n$ use the form
$\sum_{i=1}^n dq_i\wedge dp_i$. Write $B$ for the open Euclidean unit ball and
$\operatorname{Vol}$ for $2n$-dimensional Lebesgue volume.

Suppose the symplectic isoperimetric inequality

$$
\frac{c(\Sigma)}{c(B)}\le
\left(\frac{\operatorname{Vol}(\Sigma)}{\operatorname{Vol}(B)}\right)^{1/n}
$$

holds for every convex body $\Sigma\subseteq\mathbb R^{2n}$ and every
normalized symplectic capacity $c$. Here a convex body is compact and convex
with nonempty interior. A capacity on subsets is monotone under inclusion,
scales by $|\alpha|$ under a diffeomorphism pulling the form back to $\alpha$
times itself, and takes value $\pi R^2$ on both the ball of radius $R>0$ and
the cylinder over a radius-$R$ disc in the first coordinate pair.

Then every convex body $K\subseteq\mathbb R^n$ with $K=-K$ satisfies the
[symmetric Mahler conjecture](sharp-bound-and-hanner-equality/conjecture.md)
in dimension $n$:

$$
|K|\,|K^\circ|\ge \frac{4^n}{n!},
\qquad K^\circ=\{p:p\cdot q\le 1\text{ for all }q\in K\}.
$$

Here $|\cdot|$ is $n$-dimensional Lebesgue volume.

## Remarks

The source's claims beyond the statement above. Artstein-Avidan, Karasev and
Ostrover note that their argument needs the inequality only for the
Hofer–Zehnder capacity and only for the products $\Sigma=K\times K^\circ$,
with $K\subseteq\mathbb R^n$ a convex body and $K=-K$ (Remark 1.9, p. 5).

## Depends on

- [Volume product of an origin-symmetric convex body](volume-product-at-the-origin.md)
- [Symplectic capacity axioms](../../../differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/symplectic-rigidity-and-hofer-geometry/symplectic-capacity-axioms.md)
- [Hofer–Zehnder capacity](../../../differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/symplectic-rigidity-and-hofer-geometry/hofer-zehnder-capacity.md)

## Proof depends on

- [Hofer–Zehnder capacity of a symmetric polar product](capacity-of-a-symmetric-polar-product.md)
- [Hofer–Zehnder normalization and almost-existence of closed characteristics](../../../differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/symplectic-rigidity-and-hofer-geometry/hofer-zehnder-capacity-normalization-and-almost-existence.md)
- [Outer measure of a Cartesian rectangle](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)

## Sources

- S. Artstein-Avidan, R. Karasev and Y. Ostrover, [*From symplectic measurements to the Mahler conjecture*](https://doi.org/10.1215/00127094-2794999), Duke Math. J. 163 (2014), 2003–2022. [arXiv:1303.4197v2](https://arxiv.org/pdf/1303.4197v2), Definition 1.1 and Conjecture 1.2, pp. 2–3, Theorems 1.6 and 1.7, p. 4, proof of Theorem 1.6 and Remark 1.9, p. 5.
