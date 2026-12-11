# Principal part of the exponential vector field

Work internally in the cartesian closed setting of synthetic differential geometry.
The line $R$ is a commutative $\mathbb Q$-algebra object satisfying the
Kock–Lawvere axiom. Write $D$ for its square-zero infinitesimals. Suppose $M$ and the $R$-module $V$ are microlinear. Assume
also that $V$ is Euclidean: internally, every map $D\to V$ has the form
$d\mapsto a+db$ for a unique pair $(a,b)\in V\times V$. Let $X$ and $Y$ be vector fields
on $M$ and $V$, respectively. Write $\eta:V\to V$ for the principal part of
$Y$, so that $Y_d(v)=v+d\eta(v)$.

The function space $V^M$ is Euclidean. The principal part $\theta:V^M\to V^M$
of the exponential vector field is given by

$$
\theta(u)(m)=\eta(u(m))-(D_Xu)(m)\qquad(u:M\to V,\ m\in M),
$$

where $D_Xu$ is the directional derivative of $u$ along $X$. In other words,
the infinitesimal transformation at $d$ sends $u$ to $u+d\theta(u)$.

Source: A. Kock and G. E. Reyes, [*Ordinary differential equations and their exponentials*](https://tildeweb.au.dk/au76680/kocre.pdf),
Central European Journal of Mathematics **4** (2006), §1, p. 66 (setting), §2, pp. 70–71 (Euclidean modules and principal parts), and §3, p. 76, equation (19) and the paragraph leading to it.

## Depends on

- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Exponential of two synthetic vector fields](exponential-vector-field.md)
- [Microlinear object](../infinitesimally-linear-and-microlinear-objects/microlinear-object.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)
- [Tangent bundle of a module satisfying the vector form](../tangent-bundles/tangent-bundle-of-a-module.md)
- [Directional derivative along a vector field](../directional-derivatives/directional-derivative.md)

## Proof depends on

- [Microlinear objects are infinitesimally linear and have Property W](../infinitesimally-linear-and-microlinear-objects/microlinear-objects-are-infinitesimally-linear.md)
- [Infinitesimal transformations are invertible](infinitesimal-transformations-are-invertible.md)
