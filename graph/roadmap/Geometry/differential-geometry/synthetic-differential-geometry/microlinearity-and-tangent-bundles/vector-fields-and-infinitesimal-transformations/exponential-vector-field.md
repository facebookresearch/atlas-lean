# Exponential of two synthetic vector fields

Work internally in the cartesian closed setting of synthetic differential geometry.
The line $R$ is a commutative $\mathbb Q$-algebra object satisfying the
Kock–Lawvere axiom. Let $X$ and $Y$ be vector fields on $M$ and $N$. Write $X_d$ and
$Y_d$ for their transformations at a square-zero infinitesimal
$d\in D=\{r\in R\mid r^2=0\}$. Suppose internally that $X_d$ is invertible
for every $d\in D$.

In the category of objects equipped with a vector field and maps preserving the
fields, the exponential of $(N,Y)$ by $(M,X)$ has underlying function space
$N^M$. Its vector field $Z$ acts on a map $u:M\to N$ by

$$
Z_d(u)=Y_d\circ u\circ X_d^{-1}.
$$

Source: A. Kock and G. E. Reyes, [*Ordinary differential equations and their exponentials*](https://tildeweb.au.dk/au76680/kocre.pdf),
Central European Journal of Mathematics **4** (2006), §1, p. 66 (setting), §2, p. 67 (pointed actions), and §3, p. 75, the construction before Theorem 3.1.

## Depends on

- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Morphisms of synthetic vector fields](morphisms-of-vector-fields.md)

## Proof depends on

None.
