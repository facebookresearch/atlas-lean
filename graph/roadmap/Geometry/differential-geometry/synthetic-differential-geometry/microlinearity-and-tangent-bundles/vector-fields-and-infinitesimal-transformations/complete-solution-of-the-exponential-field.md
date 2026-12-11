# A complete solution for the exponential vector field

Work internally in the cartesian closed setting of synthetic differential geometry.
The line $R$ is a commutative $\mathbb Q$-algebra object satisfying the
Kock–Lawvere axiom. Let $D$ be its square-zero infinitesimals. Let $I\subseteq R$ contain $0$ and satisfy $t+d\in I$ for
all $t\in I$ and $d\in D$. Write $X_d$ for the infinitesimal transformation
of a vector field $X$ on $M$. A complete solution on $I$ is a map
$F:I\times M\to M$ whose time slices $F_t=F(t,-)$ satisfy

$$
F_d=X_d,\qquad F_{t+d}=X_d\circ F_t\qquad(t\in I,\ d\in D).
$$

Let $F$ and $G$ be complete solutions on $I$ for $X$ on $M$ and $Y$ on $N$,
respectively. If every $F_t$ is invertible, the exponential vector field on
$N^M$ has a complete solution $H:I\times N^M\to N^M$ given by

$$
H_t(u)=G_t\circ u\circ F_t^{-1}\qquad(t\in I,\ u:M\to N).
$$

Source: A. Kock and G. E. Reyes, [*Ordinary differential equations and their exponentials*](https://tildeweb.au.dk/au76680/kocre.pdf),
Central European Journal of Mathematics **4** (2006), §1, p. 66 (setting), §2, pp. 67–68 (time domain and complete solutions), and §3, Theorem 3.1, pp. 75–76.

## Depends on

- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Exponential of two synthetic vector fields](exponential-vector-field.md)

## Proof depends on

None.
