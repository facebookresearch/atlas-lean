# Gaussian division strictly reduces the norm

Let $\mathbb Z[i]=\{a+bi:a,b\in\mathbb Z\}$ with $i^2=-1$. For $x,y\in\mathbb Z[i]$ with $y\ne0$, choose the Gaussian quotient by rounding the real and imaginary coordinates of $x/y$ and let $r$ be the resulting remainder. Then $N(r)<N(y)$, where $N(a+bi)=a^2+b^2$.

## Idea

Rounding puts the error in a unit square centred at the origin. Even its corners have squared distance only one half, leaving room for a strict inequality after rescaling.

## Statements

- [The Euclidean remainder bound in the Gaussian integers](the-euclidean-remainder-bound-in-the-gaussian-in.md) — `GaussianInt.norm_mod_lt`.
