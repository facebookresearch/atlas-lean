# Quadrant tilings with a first-column target

Let $T$ be a finite set of tiles with allowed horizontal and vertical pairs $H,V\subseteq T^2$. Fix $I,J,F\subseteq T$. A tiling is a map $x:\mathbb N^2\to T$, with both indices starting at zero, satisfying

$$
(x(i,n),x(i+1,n))\in H,\qquad (x(i,n),x(i,n+1))\in V.
$$

Require $x(0,0)\in I$ and $x(i,0)\in J$ for every $i>0$. The tiling **hits the target** if $x(0,n)\in F$ for some $n\ge 0$.

Call the tiling **eventually periodic in both directions** if there are $k,l\ge 0$ and $p,q>0$ such that $x(i+p,n)=x(i,n)$ whenever $i\ge k$, and $x(i,n+q)=x(i,n)$ whenever $n\ge l$. The bounds and periods are uniform in the other coordinate.

## Depends on

- [Tiling systems and tilings with an initial condition](../../../modal-logic/description-logics/standpoint-alcoif-with-a-rigid-role/tilings-with-an-initial-condition.md)

## Proof depends on

None.

## Sources

The bottom-row restrictions, target and periodicity convention are defined here.
