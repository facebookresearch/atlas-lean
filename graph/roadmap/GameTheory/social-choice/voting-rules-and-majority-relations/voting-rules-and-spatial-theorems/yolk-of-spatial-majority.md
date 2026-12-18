# Yolk of a spatial majority game

The yolk of a finite configuration of ideal points in Euclidean space is a smallest closed ball meeting every median hyperplane; its radius measures how far the configuration is from admitting a majority core.

**Setting.** Fix integers $n\ge 1$ and $d\ge 1$ and ideal points $x_1,\dots,x_n\in\mathbb{R}^d$ (repetitions allowed). For a unit vector $u\in\mathbb{R}^d$ and $t\in\mathbb{R}$ write $H_{u,t}=\{y:\langle u,y\rangle=t\}$.

**Definition (median hyperplane).** The hyperplane $H_{u,t}$ is a median hyperplane if each of its two closed half-spaces contains at least half of the ideal points, counted with multiplicity:

$$
\#\{i:\langle u,x_i\rangle\ge t\}\ge \tfrac{n}{2},\qquad \#\{i:\langle u,x_i\rangle\le t\}\ge \tfrac{n}{2}.
$$

**Definition (yolk).** The yolk radius is

$$
r=\min_{c\in\mathbb{R}^d}\ \sup\{|\langle u,c\rangle-t| : H_{u,t}\text{ is a median hyperplane}\},
$$

and any closed ball $\bar B(c,r)$ attaining the minimum is a yolk, with yolk center $c$.

**Conventions.** For each direction $u$ the admissible $t$ form a nonempty compact interval, and every median hyperplane meets the convex hull of the ideal points, so the supremum is finite, continuous in $c$, and coercive; hence the minimum exists. The case $r=0$ occurs exactly when all median hyperplanes pass through one point. Distances are Euclidean, matching voters with Euclidean (circular) preferences.

## Depends on

None.

## Proof depends on

None.

## Sources

- McKelvey, R. D. (1986). Covering, dominance, and institution-free properties of social choice. American Journal of Political Science 30, 283-314 (original source of the yolk bound; no verified link available).
- Background record on spatial majority rule over compact convex sets: [Consistent Majority Rules over Compact Sets of Alternatives (Greenberg, Econometrica 1979)](https://doi.org/10.2307/1910410).
