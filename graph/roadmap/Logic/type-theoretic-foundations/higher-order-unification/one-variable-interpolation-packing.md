# Packing an interpolation system into one function variable

Let $S$ be a nonempty finite set of interpolation equations over a finite ranked signature $\Sigma$ containing a constant $c$. List the distinct second-order variables as $F_1,\ldots,F_m$, with respective positive arities $r_1,\ldots,r_m$. For $1\le i\le m$, enumerate the equations headed by $F_i$ without repetition as $F_i(\mathbf{s}_{ij})\overset{?}{=}t_{ij}$, where $1\le j\le k_i$ and $k_i\ge 1$. Put $d=\max_{1\le i\le m}r_i$, and let $\mathbf{u}_{ij}$ be the length-$d$ tuple obtained from $\mathbf{s}_{ij}$ by appending $d-r_i$ copies of its last entry.

Choose a fresh $d$-ary second-order variable $G$ and a fresh $m$-ary function symbol $g\notin\Sigma$. The packed system $P(S)$ over $\Sigma\cup\{g\}$ contains the equation

$$
G(\mathbf{u}_{ij})\overset{?}{=}g(v_{ij1},\ldots,v_{ijm})
$$

for each $1\le i\le m$ and $1\le j\le k_i$. The entry $v_{iji}$ is $t_{ij}$, and every $v_{ijh}$ with $1\le h\le m$ and $h\ne i$ is a distinct fresh first-order variable. If no tuple $\mathbf{u}_{ij}$ has a function symbol at the root of every entry (counting constants as function symbols), also include $G(c,\ldots,c)\overset{?}{=}g(Y_1,\ldots,Y_m)$, with $d$ copies of $c$ and $m$ distinct fresh first-order variables $Y_h$ disjoint from the other variables.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Second-order interpolation equations](second-order-interpolation-equation.md)

## Proof depends on

None.

## Sources

- Jordi Levy and Margus Veanes, "On the Undecidability of Second-Order Unification", Information and Computation 159(1–2):125–150 (2000), doi:10.1006/inco.2000.2877, authors’ copy, Section 5, p. 15, construction preceding Theorem 9.
