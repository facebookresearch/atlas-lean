# List normal form for the encoding equation

Let $\Sigma$ be a finite signature with at least one constant, let $m\ge 0$, and let $l_i,r_i$ for $1\le i\le m$, together with $s,t$, be first-order terms over $\Sigma$. Add a fresh binary symbol $f$ and a fresh constant $c$. Let $F$ be a second-order variable of arity $m+1$ and let $\theta$ be a substitution over the expanded signature that assigns $F$ and whose images have no free variables. Assume $l_i\theta$ for $1\le i\le m$ and $t\theta$ are ground terms over $\Sigma$. Write $\vec l\theta=(l_1\theta,\ldots,l_m\theta)$ and $\vec r\theta=(r_1\theta,\ldots,r_m\theta)$. Then $\theta$ unifies

$$F(l_1,\ldots,l_m,f(t,c))\overset{?}{=}f(s,F(r_1,\ldots,r_m,c))$$

if and only if there are an integer $k\ge 0$ and terms $B_1,\ldots,B_k$ built only from $\Sigma$ and the first $m$ distinct formal arguments $z_1,\ldots,z_m$ such that the body of $F\theta$ is the right-nested $f$-chain with entries $B_1,\ldots,B_k$ and tail $z_{m+1}$. For $k=0$ the body is just the last argument $z_{m+1}$ and the required equality is $s\theta=t\theta$. For $k>0$ the required equalities are

$$s\theta=B_1(\vec l\theta),\qquad B_i(\vec r\theta)=B_{i+1}(\vec l\theta)\quad(1\le i<k),\qquad B_k(\vec r\theta)=t\theta.$$

Here $B_i(\vec u)$ means simultaneous replacement of each formal argument $z_j$ by the corresponding entry $u_j$ of the $m$-tuple, for $1\le j\le m$.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)

## Proof depends on

None.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", Information and Computation 159(1–2):125–150 (2000), doi:10.1006/inco.2000.2877, Section 3, Lemma 1 and its proof.
