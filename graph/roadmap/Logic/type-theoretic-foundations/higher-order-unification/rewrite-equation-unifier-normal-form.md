# List form of unifiers of the reachability equation

Let $\Sigma$ be a finite signature containing a constant. Let $f$ be a binary symbol and $c$ a constant, neither in $\Sigma$, and let $\Sigma'$ be a finite ambient signature containing $\Sigma\cup\{f,c\}$. Let $m\ge 0$ and let $s,t,\ell_1,\ldots,\ell_m,r_1,\ldots,r_m$ be terms of base type over $\Sigma$ with variables allowed. Let $F$ be a function variable of arity $m+1$ that occurs in none of these terms. Let $\theta$ be an arity-preserving substitution defined at $F$ whose assigned terms are over $\Sigma'$ and contain no free variables. Assume that $t\theta$ and each $\ell_j\theta$ are ground terms over $\Sigma$. Write $\vec\ell=(\ell_1,\ldots,\ell_m)$ and $\vec r=(r_1,\ldots,r_m)$, and apply $\theta$ to tuples componentwise. Then $\theta$ solves

$$
F(\vec\ell,f(t,c))\overset{?}{=}f(s,F(\vec r,c))
$$

if and only if the following conditions hold. For some $k\ge 0$, there are terms $p_1,\ldots,p_k$ built from $\Sigma$ and the distinct base-type placeholders $z_1,\ldots,z_m$, with no other variables. For a further distinct base-type placeholder $y$, put $L_{k+1}=y$ and $L_i=f(p_i,L_{i+1})$ for $1\le i\le k$. The $\beta\eta$-normal form of $F\theta$ is $\lambda z_1\cdots z_m\,y.\,L_1$ up to $\alpha$-equivalence. If $k=0$, then $s\theta=t\theta$. If $k>0$, then

$$
s\theta=p_1(\vec\ell\theta),\qquad p_i(\vec r\theta)=p_{i+1}(\vec\ell\theta)\quad(1\le i<k),\qquad p_k(\vec r\theta)=t\theta.
$$

Here $p_i(\vec u)$ replaces each $z_j$ simultaneously by the $j$th entry of $\vec u$; a placeholder may occur any number of times, including zero.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)

## Proof depends on

None.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", Information and Computation 159(1–2):125–150 (2000), doi:10.1006/inco.2000.2877, Section 3, Lemma 1 (authors' copy, pp. 9–10).
