# Extending a substitution to the list equation

Let $\Sigma$ be a finite signature with at least one constant, let $m\ge 0$, and let $R=\{l_i\to r_i:1\le i\le m\}$ be a finite set of first-order rules over $\Sigma$. Let $s,t$ be first-order terms over $\Sigma$, let $f$ be a fresh binary symbol and $c$ a fresh constant, and let $F$ be a second-order variable of arity $m+1$. Suppose $\theta$ is a substitution over the expanded signature whose images have no free variables, which does not assign $F$, and for which every $l_i\theta$, every $r_i\theta$, and $t\theta$ are ground over $\Sigma$. Then $\theta$ extends by an assignment to $F$ with no free variables to a unifier of

$$F(l_1,\ldots,l_m,f(t,c))\overset{?}{=}f(s,F(r_1,\ldots,r_m,c))$$

if and only if $s\theta$ is ground over $\Sigma$ and $s\theta\to^*_{R\theta}t\theta$. Here $R\theta=\{l_i\theta\to r_i\theta:1\le i\le m\}$, and $\to^*_{R\theta}$ permits zero or more replacements of a single subterm occurrence by the right-hand side of a matching ground rule.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

- [List form of unifiers of the reachability equation](rewrite-equation-unifier-normal-form.md)

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", Information and Computation 159(1–2):125–150 (2000), doi:10.1006/inco.2000.2877, Section 3, Lemma 2 and its proof.
