# Courrege's theorem on generators of Feller processes

Any linear operator on test functions that obeys the positive maximum principle is a Levy-type operator: a sum of killing, drift, diffusion and jump parts.

**Theorem (Courrège).** Let $d\ge1$ and let $A:C_c^\infty(\mathbb R^d)\to C(\mathbb R^d)$ be a linear operator satisfying the positive maximum principle: whenever $f\in C_c^\infty(\mathbb R^d)$ attains a nonnegative maximum at $x_0$, then $Af(x_0)\le0$. Then there exist, for every $x\in\mathbb R^d$, a number $c(x)\ge0$, a vector $b(x)\in\mathbb R^d$, a symmetric nonnegative definite matrix $Q(x)$ and a measure $N(x,dy)$ on $\mathbb R^d\setminus\{0\}$ with $\int\min(1,|y|^2)\,N(x,dy)<\infty$, all locally bounded in $x$, such that for all $f\in C_c^\infty(\mathbb R^d)$ and $x\in\mathbb R^d$,

$$Af(x)=-c(x)f(x)+b(x)\cdot\nabla f(x)+\tfrac12\operatorname{tr}\bigl(Q(x)D^2f(x)\bigr)+\int_{\mathbb R^d\setminus\{0\}}\bigl(f(x+y)-f(x)-y\cdot\nabla f(x)\mathbf 1_{\{|y|<1\}}\bigr)N(x,dy).$$

In particular this holds for the generator of a Feller semigroup on $C_0(\mathbb R^d)$ whose domain contains $C_c^\infty(\mathbb R^d)$.

## Expansion

Show that for fixed x the functional f -> Af(x) is a distribution of order at most two that is almost positive. Decompose such functionals by subtracting a second-order Taylor polynomial and representing the remainder by a positive measure off the origin. Read off the killing, drift, diffusion and jump coefficients and prove their local boundedness from continuity of A in the test-function topology. Verify that Feller generators satisfy the positive maximum principle.

## Depends on

- [Hille–Yosida generation of a contraction semigroup](../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)

## Proof depends on

- [Hille–Yosida generation of a contraction semigroup](../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/levy-khintchine-uniqueness-and-multivariate.md)

## Sources

- B. Bottcher, R. Schilling and J. Wang, Levy Matters III: Levy-Type Processes: Construction, Approximation and Sample Path Properties, Lecture Notes in Mathematics 2099, Springer (2013), Chapter 2, <https://doi.org/10.1007/978-3-319-02684-8>.
