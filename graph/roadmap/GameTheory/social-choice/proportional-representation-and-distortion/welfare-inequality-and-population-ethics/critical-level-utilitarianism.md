# Critical-level utilitarianism characterization

An ordering of populations of varying size that is Paretian, anonymous and continuous within each size, admits critical levels, and ignores the unaffected past is a critical-level generalized utilitarian principle.

**Setting.** Utilities are normalized so that $0$ is a neutral life, and $\Omega=\bigcup_{n\ge 1}\mathbb{R}^n$. Let $\succeq$ be a complete preorder on $\Omega$ such that:

- for each $n$, its restriction to $\mathbb{R}^n$ is continuous, anonymous and satisfies strong Pareto;
- existence of critical levels: for every $u\in\Omega$ there is $c\in\mathbb{R}$ with $(u,c)\sim u$, where $(u,c)$ appends one person at level $c$;
- independence of the existence of the dead: for all $u,v,w\in\Omega$,

    $$
    (w,u)\succeq(w,v)\iff u\succeq v .
    $$

**Theorem (Blackorby, Bossert and Donaldson 1995).** There are a constant $c\in\mathbb{R}$ and a continuous strictly increasing $g:\mathbb{R}\to\mathbb{R}$ such that for $u\in\mathbb{R}^n$ and $v\in\mathbb{R}^m$,

$$
u\succeq v\iff \sum_{i=1}^n\big(g(u_i)-g(c)\big)\ \ge\ \sum_{j=1}^m\big(g(v_j)-g(c)\big).
$$

**Conventions.** The critical level $c$ is the same for all populations. If, in addition, each fixed-size restriction is invariant under common positive affine transformations of utilities, then $g$ may be taken affine and the principle is critical-level utilitarian.

## Depends on

- [Critical-level utilitarian ordering](critical-level-utilitarian-order.md)

## Proof depends on

- [Critical-level utilitarian ordering](critical-level-utilitarian-order.md)

## Expansion

- Apply independence of the dead within a fixed population size to obtain separability, and with continuity, anonymity and Pareto deduce an additive representation $\sum_i g(u_i)$ for each size.
- Use independence across sizes to show the critical level of every population is one constant $c$.
- Glue the fixed-size representations through critical levels to obtain the variable-population formula.

## Sources

- Blackorby, C., Bossert, W., Donaldson, D. (1995). [Intertemporal Population Ethics: Critical-Level Utilitarian Principles](https://doi.org/10.2307/2171771). Econometrica 63, 1303.
