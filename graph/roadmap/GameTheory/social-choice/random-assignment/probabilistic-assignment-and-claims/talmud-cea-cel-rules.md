# Constrained equal awards, losses, and Talmud rules

The constrained equal awards rule equalizes awards subject to claims, the constrained equal losses rule equalizes losses, and the Talmud rule applies the first to half-claims when the estate is at most half the total claim and the second otherwise.

**Setting.** Fix a finite set $N$ of claimants and a claims problem $(c,E)$ with $c\in\mathbb{R}^N_{+}$ and $0\le E\le C$, where $C=\sum_{i\in N}c_i$.

**Definition (CEA).** The constrained equal awards rule is

$$
\mathrm{CEA}_i(c,E)=\min\{c_i,\lambda\},\qquad\text{where } \lambda\ge 0 \text{ solves } \sum_{j\in N}\min\{c_j,\lambda\}=E.
$$

**Definition (CEL).** The constrained equal losses rule is

$$
\mathrm{CEL}_i(c,E)=\max\{c_i-\lambda,0\},\qquad\text{where } \lambda\ge 0 \text{ solves } \sum_{j\in N}\max\{c_j-\lambda,0\}=E.
$$

**Definition (Talmud rule).** With $c/2=(c_i/2)_{i\in N}$,

$$
\mathrm{T}(c,E)=\begin{cases}\mathrm{CEA}(c/2,E) & \text{if } E\le C/2,\\ c/2+\mathrm{CEL}(c/2,E-C/2) & \text{if } E\ge C/2.\end{cases}
$$

This is the [Talmud allocation](../../../not-yet-classified/part-02/talmud-rule/talmud.md); above half the total claim that page writes the same awards as $c-\mathrm{CEA}(c/2,C-E)$.

**Well-definedness.**

- $\lambda\mapsto\sum_j\min\{c_j,\lambda\}$ is continuous and nondecreasing from $0$ to $C$, so a solution exists; the awards do not depend on the chosen solution, although $\lambda$ is not unique when $E=C$.
- $\lambda\mapsto\sum_j\max\{c_j-\lambda,0\}$ decreases continuously from $C$ to $0$; the awards are unique, and $\lambda$ is not unique only when $E=0$.
- Both branches of the Talmud rule give $c/2$ at $E=C/2$; CEA and CEL are dual, $\mathrm{CEL}(c,E)=c-\mathrm{CEA}(c,C-E)$, and the Talmud rule is self-dual.
- All three rules satisfy $0\le x_i\le c_i$ and $\sum_ix_i=E$, so they are division rules.

## Depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Proof depends on

- [Claims problem and division rule](claims-problem-and-rule.md)

## Sources

- R. J. Aumann, M. Maschler, Game theoretic analysis of a bankruptcy problem from the Talmud, Journal of Economic Theory 36 (1985), 195–213: [doi:10.1016/0022-0531(85)90102-4](https://doi.org/10.1016/0022-0531(85)90102-4).
