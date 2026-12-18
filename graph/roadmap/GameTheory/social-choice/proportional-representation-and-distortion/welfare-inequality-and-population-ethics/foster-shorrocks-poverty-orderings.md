# Foster-Shorrocks poverty orderings

Ranking distributions by a Foster-Greer-Thorbecke poverty index of order alpha for every poverty line up to a ceiling is the same as stochastic dominance of order alpha plus one over that income range.

**Setting.** Let $F$ be a distribution function on $[0,\infty)$. For an integer $\alpha\ge 0$ and a poverty line $z>0$, the FGT index is

$$
P_\alpha(F;z)=\int_{[0,z]}\left(\frac{z-y}{z}\right)^{\alpha}dF(y),
$$

with the convention $0^0=1$, so $P_0(F;z)=F(z)$ is the headcount ratio. Define $D_F^1=F$ and $D_F^{s+1}(z)=\int_0^z D_F^s(t)\,dt$ for $s\ge 1$.

**Theorem (Foster and Shorrocks 1988).** For every integer $\alpha\ge 0$ and every $z^*>0$,

$$
P_\alpha(F;z)\le P_\alpha(G;z)\ \ \forall z\in(0,z^*]\iff D_F^{\alpha+1}(z)\le D_G^{\alpha+1}(z)\ \ \forall z\in(0,z^*].
$$

Moreover the orderings are nested: dominance for $\alpha$ implies dominance for $\alpha+1$.

**Key identity.** Repeated integration gives $D_F^{\alpha+1}(z)=\frac{1}{\alpha!}\int_{[0,z]}(z-y)^{\alpha}\,dF(y)$, hence

$$
P_\alpha(F;z)=\frac{\alpha!}{z^{\alpha}}\,D_F^{\alpha+1}(z),
$$

and the factor $\alpha!/z^{\alpha}$ is positive for $z>0$. Nesting follows by integrating the dominance inequality for $D^{\alpha+1}$ over $[0,z]$.

**Conventions.** Incomes equal to the poverty line count in the headcount under this convention; for $\alpha\ge 1$ they contribute zero either way.

## Depends on

None.

## Proof depends on

None.

## Sources

- Foster, J. E., Shorrocks, A. F. (1988). [Poverty Orderings](https://doi.org/10.2307/1911846). Econometrica 56, 173.
