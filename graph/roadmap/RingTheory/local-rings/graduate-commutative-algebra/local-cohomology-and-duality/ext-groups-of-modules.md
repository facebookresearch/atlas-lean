# Ext groups of modules

Let $R$ be a ring and let $M$ and $N$ be $R$-modules. Fix a free resolution
$F_\bullet$ of $M$. For every integer $i \geq 0$, define
$\operatorname{Ext}^i_R(M,N)$ to be the $i$th cohomology group of the
cohomological complex

$$
\operatorname{Hom}_R(F_\bullet,N):
\operatorname{Hom}_R(F_0,N)\longrightarrow
\operatorname{Hom}_R(F_1,N)\longrightarrow
\operatorname{Hom}_R(F_2,N)\longrightarrow\cdots.
$$

For every integer $i < 0$, set $\operatorname{Ext}^i_R(M,N)=0$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.71 (Ext groups), definition of $\operatorname{Ext}^i_R(M,N)$.
