# Velocity moments of a plasma species

At one position and time, the density counts particles, the first velocity moment transports them, and the centered second moment measures momentum carried by motion relative to the flow.

Fix a species with real mass parameter $m\in\mathbb R$ (physically $m > 0$) and charge $q\in\mathbb R$. Its velocity density is a measurable nonnegative real function $f$ on $\mathbb R^3$. All integrals are with respect to Lebesgue measure $d^3v$. Assume $f$ and $v\mapsto |v|^2 f(v)$ are integrable. Write $v_i$ for the Cartesian coordinates, $i\in\{1,2,3\}$. The number density and particle flux are

$$
n=\int f(v)\,d^3v,\qquad \Gamma_i=\int v_i f(v)\,d^3v.
$$

The charge and current densities of this species are $qn$ and $q\Gamma$; sum these over the species for the total sources. For $n>0$ define the bulk velocity $u_i=\Gamma_i/n$, the pressure tensor $P$ and the scalar pressure $p$ by

$$
P_{ij}=m\int (v_i-u_i)(v_j-u_j)f(v)\,d^3v,\qquad p=\tfrac13\sum_{i=1}^3 P_{ii}.
$$

There is no isotropy assumption: $p$ is the mean of the three diagonal entries, not a replacement for the matrix. At $n=0$, nonnegativity gives $f=0$ almost everywhere, so $\Gamma=0$ and both sources vanish. The bulk velocity is **undefined** in this case; no quotient or centered tensor at zero density is part of this definition.

## Expansion

All the component integrals are absolute integrals. For the first moments use $2|v_i|\leq 1+|v|^2$; for the second moments use $2|v_i v_j|\leq v_i^2+v_j^2$. Expanding a centered product adds only constant and first-moment terms. For instance $f(v)=(1+|v|)^{-5}$ in three dimensions has finite density but infinite second moment: in spherical coordinates its radial integrands at infinity scale as $r^{-3}$ for density and $r^{-1}$ for the second moment.

## Sources

- Richard Fitzpatrick, *Plasma Physics*, [Moments of Distribution Function](https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html), Eqs. (4.4)–(4.8) for the raw moments and sources; Eqs. (4.11)–(4.14) for the centered tensor and its trace. His bold lowercase pressure tensor is denoted by $P$ here.

The physical model takes positive species mass $m > 0$; the algebraic moment identities for arbitrary real $m$ are derived here.
