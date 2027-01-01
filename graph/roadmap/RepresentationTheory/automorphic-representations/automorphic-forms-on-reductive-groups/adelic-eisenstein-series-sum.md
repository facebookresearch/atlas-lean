# Defining sum of an adelic Eisenstein series over the rationals

Let $G$ be a connected reductive group over $\mathbb Q$, with adele ring $\mathbb A=\mathbb R\times\mathbb A_f$, where $\mathbb A_f$ is the ring of finite adeles of $\mathbb Q$. Fix a minimal rational parabolic $P_0$ and a maximal compact subgroup $K\subset G(\mathbb A)$ with $G(\mathbb A)=P_0(\mathbb A)K$. Let $P=M_PN_P$ be a rational parabolic containing $P_0$, with unipotent radical $N_P$ and Levi factor $M_P$ containing a fixed Levi factor of $P_0$. Write $X$ for the group of algebraic characters of $M_P$ defined over $\mathbb Q$. Set $\mathfrak a_P=\operatorname{Hom}_{\mathbb Z}(X,\mathbb R)$, $\mathfrak a_P^*=\operatorname{Hom}_{\mathbb R}(\mathfrak a_P,\mathbb R)$ and $\mathfrak a_{P,\mathbb C}^*=\operatorname{Hom}_{\mathbb R}(\mathfrak a_P,\mathbb C)$. Define the height by $H_P(nmu)(\chi)=\log|\chi(m)|_{\mathbb A}$ for $n\in N_P(\mathbb A)$, $m\in M_P(\mathbb A)$, $u\in K$ and $\chi\in X$, using the product of normalized local absolute values. Put $M_P(\mathbb A)^1=\ker(H_P|_{M_P(\mathbb A)})$. Let $2\rho_P\in\mathfrak a_P^*$ correspond to the character $m\mapsto\det(\operatorname{Ad}(m)|_{\operatorname{Lie}N_P})$, where $\operatorname{Ad}$ is induced by conjugation. Let $A_P$ be the maximal $\mathbb Q$-split torus in the center of $M_P$, and view the real identity component $A_P(\mathbb R)^0$ inside $G(\mathbb A)$ via $a\mapsto(a,1)$.

Let $\mathcal H_P$ be the Hilbert space of square-integrable classes on $(N_P(\mathbb A)M_P(\mathbb Q)A_P(\mathbb R)^0)\backslash G(\mathbb A)$ whose slices $m\mapsto\varphi(mx)$, for Haar-almost every $x\in G(\mathbb A)$ and $m\in M_P(\mathbb A)^1$, lie in the discrete part of $L^2(M_P(\mathbb Q)\backslash M_P(\mathbb A)^1)$. Here the discrete part is the closed span of the irreducible closed subrepresentations under right translation by $M_P(\mathbb A)^1$. The squared norm is required to be finite:

$$
\int_K\int_{M_P(\mathbb Q)\backslash M_P(\mathbb A)^1}|\varphi(mu)|^2\,dm\,du<\infty,
$$

with quotient Haar measure $dm$ and Haar probability measure $du$ on $K$. Use the normalized action $(I_P(0,y)\varphi)(x)=\exp(\rho_P(H_P(xy)-H_P(x)))\varphi(xy)$ for $x,y\in G(\mathbb A)$. Take a pointwise-defined function $\varphi$ on $G(\mathbb A)$, left invariant under $N_P(\mathbb A)M_P(\mathbb Q)A_P(\mathbb R)^0$, smooth in the $G(\mathbb R)$ variable and locally constant in the $G(\mathbb A_f)$ variable. Require that its right $K$-translates span a finite-dimensional space and that its class in $\mathcal H_P$ belongs to a finite sum of irreducible closed subrepresentations for $I_P(0,\cdot)$.

For $x\in G(\mathbb A)$ and $\lambda\in\mathfrak a_{P,\mathbb C}^*$ for which the sum converges absolutely, define

$$
E_P(x,\varphi,\lambda)=\sum_{\delta\in P(\mathbb Q)\backslash G(\mathbb Q)}\varphi(\delta x)\exp\bigl((\lambda+\rho_P)(H_P(\delta x))\bigr).
$$

## Depends on

- [Parabolic subgroups and the rational Bruhat decomposition of reductive groups](../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md)
- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md)

## Proof depends on

None.

## Sources

- J. Arthur, “An Introduction to the Trace Formula,” in Harmonic Analysis, the Trace Formula, and Shimura Varieties, Clay Mathematics Proceedings 4, American Mathematical Society, 2005, pp. 1–263, https://www.claymath.org/library/proceedings/cmip04c.pdf, §4, p. 24 (adelic setup), and §7, (7.1) (defining sum).
