# Mourrat–Weber a priori theory for dynamic 3D $\Phi^4_3$

Mourrat and Weber's Theorems 2.1 and 1.1 give local existence and unit-time estimates for the paracontrolled system identified in their equations (1.22)–(1.23).

Fix $m\in\mathbb R$ and a sufficiently small regularity loss $\varepsilon>0$; this $\varepsilon$ is denoted $\kappa$ on the linked local and global pages. Let

$$
\mathcal D=(Z,V,Y,R_{31},R_{32},R_{22})
$$

be six distributions with the regularities from Mourrat and Weber's Table 1,

$$
\begin{array}{c|cccccc}
\tau & Z & V & Y & R_{31} & R_{32} & R_{22}\\
\hline
\alpha_\tau & -\frac12-\varepsilon & -1-\varepsilon & \frac12-\varepsilon & -\varepsilon & -\frac12-\varepsilon & -\varepsilon.
\end{array}
$$

For $K\ge1$, assume

$$
\tau\in C\bigl([0,1],B^{\alpha_\tau}_{\infty,\infty}\bigr),
\qquad
\sup_{0\le t\le1}\|\tau(t)\|_{B^{\alpha_\tau}_{\infty,\infty}}\le K
$$

for every $\tau\in\mathcal D$, and assume the additional time-regularity bound

$$
\sup_{0\le s<t\le1}
\frac{\|Y(t)-Y(s)\|_{B^{1/4-\varepsilon}_{\infty,\infty}}}{|t-s|^{1/8}}
\le K.
$$

**Setting.** Write $\mathring B^{-3/5}_{\infty,\infty}$ for the closure of the smooth functions in the norm of $B^{-3/5}_{\infty,\infty}$ (the little Besov space). It is a proper closed subspace of the space of all distributions of finite norm, and continuity in this norm at time zero is only possible for initial values in it. The unknowns are a pair $(v,w)$ with initial values $(v_0,w_0)$. The source system (1.22)–(1.23) is driven by the diagrams $\mathcal D$ and the mass $m$ and contains a damping parameter $c\ge0$, appearing as $-cv$ in the equation for $v$ and $+cv$ in the equation for $w$.

Mourrat and Weber interpret that system in the mild form (2.1)–(2.2). Their solution class $\mathfrak X_T$, defined by the time-weighted norms immediately before Theorem 2.1, contains pairs $(v,w)$ that are continuous into $\mathring B^{-3/5}_{\infty,\infty}$ at time zero and gain the spatial and temporal regularity specified there for positive times.

**Local theorem (Mourrat–Weber, Theorem 2.1).** For every $(v_0,w_0)\in\mathring B^{-3/5}_{\infty,\infty}\times\mathring B^{-3/5}_{\infty,\infty}$, the source system has a unique maximal solution on $[0,T^*)$ for some $T^*\in(0,1]$. Either $T^*=1$ and the solution lies in $\mathfrak X_1$, or its $B^{-3/5}_{\infty,\infty}$ norm blows up as $t\uparrow T^*$.

**Global existence and a priori bound (Mourrat–Weber, Theorem 1.1).** For every real $p\ge24$ and sufficiently small $\varepsilon>0$, there is a constant $c_0<\infty$ depending only on $p$, and there are constants $C,q<\infty$ that may depend on $p$, $\varepsilon$, and the fixed mass $m$, such that the following holds. Choose the damping parameter in the source system as

$$
c=c_0K^{30p}.
$$

If $v_0=0$ and $w_0\in\mathring B^{-3/5}_{\infty,\infty}$, then the maximal solution from Theorem 2.1 has $T^*=1$. For every $0<t\le1$,

$$
\|v(t)\|_{B^{-3\varepsilon}_{2p,\infty}}\le CK^q,
\qquad
\|w(t)\|_{L^{3p-2}}\le \frac{CK^q}{\sqrt t}.
$$

The constants are independent of $w_0$. Theorem 6.1's cubic energy estimate assumes $p$ even; Theorem 1.1 holds for every real $p\ge24$ (see Expansion item 7).

The diagram hypotheses above are deterministic. After Theorem 1.1, Mourrat and Weber obtain the stochastic input used for the global iteration by adding a massive term to the linear diagram equation and invoking the unit-interval moment bounds (1.25)–(1.26).

This node records the deterministic theorem-level interface of Theorems 2.1 and 1.1. The exact diagram construction, commutator, coupled system, compatibility with the renormalized equation, and intermediate estimates remain the work of its expansion.

## Depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p,q}$](littlewood-paley-decomposition-and-besov-spaces.md)

## Proof depends on

- [Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation](paracontrolled-local-well-posedness-of-3d-phi4.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)
- [Gubinelli–Imkeller–Perkowski commutator lemma for paraproducts](gip-commutator-lemma-for-resonant-products.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Weakly singular convolution Gronwall lemma](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/weakly-singular-convolution-gronwall-lemma.md)
- [Superlinear integral decay comparison](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/superlinear-integral-decay-comparison.md)

## Expansion

Decompose the Mourrat–Weber a priori theory into precise pages for:

1. the six diagrams of Table 1, their regularities, their renormalized approximations, and the spatial and temporal bounds in Theorem 1.1;
2. the exact decomposition of the solution, the commutators (1.14)–(1.16), the coupled system (1.22)–(1.23), its mild formulation (2.1)–(2.2), and the compatibility among these formulas;
3. Theorem 2.1's maximal local solution and the time-weighted space $\mathfrak X_T$;
4. Theorem 3.1's damped a priori estimates on $v$;
5. Theorem 4.1's time-increment estimate on $w$;
6. Theorem 5.1 and Corollary 5.2's higher-Besov regularity estimates on $w$;
7. Theorem 6.1's cubic energy estimate for even $p\ge24$ and the passage to Theorem 1.1's full range $p\in[24,\infty)$;
8. Lemma 7.2 and Theorem 7.1's initial-data-independent estimate on $[0,T^*)$; and
9. the massive stochastic diagrams and the uniform moment bounds (1.25)–(1.26) used in the iteration yielding (1.27).

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, Theorems 1.1 and 2.1, Table 1, equations (1.14)–(1.27) and (2.1)–(2.2), Theorems 3.1, 4.1, 5.1, 6.1, and 7.1, Corollary 5.2, and Lemma 7.2, [Springer](https://doi.org/10.1007/s00220-017-2997-4).
