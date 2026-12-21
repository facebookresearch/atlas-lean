# Khovanskii systems and exponential algebraic closure

**Exponential rings, domains, and fields.** An *exponential ring* (*$E$-ring*) is a commutative unital ring $R$ equipped with a group homomorphism $\exp_R : (R, +) \to (R^\times, \cdot)$ from its additive group to its multiplicative group of units. An *$E$-field* is an $E$-ring that is a field of characteristic $0$, and an *$E$-domain* is an integral domain $E$-ring that is a $\mathbb{Q}$-algebra. For any $E$-ring $R$ and set of indeterminates $X$, the free $E$-ring extension of $R$ on $X$ is denoted $R[X]^E$ (the ring of iterated exponential polynomials over $R$ in $X$, equipped with formal partial derivatives $\partial/\partial X_j$ determined by the polynomial differentiation rules and the chain rule $\partial(\exp(g))/\partial X_j = \exp(g)\,\partial g/\partial X_j$). In an ordered exponential field $(K, E)$, a subring $A \subseteq K$ closed under $E$ is called an *$E$-ring* in $(K, E)$, and the smallest such subring is denoted $\mathbb{Z}^E$.

**Khovanskii systems and exponential algebraic closure (free $E$-ring convention for total $E$-domains).** Let $R$ be a (total) $E$-domain and let $B$ be an $E$-subring of $R$. For an integer $n \ge 1$, a *Khovanskii system* over $B$ in $n$ variables consists of $f_1, \dots, f_n \in B[X_1, \dots, X_n]^E$ specifying the $n$ equations $f_1(\bar{x}) = \dots = f_n(\bar{x}) = 0$ together with the Jacobian nonvanishing inequation

$$
\det\begin{pmatrix}
\frac{\partial f_1}{\partial X_1} & \cdots & \frac{\partial f_1}{\partial X_n} \\
\vdots & \ddots & \vdots \\
\frac{\partial f_n}{\partial X_1} & \cdots & \frac{\partial f_n}{\partial X_n}
\end{pmatrix}(x_1, \dots, x_n) \ne 0.
$$

For any subset $C \subseteq R$, let $\widehat{C} \subseteq R$ be the smallest $E$-subring of $R$ containing $C$. An element $a \in R$ lies in the *exponential algebraic closure* $\operatorname{ecl}^R(C)$ (and is called *exponentially algebraic* over $C$ in $R$) if there exist $n \ge 1$, a tuple $(a_1, \dots, a_n) \in R^n$ with $a_1 = a$, and $f_1, \dots, f_n \in \widehat{C}[X_1, \dots, X_n]^E$ such that $(a_1, \dots, a_n)$ solves the resulting Khovanskii system. Elements of $R \setminus \operatorname{ecl}^R(C)$ are *exponentially transcendental* over $C$ in $R$.

**Depth-$1$ Khovanskii systems in o-minimal $\mathrm{EXP}$-fields.** In an o-minimal $\mathrm{EXP}$-field $(K, E)$, let $A \subseteq K$ be an $E$-ring and let $n \ge 1$. A *Khovanskii system* $S(\bar{x})$ of $f_1, \dots, f_n \in A[x_1, \dots, x_n]_E$ (depth-$1$ exponential polynomials) over $A$ is the system $f_1(\bar{x}) = \dots = f_n(\bar{x}) = 0$ together with $|J_{f_1, \dots, f_n}(\bar{x})| \ne 0$, where $J_{f_1, \dots, f_n}(\bar{x}) = (\partial f_i / \partial x_j(\bar{x}))_{1 \le i,j \le n}$. For a subset $B \subseteq K$ with smallest containing $E$-ring $A \subseteq K$, the *exponential algebraic closure* $\operatorname{CL}_K^E(B)$ is the set of all $a_1 \in K$ for which there exist $n \ge 1$, a depth-$1$ Khovanskii system $S(x_1, \dots, x_n)$ over $A$, and $a_2, \dots, a_n \in K$ such that $(a_1, \dots, a_n)$ solves $S(\bar{x})$.

**Exponential derivations and derivation closure.** Let $R$ be an $E$-ring (or a partial $E$-ring with exponential domain $A(R) \subseteq R$) and let $M$ be an $R$-module. An *exponential derivation* (*$E$-derivation*) from $R$ to $M$ is a derivation $\partial : R \to M$ (additive and satisfying the Leibniz rule $\partial(ab) = a\,\partial b + b\,\partial a$) such that $\partial(\exp_R(a)) = \exp_R(a)\,\partial a$ for every $a \in R$ (or every $a \in A(R)$ in the partial case). For $C \subseteq R$, write $\operatorname{EDer}(R/C)$ for the $R$-module of $E$-derivations $\partial : R \to R$ vanishing on $C$. The *derivation closure* of $C$ in $R$ is

$$
\operatorname{cl}^R(C) = \bigl\{a \in R \;\big|\; \forall \partial \in \operatorname{EDer}(R/C),\; \partial a = 0\bigr\}.
$$

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)

## Proof depends on

None.

## Remarks

In both conventions, $n \ge 1$ is a positive integer (there is no empty Khovanskii system). This page restricts Khovanskii systems and $\operatorname{ecl}^R$ to total $E$-domains so that the generated unital $E$-subring $\widehat{C}$ and the free $E$-ring $\widehat{C}[X_1, \dots, X_n]^E$ are unconditionally defined for every parameter set $C \subseteq R$. Kirby (`arXiv:0810.4285v2`, §2, Definition 2.2, p. 3, and §3, Definition 3.2, p. 4) also defines two-sorted *partial $E$-domains* $(R, A(R); +_R, \cdot, +_A, (q\cdot)_{q \in \mathbb{Q}}, \alpha, \exp_R)$ where $\exp_R$ is defined on a $\mathbb{Q}$-vector subspace $A(R) \subseteq R$, and notes that the definition of $\operatorname{ecl}^R$ extends when exponential polynomial functions are applied only where defined. Krapp (2024, *Bull. Lond. Math. Soc.* 56(3), §3, footnote 1, p. 910) notes that Macintyre (1996 (not read; unverified)) and Kirby (2010) use free $E$-rings allowing iterated exponentiation, while depth-$1$ exponential polynomials suffice for the setting of o-minimal $\mathrm{EXP}$-fields, citing Servi (2008, Proposition 4.5.4 (not read; unverified)). Krapp (2019, Doctoral Thesis, §4.5, Definition 4.78, p. 86) defines depth-$1$ Khovanskii systems over any nontrivial subring $A \subseteq K$ (not requiring $A$ to be closed under $\exp$) and writes $\operatorname{ecl}^K(A)$, whereas Krapp (2024, Definition 3.1, p. 910) takes the smallest $E$-ring $A$ containing $B$ (so $B = \emptyset$ gives $A = \mathbb{Z}^E$) and writes $\operatorname{CL}_K^E(B)$.

## Sources

- J. Kirby, "Exponential algebraicity in exponential fields", *Bulletin of the London Mathematical Society* 42(5) (2010), 879–890, doi:10.1112/blms/bdq044 (not read; unverified), read in arXiv:0810.4285v2 (10 November 2008, <https://arxiv.org/abs/0810.4285v2>), whose numbering and page numbers are used: §2, Definitions 2.1–2.2, pp. 2–3; §3, Definitions 3.1–3.2, pp. 3–4; §4, Definitions 4.1 and 4.3, pp. 4–5.
- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §3, Definition 3.1 and footnote 1, p. 910.
- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.5, Definition 4.78, p. 86.
