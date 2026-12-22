# Lazard projection and McCallum–Parusiński–Paunescu validity theorem

Lazard's projection operator shrinks Collins's projection set to leading and nonzero trailing (constant-in-$x_n$) coefficients, discriminants, and pairwise resultants for an irreducible basis in $\mathbb{Z}[x_1, \dots, x_n]$, and McCallum, Parusiński, and Paunescu proved its unconditional validity for CAD via full $n$-coordinate valuation invariance.

Let $n \ge 2$ and let $P \subset \mathbb{Z}[x_1, \dots, x_n]$ be a finite *irreducible basis* of pairwise relatively prime irreducible polynomials of positive degree in $x_n$.

Define *Lazard's projection set* $\mathrm{Proj}_L(P) \subset \mathbb{Z}[x_1, \dots, x_{n-1}]$ (McCallum–Parusiński–Paunescu 2019, Definition 2.1) to consist of:

- the leading coefficient $\mathrm{ldcf}(f)$ and the trailing coefficient $\mathrm{trcf}(f)$ (the coefficient independent of $x_n$) of every $f \in P$;
- the discriminant $\mathrm{disc}_{x_n}(f)$ of every $f \in P$; and
- the resultant $\mathrm{res}_{x_n}(f, g)$ of every pair of distinct $f, g \in P$.

Note that among irreducible elements of $P$, the trailing coefficient vanishes identically only for $\pm x_n \in P$; because the Lazard valuation is defined only for nonzero polynomials, Section 5.3 separates the factor $x_n$ when forming the product $f$ of elements with nonzero trailing coefficient and then handles $f^* = x_n f$ via the second conclusion of Theorem 5.1.

For a nonzero polynomial $f \in \mathbb{R}[x_1, \dots, x_n]$ and a full point $\alpha = (\alpha_1, \dots, \alpha_n) \in \mathbb{R}^n$, the *(full) Lazard valuation* $v_\alpha(f) = (v_1, \dots, v_n) \in \mathbb{N}^n$ (Definition 2.4) is the lexicographically least multi-index in $\mathbb{N}^n$ with a nonzero term $c \prod_{i=1}^n (x_i - \alpha_i)^{v_i}$ in the Taylor expansion of $f$ about $\alpha$; $f$ is *valuation-invariant* on a subset $U \subseteq \mathbb{R}^n$ if $v_\alpha(f)$ is constant across all $\alpha \in U$. For a base point $a = (\alpha_1, \dots, \alpha_{n-1}) \in \mathbb{R}^{n-1}$, the first $n - 1$ coordinates $(v_1, \dots, v_{n-1}) \in \mathbb{N}^{n-1}$ form the *Lazard valuation of $f$ on $a$* (Definition 2.6 and Remarks 2.8–2.9), and the corresponding nonzero univariate coefficient polynomial $f_a(x_n) \in \mathbb{R}[x_n]$ is the *Lazard evaluation* of $f$ at $a$.

**Theorem (Lazard; McCallum–Parusiński–Paunescu, Definition 2.10, Proposition 2.11, Theorem 5.1, and Section 5.3).** Let $S \subseteq \mathbb{R}^{n-1}$ be a connected analytic submanifold on which every nonzero element of $\mathrm{Proj}_L(P)$ is valuation-invariant (in $\mathbb{R}^{n-1}$). Then every $f \in P$ is *Lazard delineable* on $S$ (Definition 2.10):

1. the $(n-1)$-coordinate Lazard valuation of $f$ on $a$ is constant for all $a \in S$;
2. there exist finitely many continuous functions $\theta_1 < \dots < \theta_k : S \to \mathbb{R}$ ($k \ge 0$) whose graphs (*Lazard sections*) give the real roots of $f_a(x_n)$ for every $a \in S$; and
3. when $k > 0$, there exist constant positive integer multiplicities $m_1, \dots, m_k$ such that $m_i$ is the multiplicity of $\theta_i(a)$ as a root of $f_a(x_n)$ for every $a \in S$.

Moreover, any two Lazard sections of elements of $P$ over $S$ either coincide or are disjoint (Lazard's main claim, Section 2, derived in Section 5.3 from Theorem 5.1 applied to the product $f$ or $f^* = x_n f$). By Proposition 2.11, every $f \in P$ is therefore valuation-invariant (in the full $n$-coordinate sense: $(v_1, \dots, v_{n-1}, 0)$ on each Lazard sector and $(v_1, \dots, v_{n-1}, m_i)$ on each Lazard section) and sign-invariant on every lifted section and sector over $S$. Iterating Lazard projection and lifting constructs a valid $P$-sign-invariant CAD of $\mathbb{R}^n$ in every dimension without McCallum's well-orientedness restriction.

## Depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)
- [Collins's CAD algorithm and quantifier elimination for real closed fields](collins-cad-existence-and-quantifier-elimination.md)

## Proof depends on

- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)

## Sources

- S. McCallum, A. Parusiński, and L. Paunescu, "Validity proof of Lazard's method for CAD construction", *Journal of Symbolic Computation* 92:52–69, 2019, [doi:10.1016/j.jsc.2017.12.002](https://doi.org/10.1016/j.jsc.2017.12.002), open copy [https://arxiv.org/abs/1607.00264v2](https://arxiv.org/abs/1607.00264v2) (Definition 2.1: Lazard projection on an irreducible basis in $\mathbb{Z}[x_1, \dots, x_n]$; Definitions 2.4, 2.6, 2.10, Remarks 2.8–2.9, and Proposition 2.11: $n$-coordinate vs. $(n-1)$-coordinate Lazard valuation, Lazard evaluation, constant root multiplicities, and lifted valuation invariance; Theorem 5.1 and Section 5.3: handling of $\pm x_n$ and complete validity proof).
- D. Lazard, "An improved projection for cylindrical algebraic decomposition", in *Algebraic Geometry and Its Applications*, Springer, 1994, pp. 467–476, [doi:10.1007/978-1-4612-2628-4_29](https://doi.org/10.1007/978-1-4612-2628-4_29) (original Lazard projection operator).
