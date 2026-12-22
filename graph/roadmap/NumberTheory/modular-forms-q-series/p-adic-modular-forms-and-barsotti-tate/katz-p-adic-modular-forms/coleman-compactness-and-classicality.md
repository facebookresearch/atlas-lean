# Coleman's compactness and small-slope classicality theorem

On spaces of overconvergent $p$-adic modular forms of weight $k \ge 2$, the $U_p$-operator is completely continuous (compact), and every overconvergent $U_p$-eigenform of slope strictly smaller than $k - 1$ is a classical holomorphic modular form.

**Theorem (Katz, 1973; Coleman, 1996, Theorem 6.1 — Compactness and classicality).** Let $p$ be a prime, $N \ge 5$ an integer with $p \nmid N$, $K/\mathbb{Q}_p$ a complete valuation field with $v_p(p) = 1$, and $k \ge 2$ an integer.

1. (**Compactness and Fredholm spectrum**) For $0 < v < \frac{1}{p+1}$, the operator $U_p$ on the $K$-Banach space $M_k^{\dagger}(\Gamma_1(N), K; v)$ is completely continuous (a uniform limit of finite-rank operators), so it admits a well-defined entire Fredholm determinant $\det(1 - T U_p) \in K[[T]]$ whose nonzero eigenvalues have finite multiplicity and tend to $0$.
2. (**Coleman's small-slope classicality theorem**) If $f \in M_k^{\dagger}(\Gamma_1(N), K)$ is a nonzero overconvergent $p$-adic modular form of weight $k \ge 2$ and tame level $\Gamma_1(N)$ that is an eigenvector (or generalized eigenvector) for $U_p$ with eigenvalue $a_p \in K^\times$ satisfying the small-slope condition

$$
v_p(a_p) < k - 1,
$$

then $f$ is a **classical** holomorphic modular form of weight $k$ and level $\Gamma_1(N) \cap \Gamma_0(p)$.

## Expansion

Coleman's theorem is the cornerstone of $p$-adic families of modular forms and the Coleman–Mazur eigencurve. A formalizable expansion requires:

- Serre's theory of completely continuous operators on $p$-adic Banach spaces (Fredholm determinants, Riesz decomposition);
- the rigid-analytic theta operator $\theta^{k-1} \colon M_{2-k}^{\dagger}(\Gamma_1(N), K) \to M_k^{\dagger}(\Gamma_1(N), K)$ ($q \frac{d}{dq}$ on $q$-expansions) satisfying $U_p \circ \theta^{k-1} = p^{k-1} \theta^{k-1} \circ U_p$;
- comparison of the overconvergent de Rham cohomology of $X_1(N)(v)$ with classical de Rham cohomology via the Eichler–Shimura isomorphism and strictness of the slope filtration (Coleman 1996, §6–§7).

## Depends on

- [Overconvergent p-adic modular forms and the U_p operator](overconvergent-p-adic-modular-forms.md)

## Proof depends on

- [Overconvergent p-adic modular forms and the U_p operator](overconvergent-p-adic-modular-forms.md)

## Sources

- Robert F. Coleman, *Classical and overconvergent modular forms*, Inventiones Mathematicae 124 (1996), no. 1–3, 215–241, Theorem 6.1, <https://doi.org/10.1007/s002220050051>.
- Jean-Pierre Serre, *Endomorphismes complètement continus des espaces de Banach $p$-adiques*, Publications Mathématiques de l'IHÉS 12 (1962), 69–85, <https://doi.org/10.1007/BF02684276>.
- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, Chapter 3, §3.11, <https://doi.org/10.1007/978-3-540-37802-0_3>.
