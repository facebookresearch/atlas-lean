# Serre finiteness theorem for homotopy groups of spheres

For every $n \ge 1$ and $k \ge 1$, the homotopy group $\pi_k(S^n)$ is finitely generated, and it is finite except in two cases: $\pi_n(S^n) \cong \mathbb{Z}$ for all $n \ge 1$, and $\pi_{4m-1}(S^{2m}) \cong \mathbb{Z} \oplus F_m$ with $F_m$ finite for all $m \ge 1$. Consequently, every positive stable stem $\pi_k^s$ ($k > 0$) is finite.

For every integer $n \ge 1$ and every integer $k \ge 1$, the homotopy group $\pi_k(S^n)$ is a finitely generated abelian group, and its rational rank is

$$
\dim_{\mathbb{Q}}\bigl(\pi_k(S^n) \otimes_{\mathbb{Z}} \mathbb{Q}\bigr) = \begin{cases} 1 & \text{if } k = n, \\ 1 & \text{if } n = 2m \text{ is even and } k = 4m - 1, \\ 0 & \text{otherwise.} \end{cases}
$$

Equivalently:

1. $\pi_k(S^n) = 0$ for $1 \le k < n$, and $\pi_n(S^n) \cong \mathbb{Z}$ for all $n \ge 1$.
2. For odd $n \ge 1$ and every $k > n$, $\pi_k(S^n)$ is finite (and vanishes for $n = 1$).
3. For even $n = 2m \ge 2$, $\pi_{4m-1}(S^{2m}) \cong \mathbb{Z} \oplus F_m$ for a finite abelian group $F_m$, while $\pi_k(S^{2m})$ is finite for every $k > 2m$ with $k \neq 4m - 1$.
4. By the Freudenthal suspension theorem ($\pi_k^s \cong \pi_{n+k}(S^n)$ for $n \ge k + 2$, taking $n$ odd), every positive stable homotopy group of spheres $\pi_k^s$ ($k \ge 1$) is a finite abelian group.

## Expansion

Break Serre's proof into: (1) finite generation of $\pi_k(X)$ for every simply connected CW complex $X$ with finitely generated integral homology in each degree (from the mod-$\mathcal{C}$ Hurewicz theorem for the Serre class of finitely generated abelian groups); (2) the odd-sphere case $S^{2m+1}$ via the map $S^{2m+1} \to K(\mathbb{Z}, 2m+1)$ representing the fundamental class, which induces a rational homology isomorphism because $H^*(K(\mathbb{Z}, 2m+1); \mathbb{Q}) = \Lambda_{\mathbb{Q}}(u_{2m+1})$, and hence a mod-finite $\pi_*$-isomorphism by the mod-$\mathcal{C}$ Whitehead theorem; (3) the even-sphere case $S^{2m}$ via the homotopy fiber $F$ of $S^{2m} \to K(\mathbb{Z}, 2m)$, computing $H^*(F; \mathbb{Q}) \cong H^*(S^{4m-1}; \mathbb{Q})$ from the Serre spectral sequence of $K(\mathbb{Z}, 2m-1) \to F \to S^{2m}$ and applying the odd-sphere case to $F \to K(\mathbb{Z}, 4m-1)$; and (4) deduction of finiteness of $\pi_k^s$ ($k > 0$) from Freudenthal stabilization.

## Depends on

- [Serre mod-class Hurewicz and Whitehead theorems](serre-mod-c-hurewicz-theorem.md)
- [Rational cohomology of Eilenberg–MacLane spaces](rational-cohomology-eilenberg-maclane.md)
- [Freudenthal suspension theorem](freudenthal-suspension-theorem.md)
- [Homotopy groups of a spectrum](../spectra-and-the-stable-homotopy-category/stable-homotopy-groups.md)

## Proof depends on

- [Serre mod-class Hurewicz and Whitehead theorems](serre-mod-c-hurewicz-theorem.md)
- [Rational cohomology of Eilenberg–MacLane spaces](rational-cohomology-eilenberg-maclane.md)
- [Cohomology representability by Eilenberg–MacLane spaces](cohomology-representability-eilenberg-maclane.md)
- [Long exact sequence of homotopy groups of a Serre fibration](fibration-homotopy-long-exact-sequence.md)
- [Cohomological Serre spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md)
- [Freudenthal suspension theorem](freudenthal-suspension-theorem.md)

## Sources

- J.-P. Serre, [“Groupes d'homotopie et classes de groupes abéliens”](https://doi.org/10.2307/1969789), *Annals of Mathematics* **58** (1953), 258–294, Chapter V, Propositions 1–3.
- J. McCleary, [*A User's Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289), 2nd ed., Cambridge University Press, 2001, Chapter 10, Theorem 10.15.
