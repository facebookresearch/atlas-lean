# Green function comparison theorem for Wigner matrices

If two generalized Wigner matrices $H^{(v)}$ and $H^{(w)}$ match in their first three moments and agree up to $O(N^{-\delta})$ in their fourth moments, smooth functions of their Stieltjes transforms agree asymptotically down to $\eta = N^{-1-\varepsilon}$ in the bulk; near the edge, two-moment matching suffices at scale $\eta = N^{-2/3-\varepsilon}$.

Let $H^{(v)} = (v_{ij})$ and $H^{(w)} = (w_{ij})$ be two $N \times N$ generalized Wigner matrices ($N \ge 2$) of the same symmetry class $\beta \in \{1, 2\}$ with subexponential tails, and set $m^{(v)}(z) = N^{-1} \operatorname{tr}(H^{(v)} - zI)^{-1}$ and $m^{(w)}(z) = N^{-1} \operatorname{tr}(H^{(w)} - zI)^{-1}$.

1. **Bulk Green function comparison (a consequence of Erdős–Yau–Yin, Bulk Universality, Theorem 2.3, whose assumption (2.21) their Theorem 3.1 supplies for generalized Wigner matrices):** Suppose $H^{(v)}$ and $H^{(w)}$ match in their first three moments and satisfy the approximate fourth-moment matching condition $\bigl|\mathbb{E}[(\sqrt{N}\, v_{ij})^a (\sqrt{N}\, \overline{v_{ij}})^b] - \mathbb{E}[(\sqrt{N}\, w_{ij})^a (\sqrt{N}\, \overline{w_{ij}})^b]\bigr| \le N^{-\delta}$ for all $a + b = 4$ and some fixed $\delta > 0$. Fix $\kappa > 0$, an integer $n \ge 1$, and a smooth function $F : \mathbb{R}^n \to \mathbb{R}$ whose derivatives up to order $5$ satisfy polynomial growth bounds. There exists $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$, all energies $E_1, \dots, E_n \in [-2 + \kappa, 2 - \kappa]$, and $\eta = N^{-1 - \varepsilon}$,

    $$
    \lim_{N \to \infty} \Bigl|\mathbb{E}\bigl[F\bigl(\operatorname{Im} m^{(v)}(E_1 + i\eta), \dots, \operatorname{Im} m^{(v)}(E_n + i\eta)\bigr)\bigr] - \mathbb{E}\bigl[F\bigl(\operatorname{Im} m^{(w)}(E_1 + i\eta), \dots, \operatorname{Im} m^{(w)}(E_n + i\eta)\bigr)\bigr]\Bigr| = 0.
    $$

2. **Edge Green function comparison under two-moment matching (Erdős–Yau–Yin, Rigidity, Section 6, Theorem 6.3, for generalized Wigner matrices, which satisfy its Assumptions (A)–(C)):** Suppose $H^{(v)}$ and $H^{(w)}$ match in their first two moments: $\mathbb{E}[\overline{v}_{ij}^l v_{ij}^u] = \mathbb{E}[\overline{w}_{ij}^l w_{ij}^u]$ for all $0 \le l + u \le 2$. Let $F : \mathbb{R} \to \mathbb{R}$ be a $C^4$ function satisfying $\max_{x \in \mathbb{R}} |F^{(\alpha)}(x)| (|x| + 1)^{-C_1} \le C_1$ for $\alpha \in \{1, 2, 3, 4\}$ and some constant $C_1 > 0$. Then there exists $\varepsilon_0 > 0$ depending only on $C_1$ such that for every $\varepsilon \in (0, \varepsilon_0)$, every triple of real energies $E, E_1, E_2$ with $|E - 2| \le N^{-2/3+\varepsilon}$, $|E_1 - 2| \le N^{-2/3+\varepsilon}$, and $|E_2 - 2| \le N^{-2/3+\varepsilon}$, and $\eta := N^{-2/3-\varepsilon}$ (writing $z = E + i\eta$),

    $$
    \Bigl|\mathbb{E}\bigl[F\bigl(N\eta \operatorname{Im} m^{(v)}(z)\bigr)\bigr] - \mathbb{E}\bigl[F\bigl(N\eta \operatorname{Im} m^{(w)}(z)\bigr)\bigr]\Bigr| \le C N^{-1/6 + C\varepsilon},
    $$

    and

    $$
    \left|\mathbb{E}\!\left[F\!\left(N \int_{E_1}^{E_2} \operatorname{Im} m^{(v)}(y + i\eta)\, dy\right)\right] - \mathbb{E}\!\left[F\!\left(N \int_{E_1}^{E_2} \operatorname{Im} m^{(w)}(y + i\eta)\, dy\right)\right]\right| \le C N^{-1/6 + C\varepsilon},
    $$

    for a constant $C$ and all sufficiently large $N$ depending only on $C_1$ and the ensemble parameters (with the analogous estimates at the lower edge $-2$).

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Entrywise and averaged local semicircle law](../local-laws-and-rigidity/entrywise-and-averaged-local-semicircle-law.md)

## Proof depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Resolvent Schur complement formula and Ward identity](../local-laws-and-rigidity/resolvent-schur-complement-and-ward-identity.md)
- [Entrywise and averaged local semicircle law](../local-laws-and-rigidity/entrywise-and-averaged-local-semicircle-law.md)

## Sources

- L. Erdős, H.-T. Yau, and J. Yin, *Bulk universality for generalized Wigner matrices*, Probab. Theory Related Fields 154 (2012), no. 1–2, 341–407, [DOI](https://doi.org/10.1007/s00440-011-0390-3), Section 2.3, Theorem 2.3.
- L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), no. 3, 1435–1515, [DOI](https://doi.org/10.1016/j.aim.2011.12.010), Section 6, Theorem 6.3 and equations (6.23)–(6.25) (edge two-moment comparison).
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
