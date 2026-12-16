# Unramified local Euler factor and Satake parameter for GL₂(ℚ_p)

For an irreducible unramified representation $\pi$ of $\mathrm{GL}_2(\mathbb{Q}_p)$ with $T_p$-eigenvalue $\lambda_p$ and $S_p$-eigenvalue $\omega_p$, its Satake parameter $A_p = \mathrm{diag}(\alpha_p, \beta_p)$ gives the local Euler factor $(1 - p^{-1/2}\lambda_p p^{-s} + \omega_p p^{-2s})^{-1}$, equal to $\det(I - p^{-s} A_p)^{-1}$.

Let $p$ be a prime, $G = \mathrm{GL}_2(\mathbb{Q}_p)$, and $K = \mathrm{GL}_2(\mathbb{Z}_p)$. Let $(\pi, V)$ be an irreducible smooth representation of $G$ that is **unramified** (spherical), meaning $V^K \ne \{0\}$. Because $\mathcal{H}(G, K) = \mathbb{C}[T_p, S_p, S_p^{-1}]$ is commutative, $\dim_{\mathbb{C}} V^K = 1$. Fix a nonzero spherical vector $v_0 \in V^K$, and let $\lambda_p \in \mathbb{C}$ and $\omega_p \in \mathbb{C}^\times$ be the Hecke eigenvalues defined by

$$\pi(T_p) v_0 = \lambda_p v_0, \qquad \pi(S_p) v_0 = \omega_p v_0.$$

(Note that $\omega_p \ne 0$ because $S_p$ is invertible in $\mathcal{H}(G, K)$, and $\omega_p = \omega_\pi(p)$ where $\omega_\pi$ is the central character of $\pi$.)

**Theorem (Unramified Satake parameter and local Euler factor for $\mathrm{GL}_2(\mathbb{Q}_p)$).**

1. **Satake parameter.** Let $\alpha_p, \beta_p \in \mathbb{C}^\times$ be the two roots of the quadratic polynomial

    $$X^2 - p^{-1/2} \lambda_p\,X + \omega_p = 0,$$

    so that $\alpha_p + \beta_p = p^{-1/2} \lambda_p$ and $\alpha_p \beta_p = \omega_p$ (both roots are nonzero because $\omega_p \in \mathbb{C}^\times$). Then the semisimple conjugacy class of the diagonal matrix

    $$A_p = \begin{pmatrix} \alpha_p & 0 \\ 0 & \beta_p \end{pmatrix} \in \mathrm{GL}_2(\mathbb{C}) = \widehat{\mathrm{GL}_2}(\mathbb{C})$$

    is the Satake parameter of $\pi$. Equivalently, letting $\chi_1, \chi_2$ be the unramified characters of $\mathbb{Q}_p^\times$ with $\chi_1(p) = \alpha_p$ and $\chi_2(p) = \beta_p$, $\pi$ is the unique unramified subquotient of the normalized principal series $i_{G,B}(\chi_1 \otimes \chi_2)$, and evaluating on the $p + 1$ left $K$-coset representatives $g_b = \begin{pmatrix} p & b \\ 0 & 1 \end{pmatrix}$ ($0 \le b < p$) and $g_\infty = \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$ directly verifies

    $$(\pi(T_p)\varphi^\circ)(1) = \left(\sum_{b=0}^{p-1} p^{-1/2}\alpha_p\right) + p^{1/2}\beta_p = p^{1/2}(\alpha_p + \beta_p) = \lambda_p.$$

2. **Exact local Euler factor.** For every $s \in \mathbb{C}$ with $\lvert \alpha_p p^{-s} \rvert < 1$ and $\lvert \beta_p p^{-s} \rvert < 1$ (and meromorphically for all $s \in \mathbb{C}$ away from the poles $p^s \in \{\alpha_p, \beta_p\}$), the standard unramified local Euler factor of $\pi$ is

    $$L(s, \pi) = \det\bigl(I_2 - p^{-s} A_p\bigr)^{-1} = \frac{1}{(1 - \alpha_p p^{-s})(1 - \beta_p p^{-s})} = \frac{1}{1 - p^{-1/2}\lambda_p\,p^{-s} + \omega_p\,p^{-2s}}.$$

3. **Formal Hecke series.** In the ring $\mathcal{H}(G, K)[[X]]$, setting $T_{p^n}$ to be the sum of $\mathbf{1}_{K \mathrm{diag}(p^a, p^b) K}$ over $a \ge b \ge 0$ with $a + b = n$, the formal identity

    $$\sum_{n=0}^{\infty} T_{p^n} X^n = (1 - T_p X + p S_p X^2)^{-1}$$

    specializes under $f \mapsto \lambda_f$ at $X = p^{-s - 1/2}$ to $\sum_{n=0}^{\infty} \lambda_{p^n} p^{-n(s + 1/2)} = L(s, \pi)$.

Denominator condition: $\det(I_2 - p^{-s} A_p) = 0$ if and only if $p^s = \alpha_p$ or $p^s = \beta_p$; outside these finitely many residue classes modulo $2\pi i / \log p$, the denominator is nonzero.

## Depends on

- [Explicit spherical Hecke algebra and Satake transform for GL₂(ℚ_p)](gl2-qp-spherical-hecke-algebra-and-satake-transform.md), for $\mathcal{S}(T_p) = p^{1/2}(x_1 + x_2)$ and $\mathcal{S}(S_p) = x_1 x_2$
- [Unramified Satake parameters and local Langlands L-factors for split reductive groups](unramified-satake-isomorphism-and-parameters.md), for the Satake parameter correspondence and unramified principal series action
- [Satake power sums](../../../NumberTheory/modular-forms-q-series/modular-forms/automorphic-forms-on-adelic-gl/satake-pow.md), for Satake parameters and power-sum identities on $\mathrm{GL}_2$

## Proof depends on

- [Explicit spherical Hecke algebra and Satake transform for GL₂(ℚ_p)](gl2-qp-spherical-hecke-algebra-and-satake-transform.md), for reading $\lambda_p = p^{1/2}(\alpha_p + \beta_p)$ and $\omega_p = \alpha_p\beta_p$ from $\mathcal{S}$
- [Double coset decomposition of K diag(p, 1) K in GL₂(ℚ_p)](gl2-qp-double-coset-decomposition.md), for the direct verification of $(\pi(T_p)\varphi^\circ)(1)$ via the $p+1$ left $K$-cosets
- [Unramified Satake parameters and local Langlands L-factors for split reductive groups](unramified-satake-isomorphism-and-parameters.md), for $\dim V^K = 1$ and the realization of $\pi$ inside $i_{G,B}(\chi_1 \otimes \chi_2)$

## Sources

- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §4.6–§4.7 (Spherical representations and local $L$-factors for $\mathrm{GL}_2$) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970, Chapter I, §3, Theorem 3.3 ([DOI](https://doi.org/10.1007/BFb0058988)).
- B. H. Gross, "On the Satake isomorphism", LMS Lecture Note Ser. 254, Cambridge University Press, 1998, §4–§5 ([DOI](https://doi.org/10.1017/CBO9780511662010.006)).
