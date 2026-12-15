# Thermal correlation bound from the Falk–Bruch inequality

The Falk–Bruch inequality converts upper bounds on a Duhamel correlation and its double commutator into an upper bound on the corresponding equal-time thermal correlation.

Let $H=H^*$ act on a nonzero finite-dimensional Hilbert space, let $\beta>0$, and write $\langle X\rangle_{\beta,H}=Z_{\beta,H}^{-1}\operatorname{tr}(Xe^{-\beta H})$. For $A\in\mathcal{B}(\mathcal{H})$, define

$$
\begin{aligned}
b_{\beta,H}(A)&=(A^*,A)_{\beta,H},\\
g_{\beta,H}(A)&=\frac12\left\langle A^*A+AA^*\right\rangle_{\beta,H},\\
c_{\beta,H}(A)&=\left\langle[A^*,[\beta H,A]]\right\rangle_{\beta,H}.
\end{aligned}
$$

**Theorem (Dyson–Lieb–Simon, 1978, from the Falk–Bruch inequality).** If $b_0,c_0>0$ and

$$
b_{\beta,H}(A)\le b_0,
\qquad
c_{\beta,H}(A)\le c_0,
$$

then

$$
g_{\beta,H}(A)
\le
\frac12\sqrt{b_0c_0}\,
\coth\!\left(\frac12\sqrt{\frac{c_0}{b_0}}\right).
$$

In particular, for $B,C>0$, bounds $b_{\beta,H}(A)\le \beta^{-1}B$ and $\langle[A^*,[H,A]]\rangle_{\beta,H}\le C$ give

$$
g_{\beta,H}(A)
\le
\frac12\sqrt{BC}\,
\coth\!\left(\frac{\beta}{2}\sqrt{\frac{C}{B}}\right).
$$

## Depends on

- [Duhamel two-point function for finite quantum systems](duhamel-two-point-function.md): Duhamel quadratic form $b_{\beta,H}(A)$
- [Finite-dimensional KMS states coincide with Gibbs states](finite-dimensional-kms-equals-gibbs.md): equal-time Gibbs expectation $\langle\cdot\rangle_{\beta,H}$

## Proof depends on

- [Duhamel two-point function for finite quantum systems](duhamel-two-point-function.md): spectral representation of the Duhamel two-point function
- **Convexity input:** convexity and monotonicity of the function $f$ defined by $f(x\tanh x)=x^{-1}\tanh x$ (Dyson–Lieb–Simon, Lemma 3.1 and Appendix A)

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, §3, Theorems 3.1 and 3.2, eqs. (30)–(40), and footnote 5 crediting Falk and Bruch, [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
