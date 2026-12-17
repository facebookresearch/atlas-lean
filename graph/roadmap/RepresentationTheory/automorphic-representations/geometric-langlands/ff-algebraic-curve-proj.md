# The algebraic Fargues–Fontaine curve as a Frobenius Proj

Let $E$ be a nonarchimedean local field with uniformizer $\pi$ and residue field $\mathbb F_q$ of characteristic $p$. Let $C$ be a complete algebraically closed nonarchimedean field over $\mathbb F_q$ with nontrivial valuation and valuation ring $\mathcal O_C$. Write $Y_C$ for the adic prequotient over $E$ attached to $\operatorname{Spa}(C,\mathcal O_C)$, $\varphi$ for the Frobenius induced by the $q$-power map on $C$, and $X_C=Y_C/\varphi^{\mathbb Z}$ for the adic curve. Put $B=\Gamma(Y_C,\mathcal O_{Y_C})$, writing $\varphi$ also for the induced operator on functions. For each integer $d\geq 0$, put $B^{\varphi=\pi^d}=\{f\in B:\varphi(f)=\pi^d f\}$. Multiplication in $B$ makes the direct sum of these eigenspaces a graded $E$-algebra. The algebraic Fargues–Fontaine curve is the scheme

$$X_C^{\mathrm{alg}}=\operatorname{Proj}\!\left(\bigoplus_{d\geq 0} B^{\varphi=\pi^d}\right).$$

For each $d\geq 0$, the integer-slope line bundle $\mathcal O_{X_C}(d)$ is the descent of the trivial line bundle on $Y_C$ with Frobenius action given by pullback along $\varphi$ followed by multiplication by $\pi^{-d}$. Its global sections are therefore the fixed elements of $f\mapsto\pi^{-d}\varphi(f)$ on $B$. Thus the degree-$d$ piece is $H^0(X_C,\mathcal O_{X_C}(d))$, with multiplication given by tensoring the integer twists.

## Depends on

- [The relative adic Fargues–Fontaine curve](ff-relative-adic-curve.md)
- [Rational-slope bundles on the Fargues–Fontaine curve](ff-rational-slope-bundles.md)

## Proof depends on

None.

## Sources

- L. Fargues and P. Scholze, Geometrization of the local Langlands correspondence, Astérisque (accepted author manuscript), https://www.math.uni-bonn.de/people/scholze/Geometrization.pdf (SHA-256 prefix 8dabdebb91e8d81e), §II.2, p. 59 (descent of integer twists) and p. 69 (Proj construction after Remark II.2.8).
