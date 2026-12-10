# The $L^2$ normalization of $F_\tau$

For $\tau \in \mathfrak S_g$,
$\int_{[0,1)^g \times [0,1)^g} |F_\tau(\tau p + q)|^2 \, dp \, dq = 1$, the cube $[0,1)^g$ standing
for the torus $\mathbb R^g / \mathbb Z^g$. The proof integrates in $q$
(`Siegel.integral_pi_Ico_norm_sq_normalizedTheta`), unfolds the sum over $\mathbb Z^g$ into an
integral over $\mathbb R^g$, and uses
$\int_{\mathbb R^g} \exp(-2\pi \, {}^t p \, y \, p) \, dp = \det(2y)^{-1/2}$
(`Matrix.PosDef.integral_exp_neg_two_pi_dotProduct_mulVec`).

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 (1) and its proof, p. 396.
