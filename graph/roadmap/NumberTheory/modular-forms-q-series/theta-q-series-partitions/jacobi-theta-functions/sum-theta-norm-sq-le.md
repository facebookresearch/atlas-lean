# The sum of the squared theta norms at the points $e(a, b)$ on $\mathfrak F_g$

For
$\tau \in \mathfrak F_g$ and every natural number $r$, the sum over the two index functions
`a, b : Fin g → Fin r` satisfies $\sum_{a, b} \|\theta\|^2(\tau, e(a, b)) \le r^{2g} c_D(g) (\det
\operatorname{Im} \tau)^{1/2}$, with $e(a, b) = (1/r)(\tau a + b)$ (`Siegel.torsionPoint`) and the
constant $c_D(g)$ of the unconditional bound (`Siegel.davidThetaConst`). Each of the $r^{2g}$ terms
is bounded by `Siegel.thetaNorm_sq_le_pow_mul_det_rpow`. For $r = 0$ and $g \ge 1$ the sum is empty.
For $r > 0$ the points $e(a, b)$ represent the classes of the $r$-torsion $Z_r(\tau)$, each exactly
once, so the sum is Pazuki's sum over $Z_r(\tau)$; that identification is not proved here.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, Proposition 5.5, p. 19 (the upper bound in its "in particular", from item (ii)); S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160, Lemma 3.4, p. 128.
