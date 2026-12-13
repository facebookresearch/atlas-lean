# Pazuki's two-sided bound for the theta norms at the points $e(a, b)$

For
$\tau \in \mathfrak F_g$ and $r > 0$ even, with $Y = \operatorname{Im} \tau$ and
$S = \sum_{a, b \in \{0, \dots, r-1\}^g} \|\theta\|^2(\tau, e(a, b))$, where
$e(a, b) = (1/r)(\tau a + b)$ (`Siegel.torsionPoint`), $(g/4) \log 2 \le \tfrac12 \log(2^{g/2} S) -
\tfrac14 \log \det Y \le \tfrac12 \log c_D(g) + (g/4) \log 2 + g \log r$, with the constant $c_D(g)$
of the unconditional bound (`Siegel.davidThetaConst`). It follows from
$(\det Y)^{1/2} \le S \le r^{2g} c_D(g) (\det Y)^{1/2}$ (`Siegel.det_rpow_le_sum_thetaNorm_sq`,
`Siegel.sum_thetaNorm_sq_le`).

Pazuki states it for the sum over
$Z_r(\tau) = (1/r)(\mathbb Z^g + \tau\mathbb Z^g) / (\mathbb Z^g + \tau\mathbb Z^g)$, which the
points $e(a, b)$ represent, each class exactly once (an identification not proved here), and states
the upper bound with his constant $c(g)$ in place of $c_D(g)$.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, Proposition 5.5, "in particular", p. 19.
