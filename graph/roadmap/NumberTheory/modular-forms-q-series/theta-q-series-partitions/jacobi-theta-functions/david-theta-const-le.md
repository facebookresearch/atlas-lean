# The constant of the unconditional bound is at most Pazuki's for $g \ge 7$

$(2 / (1 - \exp(-\pi c_0 \sqrt{3}/2)))^{2g} \le (2 + (2/3^{1/4}) 2^{g^3/4})^g$ for $g \ge 7$, with
$c_0 = (g \mu_g)^{-1}$ (`Siegel.davidC₀`). With $x = \pi c_0 \sqrt{3}/2$, which lies in $(0, 1]$,
$2 / (1 - e^{-x}) \le 2 (1 + 1/x)$ (`Javanpeykar.tsum_exp_neg_pi_mul_add_sq_le`) gives
$2 / (1 - e^{-x}) \le 4/x \le 4 g \mu_g$, and $(4 g \mu_g)^2 \le 2^{g^3/4}$ for $g \ge 7$.

The comparison is derived here. Source of the constant $c(g)$: F. Pazuki, *Theta height and
Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2,
Proposition 5.5 (ii), p. 19.
