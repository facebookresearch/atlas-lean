# The truncated theta integrals bound the integral of $\log |F_\tau|$

Let
$\tau_l \in \mathfrak S_g$ for $l$ in a finite set of $s$ elements, $F_l$ the normalized theta
function of $\tau_l$, and $\ell_l(p, q) = \log |F_l(\tau_l p + q)|$, with values in
$[-\infty, +\infty)$ (`ENNReal.log`, $\log 0 = -\infty$). If $a \in \mathbb R$ satisfies, for every
natural number $X$, $a \le (1 / s) \sum_l \int \log \max(e^{-X}, |F_l(\tau_l p + q)|) \,dp\,dq$, the
integrals over the cube $[0, 1)^g \times [0, 1)^g$ that represents the torus
$(\mathbb R^g / \mathbb Z^g)^2$, then $a \le (1 / s) \sum_l (\int \ell_l^+ - \int \ell_l^-)$ in
`EReal`: the average of the integrals of $\ell_l$, each defined in $[-\infty, +\infty)$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, pp. 399–400.
