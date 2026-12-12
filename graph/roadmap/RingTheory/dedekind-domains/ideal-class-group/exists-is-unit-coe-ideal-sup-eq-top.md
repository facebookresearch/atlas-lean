# Ideal classes of an order prime to a given ideal

Let $O$ be an order in a number field
$K$ (`NumberField.IsOrder`) and $\mathfrak{n}$ a nonzero ideal of $O$. Then every class $x$ in
the ideal class group $\mathrm{Cl}(O)$ (invertible fractional ideals of $O$ modulo principal
ones) is the class of an ideal $\mathfrak{b}$ of $O$ that is invertible as a fractional ideal
and satisfies $\mathfrak{b} + \mathfrak{n} = O$.

This is K. Conrad, *The conductor ideal of an order*, Theorem 5.2(1) (p. 14): "For each nonzero
ideal n in O, every ideal class in Cl(O) has a representative that is an ideal in O and is
relatively prime to n", with the proof on pp. 14–15; here the representative is moreover
invertible, and the result is `ClassGroup.exists_isUnit_coeIdeal_sup_eq_top`, as $O$ is
Noetherian of dimension at most one (`NumberField.IsOrder.isNoetherianRing`,
`NumberField.IsOrder.dimensionLEOne`).
