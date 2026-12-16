# The residue of the unit part is the residue of the $p$-adic unit

Let $p$ be a prime
and $x$ a nonzero rational. If $x = p^\alpha u$ in $\mathbb{Q}_p$ with $\alpha \in \mathbb{Z}$ and
$u$ a unit of $\mathbb{Z}_p$ (the shape of the hypotheses of
`padicHilbertSymbol.eq_formula_of_ne_two`), then `residueUnitPart p x = PadicInt.toZMod u`.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Observation 5, p. 5, where the formula of Serre, Chapter III, Theorem 1, is applied to $a = p^\alpha u$ through the Legendre symbol $\left(\frac{u}{p}\right)$.
