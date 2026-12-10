# The odd part modulo $8$ is the residue of the $2$-adic unit

Let $x$ be a nonzero
rational. If $x = 2^\alpha u$ in $\mathbb{Q}_2$ with $\alpha \in \mathbb{Z}$ and $u$ a unit of
$\mathbb{Z}_2$ (the shape of the hypotheses of `padicHilbertSymbol.eq_formula_two`), then
`residueUnitPartModEight x = PadicInt.toZModPow 3 u`.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Observation 5, p. 5 (the case $p = 2$).
