# A uniformizer generates when the inertia group is everything

Let $A_0 \to B$ be a finite
injective local homomorphism of discrete valuation rings, and let a finite group $G_0$ act on $B$
by $A_0$-algebra automorphisms with invariant ring $A_0$. If every element of $G_0$ acts trivially
on the residue field $k_B$ of $B$, that is, $G_0$ is its own inertia group, and $k_B$ is separable
over the residue field of $A_0$, then every uniformizer $\varpi$ of $B$ satisfies
$B = A_0[\varpi]$.

The proof route here: the residue field extension is trivial
(`IsLocalRing.finrank_residueField_eq_one_of_inertia_eq_top`), so the ramification index equals
the degree of the fraction field extension, and
`IsDiscreteValuationRing.eisenstein_adjoin_of_ramificationIdx_eq_finrank` applies. No source
cited here states this step.

## Sources

- Fontaine–Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022), §1.3.1, p. 22, proof of Proposition 1.62: "Replacing $G$ by $G_0$ reduces us to the case of a totally ramified extension. In this case $\pi_L$ is a generator of $\mathcal O_L$ as an $\mathcal O_K$-algebra." There $K$ is a local field with perfect residue field and $L/K$ is finite Galois.
