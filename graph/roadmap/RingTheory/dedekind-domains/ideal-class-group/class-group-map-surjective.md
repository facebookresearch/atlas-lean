# The map of class groups of an order is surjective

Let $O$ be an order in a number field
$K$ with ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`). Then the group homomorphism
$\mathrm{Cl}(O) \to \mathrm{Cl}(\mathcal{O}_K)$,
$[\mathfrak{b}] \mapsto [\mathfrak{b}\mathcal{O}_K]$, induced by the inclusion
$O \subseteq \mathcal{O}_K$ (`ClassGroup.map`), is surjective.

This is K. Conrad, *The conductor ideal of an order*, Theorem 5.2(2) (p. 14), with the proof on
p. 15: a class of $\mathrm{Cl}(\mathcal{O}_K)$ is $[\mathfrak{a}]$ with $\mathfrak{a}$ an ideal
prime to the conductor $\mathfrak{c}$ (`ClassGroup.exists_isUnit_coeIdeal_sup_eq_top`,
`NumberField.IsOrder.conductorIdeal_ne_bot`); then, in Conrad's words, "By Theorems 3.6 and 3.8,
$\mathfrak{a} \cap O$ is relatively prime to $\mathfrak{c}$ in $O$, is an invertible fractional
$O$-ideal, and $\mathfrak{a} = (\mathfrak{a} \cap O)\mathcal{O}_K$"
(`NumberField.IsOrder.sup_comap_eq_top_of_sup_eq_top`,
`NumberField.IsOrder.prod_and_isUnit_of_sup_conductor_eq_top`,
`NumberField.IsOrder.map_comap_eq_of_sup_eq_top`).
