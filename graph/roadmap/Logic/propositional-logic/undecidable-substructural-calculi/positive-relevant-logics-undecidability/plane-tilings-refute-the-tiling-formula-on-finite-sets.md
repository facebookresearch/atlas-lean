# If a finite set of Wang tiles tiles the plane, the semilattice frame of finite sets of natural numbers refutes its tiling formula

If a finite set of Wang tiles tiles the plane, its tiling formula fails at the empty set in the semilattice frame of finite sets of natural numbers under union, for a suitable valuation.

Let $\mathcal W \subseteq \mathbb N^4$ be a finite set of [Wang tiles](wang-tilings-of-regions.md) and $\psi_{\mathcal W}$ its [tiling formula](tiling-formula.md). Let $(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$ be the [semilattice frame](../positive-relevant-logics-and-routley-meyer-frames.md) of the finite subsets of $\mathbb N$ under union, with least element $\varnothing$, and let $\mathrm{Log}(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$ be the set of formulas valid on it. If $\mathcal W$ [tiles](wang-tilings-of-regions.md) $\mathbb Z^2$, then there is a valuation $V$, assigning to each propositional letter an arbitrary set of finite subsets of $\mathbb N$, such that

$$
(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing, V), \varnothing \nVdash \psi_{\mathcal W};
$$

that is, $\psi_{\mathcal W} \notin \mathrm{Log}(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$.

## Remarks

The source's claims beyond the statement above. The statement is Lemma 5.5 (p. 22). Validity on a semilattice frame is truth at its least element in every model over the frame, and $(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$ is the semilattice frame of Example 2.10 (p. 7).

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)
- [Tilings of a region of the plane by a finite set of Wang tiles](wang-tilings-of-regions.md)
- [The positive tiling formula of a finite set of Wang tiles](tiling-formula.md)

## Proof depends on

- [A finite set of Wang tiles tiles the plane iff it tiles every octant](tiling-the-plane-iff-tiling-every-octant.md)
- [Counting the even and the odd elements of a finite set of natural numbers is a p-morphism to ℕ²](parity-count-is-a-p-morphism.md)
- [P-morphisms preserve and reflect the satisfaction of positive formulas](p-morphisms-preserve-satisfaction.md)

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.2, Definition 2.8 and Example 2.10, p. 7; Section 5.2, Lemma 5.5 with its proof, pp. 22–23. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
