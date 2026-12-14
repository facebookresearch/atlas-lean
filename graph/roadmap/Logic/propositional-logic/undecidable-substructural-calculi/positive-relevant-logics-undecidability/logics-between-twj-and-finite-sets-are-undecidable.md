# Positive relevant logics between TWJ⁺ and the logic of finite sets are undecidable

Every set of formulas in $\wedge$, $\vee$ and $\to$ that contains the relevant logic $\mathsf{TWJ}^+$ and is contained in the logic of the semilattice frame of finite sets of natural numbers under union is undecidable; no closure condition on the set is required.

Let $\mathcal L$ be the set of formulas built from the propositional letters $p_0, p_1, \dots$ by $\wedge$, $\vee$ and $\to$. Let $\mathsf{TWJ}^+ \subseteq \mathcal L$ be the [positive relevant logic](../positive-relevant-logics-and-routley-meyer-frames.md) $\mathsf{TWJ}^+$, and let $\mathrm{Log}(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing) \subseteq \mathcal L$ be the set of formulas valid on the semilattice frame $(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$ of the finite subsets of $\mathbb N$ under union, that is, true at $\varnothing$ under every valuation that assigns to each letter a set of finite subsets of $\mathbb N$. Let $\mathsf L \subseteq \mathcal L$ be any set of formulas with

$$
\mathsf{TWJ}^+ \subseteq \mathsf L \subseteq \mathrm{Log}(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing).
$$

Then $\mathsf L$ is not decidable: the set of codes of the members of $\mathsf L$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that formulas of $\mathcal L$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "**Theorem 6.1.** *For any set of formulas $\mathsf L \subseteq \mathcal L$, if $\mathsf{TWJ}^+ \subseteq \mathsf L \subseteq \mathrm{Log}(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$, then $\mathsf L$ is undecidable.*" (p. 23), with "$\mathrm{Log}(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing) = \{\varphi \in \mathcal L \mid (\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing) \vDash \varphi\}$" (p. 9), and ends its proof: "Thus the tiling problem reduces to the decision problem for $\mathsf L$." (p. 24). It reduces from "**Theorem 2.12** (The tiling problem). *There is no Turing machine that, given the specifications of an arbitrary finite set of Wang tiles $\mathcal W$, decides whether $\mathcal W$ tiles $\mathbb Z^2$.*" (p. 8), where "it is a classical result of Berger [3] that it is undecidable" (p. 8). Its language is given in Definition 2.1: "The formulas $\varphi \in \mathcal L$ of the language $\mathcal L$ are given by the BNF-grammar $\varphi ::= p \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \mid \varphi \to \varphi$, where $p \in \mathsf{Prop}$ for $\mathsf{Prop}$ a denumerable set of propositional letters." (p. 3). The source fixes no enumeration of the propositional letters and no coding of formulas; the page adds the letters $p_0, p_1, \dots$ and the coding above.

The source's claims beyond the statement above. "We note that in Theorem 6.1, $\mathrm{Log}(\mathcal P_{\mathrm{fin}}(\mathbb N), \cup, \varnothing)$ can be replaced by $\mathrm{Log}(\mathbb N^2, \cdot, (0, 0))$." (p. 24), for the structure $(\mathbb N^2, \cdot)$ of its Lemma 5.4 (p. 21).

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The positive tiling formula of a finite set of Wang tiles](tiling-formula.md)
- [The positive tiling formula of a finite set of Wang tiles is computable](tiling-formula-is-computable.md)
- [If TWJ⁺ does not derive the tiling formula of a finite set of Wang tiles, the set tiles every octant](twj-refutations-give-octant-tilings.md)
- [If a finite set of Wang tiles tiles the plane, the semilattice frame of finite sets of natural numbers refutes its tiling formula](plane-tilings-refute-the-tiling-formula-on-finite-sets.md)
- [A finite set of Wang tiles tiles the plane iff it tiles every octant](tiling-the-plane-iff-tiling-every-octant.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.1, Definition 2.1, p. 3; Section 2.3, Theorem 2.12, p. 8, and the paragraph after Lemma 2.13, p. 9; Section 5.2, Lemma 5.4, p. 21; Section 6, Theorem 6.1 with its proof and the remark after it, pp. 23–24. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
