# The ground energy of degree-8 bosonic Hamiltonians is undecidable

No algorithm decides, for a polynomial of degree 8 in the positions and momenta of finitely many bosonic modes, whether its lowest energy is below one threshold or above another; the problem is RE-hard.

**Theorem (Chabaud, Joseph, Mehraban and Motamedi).** There are a constant $C$ and a positive polynomial $p$ such that the ground-energy problem $\mathsf{CVLH}^8_{\mathcal H}$ for [polynomial bosonic Hamiltonians](polynomial-bosonic-hamiltonians.md) of degree $8$ with these bounds, with the infimum taken over all states, is $\mathbf{RE}$-hard: every recursively enumerable set $A\subseteq\mathbb N$ reduces to it by a [computable map](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md) that sends members of $A$ to yes instances and non-members to no instances. It is therefore undecidable (Theorem 5.6 of arXiv:2410.04274v3, stated with the bounds of its Definition 5.2).

## Remarks

The source's claims beyond the statement above. Chabaud, Joseph, Mehraban and Motamedi state that the hardness persists when the states are restricted to Fock states, giving an $\mathbf{RE}$-complete problem $\mathsf{CVLH}^8_{\mathcal F}$ (the remark after the proof of Theorem 5.6, p. 80); the source obtains this from its proof of Theorem 5.6. For Gaussian Hamiltonians (degree $2$) the problem is solvable in polynomial time (Theorem 5.1, p. 65), and for degree $4$ over Gaussian states of exponentially bounded energy it is NP-complete (Theorem 5.3, p. 75).

## Depends on

- [Polynomial bosonic Hamiltonians and their ground-energy problems](polynomial-bosonic-hamiltonians.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [m-complete for the recursively enumerable sets](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Many-one reducibility is transitive](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [A bounded-coefficient Hamiltonian for quadratic systems](a-bounded-coefficient-hamiltonian-for-quadratic-systems.md)
- [Polynomials in the number operators have the values of the polynomial as eigenvalues](polynomials-in-number-operators-have-their-values-as-eigenvalues.md)
- [Bounded quadratic Diophantine systems for recursively enumerable sets](bounded-quadratic-diophantine-systems-for-recursively-enumerable-sets.md)
- [The halting problem is undecidable by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Expansion

Check the reduction in the commit message for a single choice of the coefficient bound and gap polynomial that works for every recursively enumerable set. Compare the input conventions with Definition 5.2 of the cited paper.

## Sources

- U. Chabaud, M. Joseph, S. Mehraban and A. Motamedi, *Bosonic quantum computational complexity*, *Quantum* 10, 2110, 2026, doi:[10.22331/q-2026-05-20-2110](https://doi.org/10.22331/q-2026-05-20-2110) (not read; unverified); read in arXiv:2410.04274v3 ([arXiv](https://arxiv.org/abs/2410.04274v3)), whose numbering and pages are used: Theorem 5.6, p. 79, with the bounds of Definition 5.2, p. 64, and for the remarks the remark after the proof of Theorem 5.6, p. 80, Theorem 5.1, p. 65, and Theorem 5.3, p. 75. The source's proof, through Jones's universal representation of degree $4$, gives Hamiltonians of degree $16$ whose coefficients grow with the input; a proof meeting the stated bounds is derived here.
- J. P. Jones, *Three universal representations of recursively enumerable sets*, *The Journal of Symbolic Logic* 43(2), pp. 335–351, 1978, doi:[10.2307/2272832](https://doi.org/10.2307/2272832), cited by Chabaud et al. for the degree-4 equations (not read; unverified).
