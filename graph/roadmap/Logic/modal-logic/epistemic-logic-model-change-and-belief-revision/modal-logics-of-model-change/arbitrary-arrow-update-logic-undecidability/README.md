# Undecidability of arbitrary arrow update logic

For a finite set of at least six agents, satisfiability for [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md) over all Kripke models is co-r.e.-hard, and hence undecidable: a formula built from a finite set of tile types is satisfiable exactly when the tile types tile the plane $\mathbb Z \times \mathbb Z$. With common knowledge and at least five agents, a formula built from a Turing machine reduces both the halting problem and its complement to validity, so the valid formulas are neither recursively enumerable nor co-recursively enumerable. Whether satisfiability without common knowledge is co-recursively enumerable is left open in the first source. The bounds on the number of agents are those under which the sources carry out their proofs; the second source remarks that its proof could be modified to use one agent.

- [Satisfiability of arbitrary arrow update logic is co-r.e.-hard](satisfiability-co-re-hard.md)
- [Satisfiability of arbitrary arrow update logic is undecidable](satisfiability-undecidable.md)
- [The valid formulas of arbitrary arrow update logic with common knowledge are neither r.e. nor co-r.e.](validities-neither-re-nor-co-re.md)
- [The tiling problem reduces to satisfiability of arbitrary arrow update logic](tiling-reduces-to-satisfiability.md)
- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [A tiling of the plane makes the tiling formula satisfiable](tiling-gives-model.md)
- [States two b-steps from a state satisfying the grid formula are indistinguishable from it](two-b-steps-indistinguishable.md)
- [States reached by double b-steps from a state satisfying the grid formula are indistinguishable from it](b-b-closure-indistinguishable.md)
- [States reached by double b-steps from a model of the grid conditions satisfy the grid formula](b-b-closure-satisfies-grid-formula.md)
- [A satisfiable tiling formula gives a tiling of the plane](model-gives-tiling.md)
- [Validity in arbitrary arrow update logic with common knowledge encodes halting and non-halting](validity-encodes-halting.md)
- [Turing machines with a start state and an end state](turing-machines-with-an-end-state.md)
- [Halting of a Turing machine from the blank tape](halting-from-the-blank-tape.md)
- [Compiling partial recursive codes to blank-tape machines with a nonrecurring start state](blank-tape-halting-reduction.md)
- [The arbitrary arrow update formula with common knowledge of a Turing machine](turing-machine-formula.md)
- [Primitive recursive reductions of blank-tape halting and its complement to AAULC validity](computable-machine-formulas.md)
- [The formula of a Turing machine is satisfiable](turing-machine-formula-satisfiable.md)
- [In models of the formula of a Turing machine, common knowledge of not ending holds exactly when the machine does not halt](common-knowledge-of-not-ending.md)

## Sources

H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, [doi:10.1016/j.tcs.2017.07.018](https://doi.org/10.1016/j.tcs.2017.07.018) ([accepted manuscript](https://livrepository.liverpool.ac.uk/3008920/); an earlier version is [arXiv:1609.05686v1](https://arxiv.org/abs/1609.05686v1)): Sections 2 and 3, Theorem 1, and the concluding section.

L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", *TARK 2017*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, [doi:10.4204/EPTCS.251.27](https://doi.org/10.4204/EPTCS.251.27) ([arXiv:1707.08754v1](https://arxiv.org/abs/1707.08754v1)): Sections 2 to 5, Theorem 1 and Corollaries 1 and 2.
