# Bit-blasting fixed-width bit-vector formulas

Fix a width $w \ge 1$. Translate a [quantifier-free bit-vector formula](bvformula.md), over terms built from variables, constants, $+$ and bitwise $\wedge$, $\vee$, $\neg$, with equality and unsigned $<$, all interpreted on $\{0,1\}^w$ with arithmetic modulo $2^w$, by representing each term by $w$ propositional variables, addition by a ripple-carry adder circuit, comparison by a comparator circuit, and then converting the circuit to CNF by the Tseitin transformation, with distinct atoms of the circuit given distinct propositional variables. The resulting CNF is satisfiable if and only if the bit-vector formula holds under some assignment of $w$-bit values to its variables.

## Related topics

- [Equisatisfiability of the Tseitin transformation](../../../Logic/propositional-logic/tseitin-transformation/cnf-sat-tseitin-bot-iff.md): for an injective numbering $\iota$ of the atoms, the Tseitin CNF of a proposition $A$, together with the unit clause making the variable $2\iota(\bot)$ false, is satisfiable if and only if $A$ is true under some valuation.

## Sources

- D. Kroening and O. Strichman, *Decision Procedures: An Algorithmic Point of View*, 2nd ed., Springer, 2016, Chapter 6 (Bit Vectors), pp. 135–156; the authors' course slides "Bit-vector flattening" and "Flattening bit-vector arithmetic", <https://www.decision-procedures.org/slides/bit-vectors.pdf>
