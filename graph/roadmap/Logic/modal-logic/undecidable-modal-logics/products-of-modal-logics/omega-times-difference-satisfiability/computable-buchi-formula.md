# The Büchi formula is computable and has modal depth four

Use the natural-number coding of pairs $(\mathcal M,\ell)$ of the [Büchi problem](buchi-problem-for-counter-machines.md), where $\mathcal M=(Q,q_{\mathsf{init}},n,\Delta,H)$ is a [counter machine](counter-machines-given-by-labelled-transitions.md) and $\ell\in Q\setminus H$. Use any coding of [bimodal formulas](../products-of-linear-orders-and-difference-frames.md) over $P_0,P_1,\ldots$ by natural numbers with computable encoding, validity test and decoding. Fix a computable assignment of distinct variables to the grid, counter and state symbols, and computable orders and bracketings for the finite conjunctions and disjunctions.

There is a total computable function on $\mathbb N$ that sends the code of each such pair to the code of its [formula $\psi_{\mathcal M,\ell}$](buchi-formula-of-a-counter-machine.md) and every other input to the code of $P_0\wedge\neg P_0$.

For every valid pair, the greatest number of nested modalities in $\psi_{\mathcal M,\ell}$ is exactly four. With $s=|Q|$ and $r=|\Delta|$, its syntax tree has size

$$
\Theta\bigl(s^2+n+r(s+n)\bigr),
$$

with absolute upper and positive lower constants. Count one node per variable occurrence, negation, binary conjunction or diamond after expanding all abbreviations without sharing or simplification. Use the [forward grid conventions](forward-grid-formula.md), expressing disjunction by De Morgan's law, implication by $A\to B:=\neg(A\wedge\neg B)$ and equivalence by the conjunction of the two implications. An empty conjunction denotes $\top:=\neg(P_0\wedge\neg P_0)$.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [The Büchi problem for counter machines](buchi-problem-for-counter-machines.md)
- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The forward grid formula](forward-grid-formula.md)
- [The formula ψ of a counter machine and a state](buchi-formula-of-a-counter-machine.md)

## Proof depends on

- [The counter formulas](counter-formulas.md)
- [The counter operation formulas](counter-operation-formulas.md)
- [The formula φ of a counter machine](emulation-formula-of-a-counter-machine.md)
- [Turing computable equals recursive](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Expansion

The remaining results are computability of the finite syntax constructors on codes and uniform bounds on the size and modal depth of the counter and emulation formulas.

## Sources

The computability and syntax bounds are derived here. For the machine and formula conventions of the linked pages only: C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016, Section 8.1, pp. 104–106, Section 8.3.1, pp. 116–120, and Section 8.3.2, p. 125 (not read; unverified).
