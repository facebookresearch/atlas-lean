# Barrington–Immerman–Straubing: uniform AC⁰ is first-order logic

A language of nonempty binary words is recognized by a DLOGTIME-uniform family of constant-depth polynomial-size circuits with unbounded fan-in AND and OR gates exactly when it is first-order definable with order, BIT and the input predicate; with majority quantifiers the same holds for uniform TC0.

**Theorem (Barrington, Immerman and Straubing, 1990).** View a nonempty word $w = w_1 \cdots w_n \in \{0, 1\}^+$ as the finite structure with universe $\{1, \dots, n\}$, the unary input predicate $X = \{i : w_i = 1\}$, the order $<$ and the predicate $\mathrm{BIT}(i, j)$, true when bit $j$ of the binary expansion of $i$ is $1$ (with the source's convention for the numbering of positions). Circuits have unbounded fan-in AND and OR gates and NOT gates; a family $(C_n)$ is DLOGTIME-uniform if its direct connection language (gate types and wiring, with gates named in binary) is decidable by a random-access Turing machine in time $O(\log n)$. The majority quantifier $\mathrm M x\, \varphi(x)$ holds iff strictly more than half of the positions satisfy $\varphi$. (i) A language $L \subseteq \{0,1\}^+$ is in DLOGTIME-uniform $\mathrm{AC}^0$ if and only if $L$ is definable by a first-order sentence over $X$, $<$ and $\mathrm{BIT}$ (Section 9, Theorem 9.1). (ii) $L$ is in DLOGTIME-uniform $\mathrm{TC}^0$ if and only if it is definable in first-order logic over $X$, $<$ and $\mathrm{BIT}$ extended with majority quantifiers (Section 9); in that logic $\mathrm{BIT}$ is definable from $<$, so it may be dropped (Section 11, Theorem 11.2). The empty word is excluded; it can be handled separately by the convention that structures may have an empty universe.

## Expansion

From a first-order sentence one builds a circuit family by replacing each quantifier with an $n$-ary OR or AND gate, each negation by a NOT gate, and each atom by a constant or an input gate; the family is DLOGTIME-uniform because gate types and wiring are computable from binary gate names in logarithmic time using $\mathrm{BIT}$. Conversely, the direct connection language of a uniform circuit family is described with $\mathrm{BIT}$-arithmetic on tuples of positions, and the value of the output gate is expressed by formulas of quantifier depth proportional to the circuit depth. The input predicate is essential: without it all words of the same length would be indistinguishable. Majority over tuples of positions reduces to unary majority in the presence of $\mathrm{BIT}$.

Key unstated prerequisites needed before this node is ready for formalization:

- DLOGTIME uniformity via direct connection languages
- Arithmetic on positions with order and BIT
- Majority quantifiers and threshold gates

## Depends on

None.

## Proof depends on

None.

## Sources

- D. A. M. Barrington, N. Immerman and H. Straubing, "On uniformity within $\mathrm{NC}^1$", Journal of Computer and System Sciences 41(3) (1990), 274–306, [doi:10.1016/0022-0000(90)90022-D](https://doi.org/10.1016/0022-0000%2890%2990022-D) (Section 9, Theorem 9.1; Section 11, Theorem 11.2).
