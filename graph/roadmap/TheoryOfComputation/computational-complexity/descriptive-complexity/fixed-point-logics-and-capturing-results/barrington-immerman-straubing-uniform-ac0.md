# Barrington–Immerman–Straubing: uniform AC⁰ is first-order logic

A language of nonempty binary words is recognized by a DLOGTIME-uniform family of constant-depth polynomial-size circuits with NOT gates and with AND and OR gates of unbounded fan-in exactly when it is first-order definable with order, BIT and the input predicate; with majority quantifiers the same holds for uniform TC0.

**Theorem (Barrington, Immerman and Straubing, 1990).** View a nonempty word $w = w_1 \cdots w_n \in \{0, 1\}^+$ as the finite structure with universe $\{1, \dots, n\}$, the unary input predicate $X = \{i : w_i = 1\}$, the order $<$ and the predicate $\mathrm{BIT}(i, j)$, true when bit $j$ of the binary expansion of $i$ is $1$ (with the source's convention for the numbering of positions). Circuits have unbounded fan-in AND and OR gates and NOT gates; a family $(C_n)$ is DLOGTIME-uniform if its direct connection language (gate types and wiring, with gates named in binary) is decidable by a random-access Turing machine in time $O(\log n)$. The majority quantifier $\mathrm M x\, \varphi(x)$ holds iff strictly more than half of the positions satisfy $\varphi$. (i) A language $L \subseteq \{0,1\}^+$ is in DLOGTIME-uniform $\mathrm{AC}^0$ if and only if $L$ is definable by a first-order sentence over $X$, $<$ and $\mathrm{BIT}$ (Section 9, Theorem 9.1). (ii) $L$ is in DLOGTIME-uniform $\mathrm{TC}^0$ if and only if it is definable in first-order logic over $X$, $<$ and $\mathrm{BIT}$ extended with the majority quantifier $\mathrm M$ (Section 9). If a majority quantifier over pairs of positions is allowed as well, which is true iff strictly more than half of the pairs $(x, y)$ satisfy $\varphi(x, y)$, then $\mathrm{BIT}$ is definable from $<$ and may be dropped (Section 11, Theorem 11.2). With the quantifier $\mathrm M$ over single positions alone, $\mathrm{BIT}$ has to be kept. The empty word is excluded; it can be handled separately by the convention that structures may have an empty universe.

## Expansion

From a first-order sentence one builds a circuit family by replacing each quantifier with an $n$-ary OR or AND gate, each negation by a NOT gate, and each atom by a constant or an input gate; the family is DLOGTIME-uniform because gate types and wiring are computable from binary gate names in logarithmic time using $\mathrm{BIT}$. Conversely, the direct connection language of a uniform circuit family is described with $\mathrm{BIT}$-arithmetic on tuples of positions, and the value of the output gate is expressed by formulas of quantifier depth proportional to the circuit depth. The input predicate is essential: without it all words of the same length would be indistinguishable. Majority over tuples of positions reduces to unary majority in the presence of $\mathrm{BIT}$; this reduction uses $\mathrm{BIT}$ and does not remove it.

Without $\mathrm{BIT}$ the quantifier $\mathrm M$ is too weak for uniform $\mathrm{TC}^0$. Consider words $0^n$. On these every formula with $<$ and $\mathrm M$ is equivalent to a formula of Presburger arithmetic in its free variables and $n$. This is shown by induction. For $\mathrm M y\, \varphi(\bar x, y)$, quantifier elimination for Presburger arithmetic splits the set of the $y$ with $\varphi(\bar x, y)$ into boundedly many intervals restricted by congruences; the numbers of their elements, and hence the comparison of twice the sum of these numbers with $n$, are again definable in Presburger arithmetic. So the sets of lengths $n$ defined by such sentences are ultimately periodic. With $\mathrm{BIT}$, a sentence can say that $n$ is a power of two, by saying that exactly one bit of the last position is $1$, and the powers of two are not ultimately periodic. The source conjectures that majority over pairs cannot be replaced by $\mathrm M$ without $\mathrm{BIT}$; this argument confirms it.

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
