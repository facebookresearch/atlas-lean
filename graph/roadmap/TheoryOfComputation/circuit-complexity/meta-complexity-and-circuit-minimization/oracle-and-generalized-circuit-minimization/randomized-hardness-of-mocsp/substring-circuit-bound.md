# Circuit complexity of a substring

There is a universal constant $c\ge1$ such that for every nonempty binary string $T$ and every nonempty contiguous substring $S$ of $T$,

$$
\mathrm{CC}(f_S)\le \mathrm{CC}(f_T)+c\log_2 |T|.
$$

For a string $U$, append zeros on the right up to the least power of two at least $|U|$. This gives the truth table of $f_U$ in lexicographic input order. Here $\mathrm{CC}$ counts gates in an ordinary Boolean circuit, not wires in an oracle circuit.

## Depends on

- [Circuit complexity of a Boolean function and truth tables](../../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Truth Table](../../../minimum-circuit-size-problem/truth-table.md)

## Proof depends on

- [Size of the ripple-carry adder](../../../ripple-carry-adder/ripple-carry-adder-size.md)
- [Sum bits of the ripple-carry adder](../../../ripple-carry-adder/ripple-carry-adder-sum.md)

## Sources

- Cody D. Murray and R. Ryan Williams, [“On the (Non) NP-Hardness of Computing Circuit Complexity”](https://theoryofcomputing.org/articles/v013a004/v013a004.pdf), *Theory of Computing* 13(4), 2017, §2, “Encoding MCSP” and Lemma 2.3, pp. 7–8.
