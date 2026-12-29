# The circuit complexity of a substring of a truth table

A block of consecutive bits of a truth table costs at most logarithmically many more gates than the whole table.

For a binary string $T$, let $k \ge 0$ be the least integer with $2^k \ge |T|$, and let $f_T : \{0,1\}^k \to \{0,1\}$ be the Boolean function whose [truth table](circuit-complexity-of-a-boolean-function.md) is $T$ followed by $2^k - |T|$ zeros. Write $\mathrm{CC}(T)$ for $\mathrm{CC}(f_T)$, the least number of gates of a circuit computing $f_T$.

**Lemma (Murray and Williams).** There is a constant $c \ge 1$ such that for every nonempty binary string $T$ and every string $S$ of consecutive bits of $T$, $\mathrm{CC}(f_S) \le \mathrm{CC}(f_T) + c \log |T|$.

## Depends on

- [Circuit complexity of a Boolean function and truth tables](circuit-complexity-of-a-boolean-function.md)

## Proof depends on

- [Size of the ripple-carry adder](../circuit-constructions-and-gate-bases/ripple-carry-adder/ripple-carry-adder-size.md)
- [Sum bits of the ripple-carry adder](../circuit-constructions-and-gate-bases/ripple-carry-adder/ripple-carry-adder-sum.md)
- [Gate count for strict comparison](../circuit-constructions-and-gate-bases/binary-greater-than/size-binary-greater-than.md)
- [The comparator decides strict numerical order](../circuit-constructions-and-gate-bases/binary-greater-than/binary-greater-than-computes.md)

## Expansion

A good expansion adds a page for addition circuits of linear size over the De Morgan basis of the [circuit-complexity page](circuit-complexity-of-a-boolean-function.md), the adders that the source's proof calls folklore (p. 8).

## Sources

- Cody D. Murray and R. Ryan Williams, *On the (Non) NP-Hardness of Computing Circuit Complexity*, Theory of Computing 13, article 4, pp. 1–22, 2017, <https://doi.org/10.4086/toc.2017.v013a004> (CC BY): the function $f_T$ and $\mathrm{CC}(T)$ (§2, p. 7) and Lemma 2.3 with its proof (p. 8). The paper credits the lemma to R. Ryan Williams, *Natural proofs versus derandomization*, SIAM Journal on Computing 45(2), 2016, its reference [26] (not read; unverified).
