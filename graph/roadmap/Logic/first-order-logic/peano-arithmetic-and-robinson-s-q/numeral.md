# Numerals

The numeral $\underline{n}$ of a natural number $n$ is the closed term obtained from $0$ by $n$
applications of $S$: $\underline{0} = 0$ and $\underline{n + 1} = S \, \underline{n}$.

## Remarks

This is the recursive construction of syntax. Its interpretation is the separate [value-of-a-numeral theorem](realize-numeral.md).

## Sources

- [`Cslib.Logic.FOL.Arithmetic.numeral`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L100-L102), the formal definition.
