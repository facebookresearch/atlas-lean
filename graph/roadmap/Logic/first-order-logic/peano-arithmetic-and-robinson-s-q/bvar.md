# Bound variable as an arithmetic term

In a context with $n$ bound variables, the bound variable $x_i$, for $i < n$, as a term of the language
of arithmetic with no free variables.

## Remarks

Bound positions are counted from the outside: in a context of length $n$, position $0$ is the outermost when $n>0$. Adding a binder assigns it the new highest position.

## Sources

- [`Cslib.Logic.FOL.Arithmetic.bvar`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L105-L106), the formal definition.
