# Circuit Complexity Specification

A bundle, for `n` inputs, of two functions,
a correspondence and a formula predicate over single-output circuits in the De Morgan
signature `Boolean.signature` (binary AND, binary OR, NOT and the two constants) with
`Boolean.interpretation`. `complexityOn S f` is the gate count of some circuit that computes `f`
on the inputs in `S`, and no such circuit has fewer gates; `complexity f` is the same for
circuits computing `f` on all inputs. `truthTableEquiv` is a bijection from Boolean functions of
`n` inputs to strings of length `2 ^ n`, equal to `truthTable`. `formula c` holds exactly when
every operation gate of `c` has fan-out one (`IsFormula`), and `formulaLeafSize` of a formula
equals `leafSize`.
