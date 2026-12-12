# PRCode

Primitive recursive presentations of arity `n`, as syntax trees: `zero` (arity `0`), `succ`
(arity `1`), the projection `get i` (arity `n`), the composition `comp f g` of `f` of arity `n`
with `g i` of arity `m` (arity `m`), and the primitive recursion `prec f g` with base `f` of
arity `n` and step `g` of arity `n + 2` (arity `n + 1`). `PRCode.denote` gives their meaning,
recursing on the first argument. Different presentations of the same function are different
elements of `PRCode n`.
