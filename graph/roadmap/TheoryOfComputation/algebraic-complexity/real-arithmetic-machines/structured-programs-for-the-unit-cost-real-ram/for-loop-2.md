# Counting loop rule

Let `I t` be predicates on memories, for natural numbers `t`, and let
word `i` differ from words `lim` and `one`. Suppose that for every `t < N`, `body` started on a
memory satisfying `I t` in which words `i`, `lim` and `one` hold `t`, the real number `N - 1` and
`1` ends within `C` instructions on a memory `m'` in which these words still hold `t`, `N - 1` and
`1` and such that `m'` with word `i` set to `t + 1` satisfies `I (t + 1)`. Then
`Prog.forLoop i lim one body`, started on a memory `mem` in which words `lim` and `one` hold
`N - 1` and `1` and such that `mem` with word `i` set to `0` satisfies `I 0`, ends within
`N * (C + 3) + 2` instructions on a memory satisfying `I N` in which words `i`, `lim` and `one`
hold `N`, `N - 1` and `1`.
