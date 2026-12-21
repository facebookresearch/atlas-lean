# Loop rule

Let `I t` be predicates on memories, for natural numbers `t`. Suppose that
for every `t < N`, every memory `mem` satisfying `I t` passes the test `mem a ≤ mem b` and `body`
started on `mem` ends within `C` instructions on a memory satisfying `I (t + 1)`, and that every
memory satisfying `I N` fails the test. Then `Prog.loop a b body` started on a memory satisfying
`I 0` ends within `N * (C + 2) + 1` instructions on a memory satisfying `I N`.
