# Structured program

The constructors are `skip`; `op i`, the single instruction `i`;
`seq p q`, `p` followed by `q`; `ite a b p q`, which is meant to run `p` when word `a` is at most
word `b` and `q` otherwise; and `loop a b body`, which is meant to repeat `body` while word `a` is
at most word `b`. `Prog.compile` gives their code and `Prog.Exec` their executions.
