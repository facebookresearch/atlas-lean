# Rule

A pushdown rule pops `pop` at `source`, changes control to `target`, and pushes `push`
with its first symbol becoming the new top. An empty word simply pops the symbol.
