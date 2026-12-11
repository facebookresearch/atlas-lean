# Constant fitness: the steps are the exact flow

If `f q = g` for every state `q`, then for
every `p` in the simplex, `t ↦ expStep f t p` solves the replicator equation for `f` (and starts
at `p` by `expStep_zero`).
