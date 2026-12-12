# Rational-weighted paths

Let `atoms` be a list of rational difference
atoms on the variables `Fin n`, each atom `a = (x, y, c)` standing for
`x - y ≤ c`. A list `p` of such atoms is a rational-weighted path in `atoms`
from `s` to `t` when every entry of `p` belongs to `atoms`, consecutive entries
match head-to-tail, and either `p` is empty and `s = t`, or the first entry
starts at `s` and the last entry ends at `t`. This mirrors
`Cslib.Algorithms.Lean.BellmanFord.IsWeightedPath` for integer-weighted
edges.
