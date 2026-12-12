# Specified arcs followed by gaps

Let `0 < a`, let `P` be a finite set of present arcs and
let `I ⊆ P` be a set of `k` specified arcs. Under independent uniform starting points, all the
specified arcs are followed by a gap among the present arcs with probability
`ENNReal.ofReal (1 - k a) ^ (|P| - 1)`, that is $(1 - k a)^{|P| - 1}$ when $k a \le 1$ and `0`
when $k a > 1$ and $|P| \ge 2$. For `I = ∅` the event is certain.
