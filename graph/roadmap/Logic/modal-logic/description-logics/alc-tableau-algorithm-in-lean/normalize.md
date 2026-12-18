# Normalize

Polarity-based NNF conversion with an instrumented syntax-tree work counter.
Each node visit and primitive output constructor costs one unit; unary child lookup and
constant child-map construction also cost one unit. Names are unit-cost symbols.
The atom `p` supplies the page's truth and falsity abbreviations.
