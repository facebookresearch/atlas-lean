# Directed Expansion Predicates

The four predicates in the directed expansion definition family: `IsSparseCut` is a
predicate on vertex subsets marking directed `φ`-sparse cuts, `IsExpander` is the proposition
that the whole graph has no sparse cut, `IsExpanderWithTerminals` is a predicate on terminal
edge subsets `F` saying the graph expands relative to `F`, and `IsExpandingTerminalSet` is a
predicate on edge subsets `F` saying `F` itself is `φ`-expanding. This record only stores
these fields; `directedPhiExpansionDefinitions` specifies their values.
