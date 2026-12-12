# Saturate Edges

Compute the edge closure of an automaton for rules with at most two pushed symbols.
Closure and duplicate suppression require `LawfulBEq` on controls, auxiliary states, and stack
symbols: each Boolean equality test must agree with Lean equality. The executable accepts raw
`BEq` instances but does not guarantee either property without these laws.

Input and output are lists, and output order is unspecified. Rules with longer words are ignored;
use `saturateArbitraryEdges` for a list with arbitrary push lengths.
