# Conjecture holds

Resolved true: Holds. Gyarfas (1992) proved chi <= 2k+2 for graphs with at most k odd cycle
lengths, with equality iff G contains K_{2k+2}. The equality case follows from his 2-connected
result applied to a (2k+2)-critical subgraph. The Lean statement is over arbitrary (possibly
infinite) vertex types; it follows by de Bruijn-Erdos compactness, because finite subgraphs
inherit a subset of the odd cycle lengths. The ncard <= k form is fine: with fewer lengths both
sides of the iff are false, since K_{2k+2} has k odd cycle lengths. Identical to upstream, which
links a Lean proof. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Erdos Problems #58, https://www.erdosproblems.com/58; A.
Gyarfas, Graphs with k odd cycle lengths, Discrete Math. 103 (1992) 41-48,
https://www.erdosproblems.com/latex/58; formal-conjectures erdos_58,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/58.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem58`.
