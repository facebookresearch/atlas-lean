# Vertex minor chi bounded holds

Resolved true: Holds. Davies proves Geelen's conjecture that every proper vertex-minor-closed
class of graphs is chi-bounded. Encoding checked: local complementation toggles exactly the
edges among distinct neighbours of v, vertex minor is an induced subgraph of a locally
equivalent graph via an injective map, and closure implies isomorphism- and instance-invariance.
Proper means some finite graph is excluded; chi-bounded means a colouring with f(k) colours
whenever cliques have size <= k. An arbitrary f can be made monotone, and k=0 forces an empty
vertex set. This is the standard notion. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: J. Davies, Vertex-minor-closed classes
are chi-bounded, Combinatorica 42 (2022) 1049-1079 (DOI 10.1007/s00493-021-4767-3, confirmed via
Crossref), https://arxiv.org/abs/2008.05069. Moved from
`OpenConjectures/GraphTheory/AreVertexMinorClosedClassesChiBounded`.
