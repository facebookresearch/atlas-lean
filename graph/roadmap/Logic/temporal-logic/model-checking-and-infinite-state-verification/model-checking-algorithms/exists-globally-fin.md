# Exists Globally Fin

Compute the fair existential-globally set by bounded finite reachability. For each state,
search for a reachable component of the induced graph with an internal edge and a vertex from
each fairness set. This implementation tests reachability by finite fixed points rather than
using a linear-time SCC decomposition.
