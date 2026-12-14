# For a forest, the matching polynomial is the characteristic polynomial

If `G` is a
forest (`G.IsAcyclic`) on a finite vertex type, then `G.matchingPolynomial` equals the
characteristic polynomial `det (X • 1 - A)` of the adjacency matrix `A = G.adjMatrix ℤ`.
