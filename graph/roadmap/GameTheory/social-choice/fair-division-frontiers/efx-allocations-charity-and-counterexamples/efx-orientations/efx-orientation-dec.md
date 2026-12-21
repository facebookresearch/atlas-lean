# EFX orientation with two edge weights

For a fixed natural number $h$, decode the input
using `BitstringEncoding` for `ℕ × List (ℕ × ℕ × Bool)`: an agent count $n$ and a list of triples
$(a,b,t)$ with binary endpoints and a one-bit flag. Each list position is a good, an edge with
distinct endpoints $0 \le a,b < n$. No unordered pair may occur twice. Decoding failures and
invalid graphs are rejected.

Both endpoints value an edge at $h$ if its flag is true and at $1$ otherwise. Each agent's value
$v_i$ for a bundle is the sum of the weights of its incident edges in the bundle. Accept exactly
when all edges can be partitioned into bundles $X_i$ so that each edge goes to an endpoint and
$v_i(X_i) \ge v_i(X_j \setminus \{g\})$ for all agents $i,j$ and every $g \in X_j$. An empty edge
list is accepted even if $n=0$.

The endpoint map and valuation profile follow `exists_graphical_not_efx_orientation` in
`MathlibExt.GameTheory.FairDivision.EFXGraphicalValuations`. The input fixes both: the map must
recover the listed endpoints, and the profile must give the specified sums on all bundles.

## Sources

- [G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *EFX Allocations on Graphs* (§2 and §3, Definition 1 and proof of Theorem 2, pp. 3–6)](<https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/fair-allocations-on-graphs.pdf>).
