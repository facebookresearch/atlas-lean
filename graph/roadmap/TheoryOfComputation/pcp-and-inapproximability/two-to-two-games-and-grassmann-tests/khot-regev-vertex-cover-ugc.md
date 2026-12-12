# Khot–Regev: vertex cover is UG-hard to approximate within 2 − ε

Khot and Regev showed that the Unique Games Conjecture implies that minimum vertex cover is NP-hard to approximate within any constant factor less than 2, and within k minus epsilon on k-uniform hypergraphs.

**Theorem (Khot–Regev, 2008).** Assume the Unique Games Conjecture. Then:

1. for every $\varepsilon \in (0, 1/4)$ it is $\mathrm{NP}$-hard, given a graph $G = (V, E)$, to distinguish the case that $G$ has a vertex cover of size at most $(1/2 + \varepsilon)|V|$ from the case that every vertex cover of $G$ has size at least $(1 - \varepsilon)|V|$; consequently, for every $\eta \in (0, 1)$ it is $\mathrm{NP}$-hard to approximate minimum vertex cover within a factor $2 - \eta$ (take $\varepsilon$ with $(1 - \varepsilon)/(1/2 + \varepsilon) > 2 - \eta$);
2. for every integer $k \ge 2$ and every $\eta \in (0, 1)$ it is $\mathrm{NP}$-hard to approximate minimum vertex cover in $k$-uniform hypergraphs within a factor $k - \eta$.

## Expansion

The reduction starts from a Unique Games instance with completeness close to $1$ and replaces every vertex by a copy of the cube $\{0,1\}^R$ weighted by a $p$-biased product measure, with edges (respectively hyperedges) between cubes reflecting the unique constraints, so that independent sets correspond to families of sets of large $p$-biased measure.

For graphs, $p$ is slightly below $1/2$. Completeness: a good labeling yields dictator-based independent sets of measure close to $1/2$, hence vertex covers of measure close to $1/2$. Soundness: an independent set of measure noticeably above zero forces, by Friedgut's junta theorem for $p$-biased measures, functions close to juntas, whose influential coordinates decode a labeling satisfying many constraints, contradicting soundness of the Unique Games instance; hence every cover has measure close to $1$.

For $k$-uniform hypergraphs, Khot–Regev §4 take $p = 1 - 1/k - \varepsilon$. A hyperedge consists of $k$ points of the cubes of $k$ constrained vertices whose sets have empty intersection after relabeling by the constraints. Completeness: a good labeling yields dictator families $\{S : i \in S\}$ of measure $p$, close to $1 - 1/k$, that contain no hyperedge, so the complementary cover has measure close to $1/k$. Soundness: an independent set of measure at least a small constant contains, for most constraints, families with an influential coordinate of bounded junta size (depending on $k$ and $\varepsilon$), which decode a good labeling; so in the no case every independent set has measure below a small constant and every cover has measure close to $1$. The ratio of the two cover measures tends to $k$. The weighted instances are converted to unweighted hypergraphs (and graphs) by replacing each vertex with a number of copies proportional to its weight, which preserves the gap up to an arbitrarily small loss.

Key unstated prerequisites needed before this node is ready for formalization:

- The Unique Games Conjecture with near-perfect completeness.
- Friedgut's junta theorem for $p$-biased product measures, with the bias $p = 1 - 1/k - \varepsilon$ for hypergraphs.
- Weighted-to-unweighted conversion and gap-preserving reductions from vertex cover gaps to approximation factors.

## Depends on

- [The Unique Games Conjecture](../pcp-constructions/the-unique-games-conjecture.md)

## Proof depends on

- [The Unique Games Conjecture](../pcp-constructions/the-unique-games-conjecture.md)

## Sources

- S. Khot and O. Regev, "Vertex cover might be hard to approximate to within 2 − ε", Journal of Computer and System Sciences 74(3) (2008), 335–349, [doi:10.1016/j.jcss.2007.06.019](https://doi.org/10.1016/j.jcss.2007.06.019) (main theorems for graphs and hypergraphs; §4 for the hypergraph reduction with bias $1 - 1/k - \varepsilon$ and its junta analysis).
