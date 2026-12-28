# The threshold gadget for a companion edge

Start with the complete graph on $k\ge 3$ vertices. For each edge $e=vw$, replace it by
a fragment with two new vertices $x_{e,v},x_{e,w}$. Join these by two parallel edges
$f_{e,1},f_{e,2}$, and join $v$ to $x_{e,v}$ by $f_{e,v}$ and $w$ to $x_{e,w}$ by $f_{e,w}$.

Choose an original vertex as the distinguished first vertex for the two parity companions.
In either companion, the gadget $T_e$ consists of the nodes for these four edges and
the nodes for the two new vertices, with the companion colors and adjacencies. Each new vertex
uses the even subsets of its three incident edges. The original endpoint nodes do not belong
to $T_e$.

## Depends on

- [The two parity companions of a multigraph](cfi-companions.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.2, pp. 41–42, Figure 1(a)–(b) and its accompanying construction; pp. 43–44, graph used for Theorem 5.17(2).
