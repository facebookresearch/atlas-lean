# Social cost of a diameter-$d$ equilibrium is at most $3d$ times optimal

In the local
connection game with edge price $\alpha \ge 0$ on a finite vertex set, let $s$ be a pure Nash
equilibrium whose graph has diameter at most $d$. For every profile $s'$, the social cost of $s$
is at most $3d$ times the social cost of $s'$, both in the extended nonnegative reals, where a
profile whose graph is disconnected has infinite social cost.

Here each vertex $u$ buys links to a set $s_u$ of other vertices; two vertices are adjacent in
the graph of $s$ if either buys the link to the other; vertex $u$ pays
$\alpha |s_u| + \sum_v d(u, v)$, where $d$ is the distance in that graph, infinite between
vertices in different components; the social cost of $s$ is the sum of the vertices' costs; and
$s$ is a pure Nash equilibrium if no vertex lowers its cost by changing its own set, the other
sets held fixed.

Source's version: the source bounds the social cost of an equilibrium whose graph has diameter
$d$ by a constant times $d$ times the least social cost.

## Sources

- derived here, for Lemma 19.4 of É. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), Chapter 19, doi:10.1017/CBO9780511800481.021 (published version, not read), read as posted by É. Tardos, with its numbering: Section 19.2.3, Lemma 19.4 and its proof, which is stated there with the factor $O(d)$.
- A. Fabrikant, A. Luthra, E. Maneva, C. H. Papadimitriou and S. Shenker, "On a network creation game", *Proceedings of the Twenty-Second Annual Symposium on Principles of Distributed Computing* (2003), 347–351, doi:10.1145/872035.872088 (not read).
