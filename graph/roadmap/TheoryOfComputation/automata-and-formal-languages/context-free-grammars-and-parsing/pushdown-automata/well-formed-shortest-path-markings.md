# Well-formed shortest-path markings

Let $G_{\mathcal P}$ be a [pushdown configuration graph](pushdown-configuration-graphs.md) with
input alphabet $A$ and [rank](rank-of-a-pushdown-configuration.md) function $r$. A marking keeps the
vertices and replaces the label $a$ on each selected edge by $\underline a$, leaving all other edges
unchanged. The new alphabet is $A\sqcup\underline A$, where $\underline A$ is a disjoint copy of $A$.

The marking is *well formed* if both conditions hold:

- A selected edge $v\xrightarrow{a}w$ must have $r(v)=n+1$ and $r(w)=n$ for some $n\in\mathbb N$.
- At each $v$ with $0 < r(v) < \infty$, at least one outgoing edge is selected.

There is no obligation to select every equally short choice. The *full marking*
$\widetilde G_{\mathcal P}$ selects exactly the edges that decrease rank by one.

**Reading the marking conditions.** The list in §2.1 of Carayol and Serre uses $E_{\mathcal P}$,
the edge set of the unmarked graph, even for edges with underlined labels. Here we take the full
marking as the reference, as in §3. The last condition in §2.1 is printed for the whole set $W$
of finite-rank vertices. We apply it to $W\setminus W_0$, where $W_0$ is the set of final vertices.
This follows the usage in §3 immediately before Theorem 3: the full marking is well formed, although
it marks no edge out of a vertex of rank zero.

## Depends on

- [Configuration graphs of deterministic real-time pushdown automata](pushdown-configuration-graphs.md)
- [Rank of a pushdown configuration](rank-of-a-pushdown-configuration.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [*Marking Shortest Paths On Pushdown Graphs Does Not Preserve MSO Decidability*](https://arxiv.org/pdf/1510.04000v2), *Information Processing Letters* 116(10), 638–643 (2016), arXiv:1510.04000v2, §2.1, pp. 5–6 (full and partial markings), and §3, pp. 8–9 (introduction to Theorem 3 and its proof).
