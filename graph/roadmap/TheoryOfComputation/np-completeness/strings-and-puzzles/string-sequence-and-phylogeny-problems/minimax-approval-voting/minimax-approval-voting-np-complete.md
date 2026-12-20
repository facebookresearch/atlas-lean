# MINIMAX APPROVAL VOTING is NP-complete

The decision problem MINIMAX APPROVAL VOTING is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

A direct reduction from VERTEX COVER gives the many-one reduction: with one vote approving the two
endpoints of each edge and a committee $S$ of size $k$, the distance to the vote for edge $e$ is
$k + 2 - 2|S \cap e|$, so a bound of $k$ holds exactly when every edge is hit.

Source: LeGrand (2004); LeGrand, Markakis and Mehta (2007); problem as defined by Cygan,
Kowalik, Socała and Sornat (2017).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMAX APPROVAL VOTING belongs to NP](minimax-approval-voting-mem-np.md), and [VERTEX COVER reduces to MINIMAX APPROVAL VOTING](vertex-cover-dec-poly-many-one-red-minim.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MINIMAX APPROVAL VOTING](minimax-approval-voting-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMAX APPROVAL VOTING belongs to NP](minimax-approval-voting-mem-np.md)
- [VERTEX COVER reduces to MINIMAX APPROVAL VOTING](vertex-cover-dec-poly-many-one-red-minim.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)
