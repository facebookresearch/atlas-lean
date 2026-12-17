# Two-player and team private constraint logic

Constraint logic games are played on graphs whose edges are reversed one at a time under a local inflow condition; this
page defines the two-player version and the team version with private information.

**Definition.** A *constraint graph* is an undirected graph in which every vertex has degree at most $3$ and every edge has a
weight, $1$ for a *red* edge and $2$ for a *blue* edge. A *legal configuration* is an orientation of all edges such that at
every vertex the weights of the edges directed into it add up to at least $2$. A *legal move* reverses a single edge of a legal
configuration and yields a legal configuration.

1. In *two-player constraint logic* every edge is also coloured black or white. An instance is a constraint graph with a legal
   configuration, a white target edge and a black target edge. The players White and Black alternately make a legal move that
   reverses an edge of their own colour, and the question is whether White has a forced win, that is, a strategy under which
   White reverses its target edge before Black can reverse its own.
2. In *team private constraint logic*, for a constant $k$ fixed with the game, the edges are coloured as in 1, two players
   form the White team and one player forms the Black team, and the players move in a fixed round-robin order. In a move, a
   player reverses, by successive legal moves, up to $k$ edges of its colour. Each player has a target edge and sees the
   orientations of a given set of edges, which contains the edges of its colour and the edges sharing a vertex with them. An
   instance is a constraint graph with a legal configuration, the colours, the targets and the visibility sets, and the
   question is whether the White team has a forced win: strategies for the two White players, each depending only on what
   that player sees, under which some White player reverses its target edge before the Black player reverses its own.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62), read in this LIPIcs version, whose numbering and page numbers are used here: Appendix A.1, pp. 62:40–62:41. The source describes these games in prose, after Demaine and Hearn (2008) and Hearn and Demaine (2009); reading a move of team private constraint logic as up to $k$ successive legal moves, and a team strategy as one in which each White player acts only on what it sees, is this page's.
