# Complementary ballots detect neutrality of three unanimous comparison rules

Record each voter's preferences along a directed triangle by three bits. A triple is a
strict ranking exactly if the bits are not all equal. Each comparison uses its own rule
on the column of votes, and each rule returns a unanimous vote unchanged. If valid votes
always give a valid outcome, the three rules coincide and reversing all votes reverses
the answer. In fact these two conclusions are equivalent to validity just on probes with
one constant column and the other two complementary, in cyclic order.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 2.51(a), p. 65, which asks why universal existence of a Condorcet winner forces the three unanimous pairwise rules to agree. The equivalence for the smaller family of complementary-ballot probes and the self-duality conclusion are proved here.
