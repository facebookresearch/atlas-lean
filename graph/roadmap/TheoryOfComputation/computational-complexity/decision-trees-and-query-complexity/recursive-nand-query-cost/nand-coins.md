# Internal-node bits for complete NAND trees

An element of `NandCoins d` assigns one bit
to each internal node of the complete binary NAND tree of height $d$: for $d = 0$ there is no
internal node, and for height $k+1$ it is a bit for the root together with an element of
`NandCoins k` for each of the two subtrees. In `runNand` the bit at a node chooses which child
is evaluated first, and `recursive_nand_cost_bound` averages over all elements with equal
weight.

## Sources

- introduced here, for R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §8.7, Exercise 8.40(d–f), p. 242, which asks for randomized decision trees computing $\mathrm{NAND}^{\otimes d}$ and does not describe this one.
