# NAND evaluation in a chosen order

Given an input $x$ to the complete binary NAND tree
of height $d$ and bits $c$ (`NandCoins d`), return a Boolean value and the number of leaves
read. At height $0$ the value is the input bit and one leaf is read. At height $k+1$ the root's
bit chooses which child is evaluated first: the first component of the input pair when the bit
is true, the second when it is false. If that child's evaluation returns False, return True
with its leaf count; otherwise evaluate the other child and return the negation of the value
it returns, with the two leaf counts added.

## Sources

- introduced here, for R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §8.7, Exercise 8.40(d–f), p. 242, which asks for randomized decision trees computing $\mathrm{NAND}^{\otimes d}$ and does not describe this one.
