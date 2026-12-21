# Recursive NAND value

A height-$0$ input is a bit $b$, and its value is
$\mathrm{NAND}_0(b) = b$. A height-$(d+1)$ input is a pair $(x, y)$ of height-$d$ inputs, and
its value is $\mathrm{NAND}_{d+1}(x, y) = \neg(\mathrm{NAND}_d(x) \wedge \mathrm{NAND}_d(y))$,
which is False precisely when both children evaluate to True.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 8.40, p. 242, defines binary NAND and asks about its iterates. The recursive evaluator, including the height-zero convention, is defined here.
