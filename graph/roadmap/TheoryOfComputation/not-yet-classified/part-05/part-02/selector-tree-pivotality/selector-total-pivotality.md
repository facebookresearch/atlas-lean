# Total influence of a complete read-once selector tree

Consider a complete binary selector tree with $d$ levels of routing bits above one level
of bottom bits. Give all node bits independent fair values. Summing the probability that a
flip changes the output over all nodes yields $1+d/2$. Thus every routing level contributes
one half, while the bottom level contributes one.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.25, p. 87, asks for total influence but does not supply its value. The expression $1+d/2$ in the stated height convention and its level contributions are proved here.
