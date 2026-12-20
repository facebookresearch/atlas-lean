# Optimal expected queries for Boolean disjunction

Take $n$ independent input bits,
each true with probability $0\lt p\le1$. A deterministic binary decision tree must return
true exactly when some input bit is true. Count the distinct coordinates queried on the
input actually received. Every exact tree has expected count at least
$(1-(1-p)^n)/p$, and a tree that stops upon reading its first true bit attains this bound.
Repeated or unnecessary queries are permitted in the lower bound.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Example 8.65, p. 231, gives the optimal biased OR cost $(1-(1-p)^n)/p$; Exercise 8.39(a), p. 242, asks for its calculation. The distinct-query lower bound with repeated or unnecessary inspections allowed and attainment by first-true stopping, including $p=1$, are proved here.
