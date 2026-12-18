# Longest subsequence that can precede a candidate move

Given a finite rational history in reverse play order, a rational $x$ and a decidable relation
$R$ on rationals, compute the maximum length of a selection that can precede $x$. Successive
selected values, read in play order and followed by $x$, must satisfy $R$. The length is zero
for an empty history. At the newest entry one can skip it or, when it is related to $x$, use it
after an eligible selection from the older history.

## Sources

- Lara Pudwell, [arXiv:2411.17875v5](https://arxiv.org/html/2411.17875v5), 5 March 2026, §2 (ending lengths). Here the bound is queried before appending $x$, for a decidable relation.
