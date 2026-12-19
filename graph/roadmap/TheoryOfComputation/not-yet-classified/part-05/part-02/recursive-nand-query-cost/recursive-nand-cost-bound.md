# Output-specific query bounds for random-order NAND evaluation

Let $d \ge 0$ and let $x$
be an input to the complete binary NAND tree of height $d$, which has $2^d$ leaves. Let
$\mathrm{NAND}_d(x)$ be the value of the tree on $x$ (`nandValue`). Let $c$ choose, at each
internal node, which of its two children is evaluated first, with $c$ drawn uniformly from all
such choices (independent fair coins at the internal nodes). Let $L_d(x, c)$ be the number of
leaves that random-order evaluation of $x$ with choices $c$ reads (`runNand`), and let
$\mathbb{E}_c$ be the expectation over $c$. Let $F_0 = T_0 = 1$, and for every $k \ge 0$ let
$F_{k+1} = 2T_k$ and $T_{k+1} = F_k + T_k/2$. Then the evaluation outputs $\mathrm{NAND}_d(x)$
for every $c$; $\mathbb{E}_c[L_d(x, c)] \le F_d$ when $\mathrm{NAND}_d(x)$ is False and
$\mathbb{E}_c[L_d(x, c)] \le T_d$ when it is True; and $\mathbb{E}_c[L_2(x, c)] \le 3$ for every
input $x$ of the height-two tree.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §8.7, Exercise 8.40(e)–(f), p. 242 (asks to show that the randomized decision tree complexity of the height-two tree is at most 3, and that some randomized decision trees satisfy the recurrence inequalities of part (f)); the source does not describe this algorithm, and the bounds for it are derived here.
