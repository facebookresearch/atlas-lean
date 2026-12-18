# Copy variables for eliminating concatenation

Replace each variable by an ordered list of fresh variables whose words are meant to concatenate to its original value. A concatenation assignment becomes identity relations between individual copy variables, even when an operand is repeated.

For a straight-line constraint $\varphi$ over $\Sigma$, give each variable $x$ the distinct new variables $x(1),\ldots,x(d_x)$, using its copy count $d_x$. The variable sets for distinct $x$ are disjoint. A copy assignment $\eta$ sends each new variable to a word in $\Sigma^*$, possibly empty. Its reassembly is the assignment sending $x$ to $\eta(x(1))\cdots\eta(x(d_x))$; for a source there is just its single copy.

For $y = x_1\cdots x_k$, write $s_0=0$ and $s_j=\sum_{h=1}^j d_{x_h}$. For each $1\le i\le d_y$, take the unique $j$ with $s_{j-1}<i\le s_j$ and put the identity atom $\mathrm{Id}(x_j(i-s_{j-1}),y(i))$ in the replacement conjunction. Here $\mathrm{Id}=\{(w,w):w\in\Sigma^*\}$. If $x$ occurs twice on the right, the two blocks of output variables are fresh and distinct, but the input copy variables reused in them are the very same ones. The conjunction holds exactly when each output copy equals its designated input copy. This implies the concatenation equality after reassembly; it is not asserted that arbitrary splittings of words satisfying the original equality satisfy the copy constraints.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [Copy counts and dimension of a straight-line constraint](copy-counts-and-dimension.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 4.2.1, Step 2, source and first inductive cases (the selector and identity atoms); appendix, proof of Lemma 8.
