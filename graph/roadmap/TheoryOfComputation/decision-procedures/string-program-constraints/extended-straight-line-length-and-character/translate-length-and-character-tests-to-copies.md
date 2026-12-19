# Translating length and character tests to word copies

In the copy translation for an extended straight-line constraint, an original variable $x$ is represented by an ordered list of word variables $x(1),\ldots,x(m_x)$, reassembled in that order. In the integer constraint substitute $\sum_{i=1}^{m_x}|x(i)|$ for $|x|$ and $\sum_{i=1}^{m_x}|x(i)|_a$ for $|x|_a$, without changing the Boolean connectives or the original integer variables.

Before translating a character term on a constant word $w$, represent $w$ by a fresh string variable constrained by the regular atom $x\in\{w\}$. Represent a positive constant index $c$ by a fresh integer variable $u$ constrained by $u=c$. For each distinct term $t=x[u]$, choose a copy index $i(t)$ with $1\le i(t)\le m_x$ and a fresh integer variable $u_t$. Replace every occurrence of $t$ by $x(i(t))[u_t]$ and add the tests

$$
1\le u_t\le |x(i(t))|,\qquad u=u_t+\sum_{j<i(t)}|x(j)|.
$$

The output consists of the rewritten Boolean tests together with the added memberships and integer tests. Conjoin the added tests outside the original Boolean formulas: in particular, all the in-copy guards apply even to occurrences under negation or in an unchosen disjunct. Once the copy indices are fixed, these rules specify the translated tests for that branch.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)
- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §§3–4 (constant words as singleton regular constraints), §5 Definition 7 and its position guard, and §5.1.1 (reassembly (*), sums over copies, fresh integer indices, choosing a copy and offset equality). The in-copy guard is the position guard of §5 applied to the new term.
