# Translating length and character tests to word copies

In the copy translation for an extended straight-line constraint, suppose the value of an original variable $x$ is reassembled as $x(1)\cdots x(m_x)$, with the pieces in that order. In integer constraints replace $|x|$ by $\sum_{i=1}^{m_x}|x(i)|$ and $|x|_a$ by $\sum_{i=1}^{m_x}|x(i)|_a$.

For character terms, use a fresh string variable with the singleton regular constraint $x\in\{w\}$ for a constant word $w$, and a fresh integer variable with the equality $u=c$ for a constant position $c$. For a term $x[u]$ on copies of $x$, choose a copy $i$ and use the term $x(i)[u']$ with a fresh integer variable $u'$ and the conditions

$$
1\le u'\le |x(i)|,\qquad u=u'+\sum_{j<i}|x(j)|.
$$

For a valid position in the reassembled word there is exactly one copy containing that position, even if some copies are empty. The in-copy guard and offset ensure that the replacement letter is the original one; position tests are imposed for all character terms, not just those in selected Boolean branches of the character constraint.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)
- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

None beyond the definitions above.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §§3–4 (constant words as singleton regular constraints), §5 Definition 7 and its position guard, and §5.1.1 (reassembly (*), sums over copies, fresh integer indices, choosing a copy and offset equality). The in-copy guard is the position guard of §5 applied to the new term.
