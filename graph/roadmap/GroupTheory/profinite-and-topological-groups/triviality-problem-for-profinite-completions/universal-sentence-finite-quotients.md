# A universal group sentence detects survival in finite quotients

Let $G=\langle a_1,\ldots,a_n\mid r_1,\ldots,r_m\rangle$ be a finite presentation, with $n,m\ge 0$, and let $u,v$ be words in the generators and their formal inverses. For a word $w$, write $w(x)$ for its evaluation at a tuple $x=(x_1,\ldots,x_n)$ of group elements, with the empty word evaluating to the identity. Consider the sentence in which the variables range over the elements of the group in which it is evaluated:

$$
\forall x_1,\ldots,x_n\;\left[\left(\bigwedge_{j=1}^{m} r_j(x)=1\right)\Longrightarrow \bigl(u(x)=1\ \text{and}\ v(x)=1\bigr)\right].
$$

An empty conjunction is true, and an empty list of quantifiers is omitted. The sentence has a counterexample in a finite group if and only if at least one of $u,v$ has nonidentity image in $\widehat G$ under the natural map.

## Depends on

- [Group](../../group-basics/group.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Profinite completion](../profinite-rigidity/profinite-completion.md)

## Proof depends on

None.

## Sources

- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), 839–874, doi:10.1007/s00222-015-0578-8; arXiv:1401.2273v3, Section 2, discussion of the sentences immediately preceding the proof of Theorem 2.1, p. 6.
