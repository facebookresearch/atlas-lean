# Diagonal bases for a nonzero ideal

Let $R$ be a principal ideal domain and $S$ a commutative integral domain that is an $R$-algebra with an $R$-basis
indexed by a finite set $J$. For every nonzero ideal $I$ of $S$ there are an $R$-basis $(v_j)_{j\in J}$ of $S$, an
$R$-basis $(w_j)_{j\in J}$ of $I$ and scalars $a_j\in R$ with $w_j=a_jv_j$ for every $j\in J$. The basis $(v_j)$
need not be the given one, and no divisibility among the $a_j$ is claimed.

## Idea

Over a principal ideal domain, a submodule of a finite free module has aligned bases, but in general the submodule
may have smaller rank. A nonzero ideal of a domain is as large as possible: multiplying by a nonzero element of the
ideal embeds $S$ into $I$, so $I$ has the same rank over $R$ as $S$, and the aligned bases then use one index set.
For example, if $R=\mathbb Q[t]$ maps to $S=\mathbb Q[y]$ by $t\mapsto y^2$, then $(y,1)$ is an $R$-basis of $S$,
and the ideal $(y)$ has the $R$-basis $(y,y^2)$, with scalars $1$ and $t$.

## Statements

- [Diagonal bases for the inclusion of a nonzero ideal](diagonal-bases-for-an-ideal.md)
- [A nonzero ideal has full rank over the base PID](nonzero-ideal-full-rank.md): Mathlib's proof of the main
  statement applies the aligned-bases theorem for submodules of full rank to this equality.
