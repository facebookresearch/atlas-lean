# Levels and completeness in the analytical hierarchy

Work in second-order arithmetic, with number variables ranging over $\mathbb N=\{0,1,\ldots\}$ and set variables ranging over all subsets of $\mathbb N$. A set $A\subseteq\mathbb N$ belongs to $\Sigma^1_0=\Pi^1_0$ if membership in $A$ is defined by a formula with one free number variable, no free set variables, and no set quantifiers. For $n\ge 1$, $A$ belongs to $\Sigma^1_n$ if membership can be defined by $n$ alternating nonempty blocks of set quantifiers, beginning with an existential block, followed by a formula with only number quantifiers. The only free variable of the resulting formula is its number input. The definition of $\Pi^1_n$ is the same except that the first block is universal.

For $A,B\subseteq\mathbb N$, a computable many-one reduction from $B$ to $A$ is a function $f:\mathbb N\to\mathbb N$ computed by a Turing machine that halts on every input, with $x\in B$ exactly when $f(x)\in A$. A $1$-reduction is an injective computable many-one reduction. For $n\ge 0$ and $\Gamma\in\{\Sigma^1_n,\Pi^1_n\}$, $A$ is $\Gamma$-hard under computable many-one reductions if every $B\in\Gamma$ has a computable many-one reduction to $A$, and $\Gamma$-complete under computable many-one reductions if in addition $A\in\Gamma$. Separately, $A$ is $\Gamma$-hard under $1$-reductions if every $B\in\Gamma$ has a $1$-reduction to $A$, and $\Gamma$-complete under $1$-reductions if in addition $A\in\Gamma$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. O. Gutsfeld, M. Müller-Olm and C. Ohrem, "Automata and Fixpoints for Asynchronous Hyperproperties", Proceedings of the ACM on Programming Languages 5 (POPL), 2021, doi:10.1145/3434319, arXiv:2010.11605v1, Appendix A.1, definitions preceding Proposition A.1.
