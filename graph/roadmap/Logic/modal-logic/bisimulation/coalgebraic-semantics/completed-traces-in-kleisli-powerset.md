# Completed traces in the powerset Kleisli category

Let $C$ be a set of states, $L$ a set of labels, and $c:C\to\mathcal P((L\times C)+1)$ a coalgebra, where $+$ is disjoint union, $1=\{*\}$, and $\mathcal P$ is the full powerset functor. The pair $(a,y)$ in $c(x)$ permits an $a$-labelled step from $x$ to $y$, and $*\in c(x)$ permits termination at $x$. Write $L^*$ for the set of all finite words in $L$. The completed trace map $\operatorname{tr}:C\to\mathcal P(L^*)$ assigns to $x$ the words $a_1\cdots a_n$, with $n\ge 0$, for which there exist states $x_0,\ldots,x_n\in C$ with $x_0=x$, $(a_j,x_j)\in c(x_{j-1})$ for every $1\le j\le n$, and $*\in c(x_n)$. For $n=0$ this includes the empty word exactly when $x$ permits termination. The map is an arrow from $C$ to $L^*$ in the powerset Kleisli category, whose arrows $X\to Y$ are functions $X\to\mathcal P(Y)$, with singleton identities and composition by union over intermediate values.

## Depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

None.

## Sources

- R. Jourde, H. Urbat, S. Goncharov, S. Tsampas and J. Forster, "Compositionality in Coalgebraic Trace Semantics", CONCUR 2026, LIPIcs 391 (2026), doi:10.4230/LIPIcs.CONCUR.2026.38, arXiv:2605.18285v1, Sections 2–3, Kleisli Extensions and Example 3.1.
