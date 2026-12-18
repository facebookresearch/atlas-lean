# Random decision scheme and SD strategy-proofness

Let $A$ be a finite nonempty set of alternatives and $N=\{1,\dots,n\}$ a set of $n\ge 1$ agents. A *ranking* of $A$ is a binary relation $P$ on $A$ that is asymmetric ($a\,P\,b$ implies not $b\,P\,a$), transitive and connected ($a\ne b$ implies $a\,P\,b$ or $b\,P\,a$), so $P$ is the strict part of a linear order of $A$; read $b\,P\,a$ as saying that $P$ ranks $b$ strictly above $a$. Write $\mathcal{L}(A)$ for the set of rankings of $A$, and $t(P_i)$ for the top alternative of $P_i\in\mathcal{L}(A)$, the unique $a\in A$ with $a\,P_i\,b$ for every $b\ne a$; it exists because $A$ is finite and nonempty. For a profile $P\in\mathcal{L}(A)^N$ and $P_i'\in\mathcal{L}(A)$ write $(P_i',P_{-i})$ for the profile obtained from $P$ by replacing $P_i$ with $P_i'$. Let $\Delta(A)$ be the set of probability distributions on $A$.

A *decision scheme* is a map $d\colon\mathcal{L}(A)^N\to\Delta(A)$; write $d(P)(a)$ for the probability of $a$ at the profile $P$. For $P_i\in\mathcal{L}(A)$ and $a\in A$ let $U(a,P_i)=\{b\in A : b\,P_i\,a\}\cup\{a\}$. The scheme $d$ is *strategy-proof in the stochastic dominance sense* if, for every agent $i$, all $P\in\mathcal{L}(A)^N$, $P_i'\in\mathcal{L}(A)$ and $a\in A$,

$$\sum_{b\in U(a,P_i)}d(P)(b)\ge\sum_{b\in U(a,P_i)}d(P_i',P_{-i})(b).$$

It is *ex post efficient* if $d(P)(a)=0$ whenever some $b\in A$ satisfies $b\,P_i\,a$ for every $i\in N$. It is a *random dictatorship* if there are weights $\lambda_1,\dots,\lambda_n\ge 0$ with $\sum_i\lambda_i=1$ such that $d(P)(a)=\sum_{i\in N:\ t(P_i)=a}\lambda_i$ for every profile $P$ and every $a\in A$.

## Remarks

The source's claims beyond the statement above. Gibbard (1977, Section 4, pp. 670–671) works with a finite set of alternatives, a positive number $n$ of voters and rankings (asymmetric, negatively transitive and connected relations). A utility scale $U$ *fits* a ranking $P_k$ if $U(x)>U(y)$ exactly when $x\,P_k\,y$; a decision scheme is *manipulable* if some voter $k$, some profile $P$, some utility scale fitting $P_k$ and some ranking $P_k'$ give $(P_k',P_{-k})$ a lottery of strictly higher expected utility than $P$, and *strategy-proof* otherwise. Gibbard's Definition 12 (Section 5, p. 677) calls ex post efficient schemes *Pareto optimific ex post*.

## Depends on

None beyond linear orders and probability distributions on finite sets.

## Sources

- [Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, *Econometrica* 45(3):665–681, 1977](https://doi.org/10.2307/1911681), Section 4 (pp. 670–671): proto-schemes, schemes and decision schemes for a positive number of voters, rankings, utility scales that fit a ranking, manipulability and strategy-proofness; Section 5, Definition 12 (p. 677).
