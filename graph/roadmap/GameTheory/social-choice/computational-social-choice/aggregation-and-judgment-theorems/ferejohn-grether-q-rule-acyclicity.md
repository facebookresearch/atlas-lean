# Ferejohn-Grether acyclicity of q-majority rules

A supermajority rule that requires $k$ of $n$ votes for a strict social preference can never produce a cycle among $m$ alternatives exactly when $k$ exceeds the fraction $(m-1)/m$ of the electorate.

**Setting.** Let $N=\{1,\dots,n\}$ with $n\ge 1$, let $X$ be a set of $m\ge 2$ alternatives, and fix an integer threshold $1\le k\le n$. For a profile $(\succ_i)_{i\in N}$ of linear orders on $X$, the $k$-*majority rule* declares

$$
x\,P_k\,y \iff |\{i\in N : x\succ_i y\}|\ \ge\ k .
$$

**Theorem (Ferejohn-Grether 1974).** The relation $P_k$ is acyclic for every profile of linear orders on $X$ if and only if

$$
k\ >\ \frac{n(m-1)}{m}.
$$

Equivalently, with the Nakamura number of the $k$-of-$n$ simple game equal to $\lceil n/(n-k)\rceil$ for $k<n$ and $+\infty$ for $k=n$ (see [Nakamura number of a simple game](nakamura-number-of-simple-game.md)), acyclicity holds iff $m$ is below that number. For $m=2$ the condition is $k>n/2$; unanimity ($k=n$) is acyclic for every $m$.

## Depends on

- [Nakamura number of a simple game](nakamura-number-of-simple-game.md)

## Proof depends on

- [Nakamura's theorem on the core of simple games](nakamura-number-core-theorem.md)
- [Nakamura number of a simple game](nakamura-number-of-simple-game.md)

## Sources

- [Ferejohn and Grether (1974), On a class of rational social decision procedures, Journal of Economic Theory 8, 471-482 (working paper record)](http://ideas.repec.org/p/clt/sswopa/25.html)
