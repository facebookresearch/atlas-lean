# Extending an additive measure with infinity off the bounded submonoid

Let $(S,+,0)$ be a commutative monoid with $e\in S$. Write $x\le y$ if $x+z=y$ for some $z\in S$. Let $B$ consist of the $x\in S$ with $x\le ne$ for some positive integer $n$.

Let $T\subseteq B$ be a submonoid containing $e$. Suppose $f:T\to[0,\infty)$ is additive, $f(e)=1$, and $f(x)\le f(y)$ for all $x,y\in T$ with $x\le y$ in $S$.

There is a monoid homomorphism $\mu:S\to[0,\infty]$ for extended addition such that

$$
\mu|_T=f,\qquad \mu(x)<\infty\ \text{for }x\in B,\qquad
\mu(x)=\infty\ \text{for }x\in S\setminus B.
$$

## Depends on

- [The cancellation quotient of the bounded submonoid](bounded-submonoid-cancellation.md)

## Proof depends on

- [The interval of values for a one-step additive extension](one-step-additive-extension.md)
- [Zorn's lemma](../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)

## Sources

- Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fund. Math. 31 (1938), [DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223), §1, Corollary 1.7, Definition 1.11, Remark 1.13, Theorem 1.18, Corollary 1.19 and Theorems 1.24 and 1.55 (ICM scan, printed pp. 49–51 and 55, read 24 December 2026).
