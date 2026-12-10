# Cyclic polymorphisms

Let $(\mathbb A,\mathbb B)$ be a finite promise template and $n\ge 2$. A polymorphism $f:\mathbb A^n\to\mathbb B$ is **cyclic** if, for every $x_1,\ldots,x_n\in A$,

$$
f(x_1,x_2,\ldots,x_n)=f(x_2,\ldots,x_n,x_1).
$$

Invariance under this one-step rotation implies invariance under every power of the rotation. The lower bound excludes the trivial unary identity: the promised homomorphism $\mathbb A\to\mathbb B$ would always satisfy it.

## Depends on

- [The polymorphism minion of a promise template](../polymorphism-minion-of-a-promise-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” arXiv:2504.04639v4 (25 May 2026; listed among the accepted papers of FOCS 2025), §2 (Minions) and the remark before Theorem 1.2 in §3.
