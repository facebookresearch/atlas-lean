# Representation on a given base

Let $A$ be a [relation algebra](simple-relation-algebras.md) and $U$ a set. A *representation of $A$ on $U$* exists exactly when $U$ is nonempty and there is an injective homomorphism from $A$ to the full relation algebra on $U$. This definition does not assume simplicity or require $U$ to be in the same universe of sets as $A$.

The full relation algebra consists of all subsets of $U\times U$. Join, meet and complement are union, intersection and complement relative to $U\times U$; the greatest and least elements are $U\times U$ and $\varnothing$. The identity for composition is the diagonal $\{(u,u):u\in U\}$. For relations $R,S\subseteq U\times U$, composition and converse are

$$
\begin{aligned}
R;S &= \{(u,w)\in U\times U : \exists v\in U,\ (u,v)\in R \text{ and } (v,w)\in S\},\\
R^\smile &= \{(v,u):(u,v)\in R\}.
\end{aligned}
$$

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, *On modal logics between K × K × K and S5 × S5 × S5*, Journal of Symbolic Logic 67(1), 2002, pp. 221–234, [authors’ preprint of 12 September 2000](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), §3, p. 5 (for simple algebras) (not read; unverified).
- CSLib, revision `22b39634cb3dc80d829683ad1f65c5680b722309`, `Cslib/Foundations/RelationAlgebra/`, `Representation.lean` (the full algebra on `SetRel U U`).
