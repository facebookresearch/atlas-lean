# Modified Post correspondence reduces to third-order unification

Fix a constant signature, possibly empty, and a base type $\alpha$. An instance of modified Post correspondence is a finite list of binary word pairs $(l_0,r_0),\ldots,(l_n,r_n)$ with $n\ge 0$ and the first pair designated. Binary words are finite sequences of letters from $\{0,1\}$, and juxtaposition of words denotes concatenation. A solution is a sequence $i_1,\ldots,i_k$ of indices from $\{0,\ldots,n\}$, allowing repetitions and $k=0$, for which $l_0l_{i_1}\cdots l_{i_k}=r_0r_{i_1}\cdots r_{i_k}$. Thus pair $0$ is used first and may also be used later.

Write $B=\alpha\to\alpha$. Choose pairwise distinct variables $u_0,u_1:B$ and $F:B^{n+1}\to\alpha$, where the latter type takes $n+1$ successive arguments of type $B$. For $w=b_1\cdots b_q$, set $E(w)=\lambda x.\,u_{b_1}(\cdots(u_{b_q}\,x)\cdots)$ with $x:\alpha$ fresh and bound; for the empty word set $E(w)=\lambda x.\,x$. Form the equation

$$
\lambda u_0\,u_1.\,E(l_0)\bigl(F\,E(l_0)\cdots E(l_n)\bigr)
\;\overset{?}{=}\;
\lambda u_0\,u_1.\,E(r_0)\bigl(F\,E(r_0)\cdots E(r_n)\bigr).
$$

Both sides have type $B\to B\to\alpha$ at order at most three in the context containing only $F$, and neither side contains a constant. The construction is computable. The card instance has a solution if and only if a type-preserving, capture-avoiding substitution of order at most three for $F$ makes the two sides $\beta$-convertible. The substitution may introduce fresh free variables.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

- [Recovering a binary word and its tail from an applied encoding](binary-word-and-tail-recovery.md)
- [A term selects a fixed sequence of binary word arguments](fixed-index-sequence-for-word-arguments.md)

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, doi:10.1145/3372885.3373832, Section 4, Definition 4.1, Lemmas 4.2–4.4 and 4.6, the construction preceding Lemma 4.5, and Theorem 4.7; Section 6, opening paragraph on independence from the constant signature.
