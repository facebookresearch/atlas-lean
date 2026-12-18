# Recovering a binary word and its tail from an applied encoding

Fix a base type $\alpha$ and a typing context containing two distinct variables $u_0,u_1:\alpha\to\alpha$. A binary word is a finite sequence of letters from $\{0,1\}$. Encode $w=b_1\cdots b_q$ by $E(w)=\lambda x.\,u_{b_1}(\cdots(u_{b_q}\,x)\cdots)$, where $x:\alpha$ is a fresh bound variable. For the empty word use $E(w)=\lambda x.\,x$.

Let $v,w$ be binary words and let $s,t:\alpha$ be terms in the same context. Suppose neither $s$ nor $t$ is $\beta$-convertible to an application $u_b\,r$ for any $b\in\{0,1\}$ and any term $r$. If $E(v)\,s$ and $E(w)\,t$ are $\beta$-convertible, then $v=w$ and $s$ and $t$ are $\beta$-convertible.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

None.

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, doi:10.1145/3372885.3373832, Section 4, encoding immediately after Definition 4.1 and Lemma 4.4.
