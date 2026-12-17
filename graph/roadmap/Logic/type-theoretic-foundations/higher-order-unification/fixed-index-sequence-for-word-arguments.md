# A term selects a fixed sequence of binary word arguments

Fix a base type $\alpha$ and write $B=\alpha\to\alpha$. Let $m\ge 0$ and let $F$ be a term of order at most three in a typing context $\Gamma$, with type $B^m\to\alpha$, meaning $m$ successive arguments of type $B$ and result type $\alpha$. Choose distinct variables $u_0,u_1:B$ fresh for $\Gamma$ and $F$. For a binary word $w=b_1\cdots b_q$, a finite sequence of letters from $\{0,1\}$, set $E(w)=\lambda x.\,u_{b_1}(\cdots(u_{b_q}\,x)\cdots)$ with $x:\alpha$ fresh and bound. The empty word has encoding $\lambda x.\,x$.

There is a finite sequence $i_1,\ldots,i_k$ of indices in $\{1,\ldots,m\}$, possibly empty and allowing repetitions, such that for every list of binary words $w_1,\ldots,w_m$ there is a term $r:\alpha$ in the enlarged context satisfying

$$
F\,E(w_1)\cdots E(w_m)\equiv_\beta E(w_{i_1})(\cdots(E(w_{i_k})\,r)\cdots).
$$

Here $\equiv_\beta$ denotes $\beta$-convertibility. The tail $r$ is not $\beta$-convertible to $u_b\,r'$ for any $b\in\{0,1\}$ and any term $r'$. The arguments on the left are applied successively to $F$; when $k=0$ the right-hand side is $r$. The index sequence works for every list of words, though the tail may vary with the list.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

- [Decomposing successive applications of designated variables](decompose-designated-variable-prefix.md)

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, doi:10.1145/3372885.3373832, Section 4, Lemma 4.6 specialized to encoded binary words, using Lemma 4.5.
