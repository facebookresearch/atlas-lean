# Radius-3 views of the pair extension

Let $\mathfrak A=(A,(P_\sigma)_{\sigma\in\Sigma},f_1,f_2)$ be a [$2$-data structure over $\Sigma$](local-first-order-logic-with-data.md), and let $\mathsf{ge}$ be a fresh unary predicate not in $\Sigma$. Write $V=\operatorname{Values}(\mathfrak A)$ for its [set of occurring data values](local-first-order-logic-with-data.md). Define the extension $\mathfrak A_{\mathsf{ge}}=(A',(P'_\sigma)_{\sigma\in\Sigma\cup\{\mathsf{ge}\}},f'_1,f'_2)$ by

$$
A'=A\uplus(V\times V),
$$

$$
f'_i(a)=f_i(a)\quad(a\in A,\ i\in\{1,2\}),\qquad
f'_i((d_1,d_2))=d_i\quad((d_1,d_2)\in V\times V,\ i\in\{1,2\}),
$$

$$
P'_\sigma=P_\sigma\quad(\sigma\in\Sigma),\qquad
P'_{\mathsf{ge}}=V\times V.
$$

For the comparison symbols $\{{}_1{\sim}_1,{}_2{\sim}_2\}$ and every $a\in A'$, its [radius-$3$ view](local-first-order-logic-with-data.md) is the whole extension:

$$
\mathfrak A_{\mathsf{ge}}|_a^3=\mathfrak A_{\mathsf{ge}}.
$$

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)

## Proof depends on

None.

## Expansion

- Prove that for all $a,b\in A'$ and distinct $i,j\in\{1,2\}$, the [data graph](local-first-order-logic-with-data.md) of $\mathfrak A_{\mathsf{ge}}$ for $\{{}_1{\sim}_1,{}_2{\sim}_2\}$ has a directed path of length at most $3$ from $(a,i)$ to $(b,j)$ (not covered in Bollig–Sangnier–Stietel, proof of Lemma 4.11).

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; published version arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>: Section 4.3.1, extension construction and Lemma 4.11 with its proof.
