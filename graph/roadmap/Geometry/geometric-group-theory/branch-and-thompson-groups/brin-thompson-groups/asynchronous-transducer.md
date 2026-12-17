# Asynchronous transducers and their rational maps

Let $A$ be a finite nonempty alphabet. Write $A^*$ for its finite words, including the empty word, and $A^{\mathbb N}$ for its streams indexed by $1,2,\ldots$, with the product topology from discrete $A$. An asynchronous transducer on $A$ consists of a finite state set $Q$, an initial state $q_0\in Q$, and a transition function $\tau:Q\times A\to Q\times A^*$. For input $a_1a_2\cdots$, define $(q_i,u_i)=\tau(q_{i-1},a_i)$ for each $i\ge 1$. The output is the concatenation of $u_1,u_2,\ldots$ in that order. The transducer is nondegenerate if this output is infinite for every input. A map $A^{\mathbb N}\to A^{\mathbb N}$ is rational if it is the output map of a nondegenerate asynchronous transducer on $A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), 3157–3172, doi:10.1090/tran/6963; arXiv:1405.0982v1, Definition 5.1 and the following paragraphs, pp. 9–10.
