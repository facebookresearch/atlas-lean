# A proper ideal of an order has a strictly larger colon

Let $K$ be a number field, $O$
an order in $K$ (`NumberField.IsOrder`), and $\mathfrak{b}$ an ideal of $O$ with
$\mathfrak{b} \neq 0$ and $\mathfrak{b} \neq O$. Then some $x \in K$ with $x \notin O$
satisfies $x\mathfrak{b} \subseteq O$; that is,
$O \subsetneq \{x \in K : x\mathfrak{b} \subseteq O\}$.

This is K. Conrad, *The conductor ideal of an order*, Lemma 3.2(2) (p. 5), for the ideals of
$O$, with the argument of Conrad, *Ideal factorization*, Lemma 3.1 and the proof of Theorem 3.2
(pp. 4–5), which uses only that $O$ is a Noetherian domain in which nonzero primes are maximal
(`FractionalIdeal.exists_notMem_one_of_ne_bot_of_dimensionLEOne`).
