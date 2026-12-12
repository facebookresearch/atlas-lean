# Primes of a quadratic order

Let $O$ be an order in a number field $K$ of degree
$[K : \mathbb{Q}] = 2$, and let $\mathfrak{p} \neq 0$ be a prime ideal of $O$. Then
$\mathfrak{p}$ contains a rational prime $p$, and either $\#(O/\mathfrak{p}) = p$ or
$\mathfrak{p} = pO$.

The proof: $p$ is the characteristic of the finite domain $O/\mathfrak{p}$, so
$\#(O/\mathfrak{p})$ divides $\#(O/pO) = p^2$ (`NumberField.IsOrder.natCard_quotient_natCast`),
and index $p^2$ forces $\mathfrak{p} = pO$. Compare K. Conrad, *The conductor ideal of an order*,
Corollary 3.9 (p. 7), which matches such primes coprime to the conductor with primes of
$\mathcal{O}_K$.
