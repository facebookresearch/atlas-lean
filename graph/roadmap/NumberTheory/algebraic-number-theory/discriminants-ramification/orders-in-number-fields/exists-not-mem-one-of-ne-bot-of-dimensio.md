# A proper ideal has a strictly larger inverse

Let $A$ be a Noetherian integral domain of
dimension at most one (every nonzero prime ideal is maximal) with field of fractions $K$, and let
$I$ be an ideal of $A$ with $I \neq 0$ and $I \neq A$. Then some $x \in K$ lies in the fractional
ideal $I^{-1} = \{x \in K : xI \subseteq A\}$ but not in $A$.

This is Mathlib's `FractionalIdeal.exists_notMem_one_of_ne_bot` with `IsDedekindDomain A`
weakened to `IsNoetherianRing A` and `Ring.DimensionLEOne A`, as K. Conrad,
*The conductor ideal of an order*, proof of Lemma 3.2(2) (p. 5), observes for orders; the
argument is Conrad, *Ideal factorization*, Lemma 3.1 and the proof of Theorem 3.2 (pp. 4–5).
