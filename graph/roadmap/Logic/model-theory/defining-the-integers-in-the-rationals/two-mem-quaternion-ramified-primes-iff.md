# Koenigsmann's Observation 5 at $p = 2$

For $a, b \in \mathbb{Q}^\times$, the prime $2$
lies in $\Delta_{a,b}$ if and only if there are a pair $(a_0, b_0)$ in
`Rat.quaternionTwoNonsplitPairs`, nonzero rationals $x, y$ and integers $m, n \equiv 1 \pmod 8$
with $(a x^2 m, b y^2 n) = (a_0, b_0)$ or $(a x^2 m, b y^2 n) = (b_0, a_0)$.

The integers $\equiv 1 \pmod 8$ may be negative (for example $-7$); they are squares in
$\mathbb{Q}_2$, as are the nonzero rational squares, and every class of
$\mathbb{Q}_2^\times / \mathbb{Q}_2^{\times 2}$ has exactly one representative among
$1, 2, 3, 5, 6, 10, 15, 30$. The proof computes $(a, b)_2$ with `Rat.padicHilbertSymbol_two_eq`.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Observation 5, p. 4: "for $p = 2$: After multiplying by suitable rational squares and integers $\equiv 1 \bmod 8$ and, possibly, swapping $a$ and $b$, the pair $(a, b)$ is one of the following", followed by the sixteen pairs, and its proof, p. 5.
