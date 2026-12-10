# A non-square discriminant gives a reduced trace at a ramified prime

Let
$a, b \in \mathbb{Q}^\times$, let $p \in \Delta_{a,b}$ and let $s \in \mathbb{Q}_p$. If
$s^2 - 4$ is not a square in $\mathbb{Q}_p$, then $s \in S_{a,b}(\mathbb{Q}_p)$.

The proof: a root $r$ of $x^2 - sx + 1$ would give $s^2 - 4 = (2r - s)^2$, so $x^2 - sx + 1$ is
irreducible, hence a reduced characteristic polynomial
(`Rat.exists_reducedCharpoly_eq_iff_of_mem_quaternionRamifiedPrimes`).

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.1(ii), p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "$x^2 - sx + 1$ is a reduced characteristic polynomial if and only if it is a power of a monic irreducible polynomial in $\mathbb{Q}_p[x]$." It is the form in which J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6, uses "an easy direct calculation in the cases $p = 3, 5, 7, 11$" for $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$.
