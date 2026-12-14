# A split quaternion algebra has $S_{a,b} = K$

Let $a, b$ be elements of a field $K$ such
that `ℍ[K,a,b]` is isomorphic to the matrix algebra $M_2(K)$. Then every $s \in K$ is the reduced
trace of an element of reduced norm $1$: `reducedTraceSet K a b = Set.univ`.

The proof: $x^2 - sx + 1$ is a reduced characteristic polynomial
(`QuaternionAlgebra.exists_reducedCharpoly_eq_of_nonempty_algEquiv`).

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, Lemma 2.1(i) and its proof, pp. 2–3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If $p \notin \Delta_{a,b}$, then $S_{a,b}(\mathbb{Q}_p) = \mathbb{Q}_p$." The source states this over $\mathbb{Q}_p$; it holds over every field.
