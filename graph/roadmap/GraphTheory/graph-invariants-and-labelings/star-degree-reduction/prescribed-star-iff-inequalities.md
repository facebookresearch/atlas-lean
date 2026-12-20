# A numerical test for star-constrained degree realizations

Let $F\subseteq T\subseteq A$
with $x\notin T$ and $|T|=d(x)$, and suppose every vertex of $T\setminus F$ has degree at least
that of each vertex of $A\setminus T$ other than $x$. Let $r$ be $d$ with $r(x)=0$ and with each
degree in $T$ lowered by one. Then a realization of $d$ in which the neighbors of $x$ contain
$F$ and lie in $A$ exists exactly when every vertex of $T$ has positive degree, $\sum r$ is even,
and every vertex subset $S$ satisfies
$\sum_{v\in S}r(v)\le |S|(|S|-1)+\sum_{v\notin S}\min(r(v),|S|)$.

## Sources

- H. Kim et al., *Degree-based graph construction*, [§2, Theorem 2, p. 4](https://arxiv.org/pdf/0905.4892v2#page=4) and [§4, p. 8](https://arxiv.org/pdf/0905.4892v2#page=8), for testing the star-reduced sequence by the Erdős–Gallai inequalities. The all-subsets form with required neighbors and zero degrees is not stated there and is proved here.
