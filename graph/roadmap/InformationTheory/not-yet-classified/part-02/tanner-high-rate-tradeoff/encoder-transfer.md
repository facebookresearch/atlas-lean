# Transfer to the rate and Hamming distances of a finite encoder

Let $E$ map $k$ binary message bits to $N>0$ encoded bits. Suppose the constituent rate and
distance $(\rho,z)$ satisfy $\rho\ge1-h_2(x)$ and $z\ge x$, with $x=x(\tau)$, $0\lt \tau\le1$.
Assume the Tanner guarantees for this encoder: rate at least $2\rho-1$ and every distinct
pair has relative distance at least $z^2-zs$. For spectral error $0\le s\le x/2$, the encoder
is injective, has rate at least $1-\tau$, and all distinct inputs have relative output distance
at least $x^2/2$. The graph and constituent guarantees are hypotheses, not constructions.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, Theorem 11.4.6 and Corollary 11.4.8, pp. 216–218; the theorem gives finite rate and distance bounds for its spectral Tanner construction and the corollary derives a family. Here those bounds and constituent parameters are assumed for a given encoder; injectivity, rate at least 1−τ and distance at least x²/2 follow for 0≤s≤x/2.
