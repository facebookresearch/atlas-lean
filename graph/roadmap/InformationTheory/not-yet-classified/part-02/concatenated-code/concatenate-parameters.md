# Parameters of concatenated linear codes

Let $F$ be a finite field and
choose an $F$-linear identification of an extension field $E$ with $F^k$, where $k\ge1$.
Let the outer code over $E$ have length $N$, dimension $K$ and positive minimum Hamming
distance $D$. Choose a linear encoder from $F^k$ bijectively onto an inner code over $F$ of
length $n$ and positive distance $d$. Concatenating its encodings of the outer symbols gives
an $F$-linear code of length $Nn$, dimension $Kk$ and minimum distance $\Delta\ge Dd$.
Its rate is $(K/N)(k/n)$ and its relative distance is at least $(D/N)(d/n)$.
The bound does not require finiteness of $F$, which is retained in this formulation.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.1, Theorem 10.1.1 and its proof, pp. 189–190, give length and rate products and prove distance at least $Dd$. Here dimension and rate are exact for the linear image with the stated field identifications; minimum distance need not equal $Dd$.
