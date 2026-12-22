# Wozencraft encodings and Justesen codes

Let $F$ be a finite field and $\varphi : F \to \mathbb{F}_2^b$ an additive bijection, which identifies $F$ with $b$ binary coordinates. The **Wozencraft encoding** at a nonzero position $u \in F^\times$ is the additive map

$$
a \longmapsto \big(\varphi(a),\ \varphi(u a)\big) \in \mathbb{F}_2^{2b},
$$

which appends the bits of $ua$ to those of $a$.

For an outer dimension $K \le |F| - 1$, the **binary Justesen code** is the binary linear code whose coordinates are the pairs $(u, j)$ with $u \in F^\times$ and $j$ one of the $2b$ positions of a block, and whose words are obtained from the polynomials $p \in F[X]$ of degree less than $K$: [at every $u \in F^\times$, the block of the word is the Wozencraft encoding of $p(u)$ at $u$](mem-code-iff.md). In other words, it is the image, under the blockwise Wozencraft encoding, of the [Reed–Solomon code](../../polynomial-codes-and-finite-field-roots/reed-solomon-codes/code.md) of the polynomials of degree less than $K$ evaluated at the nonzero field elements. The inner encoding at $u$ is fixed by $u$ rather than chosen by a search. For $K = 0$ only the zero polynomial contributes.

## Remarks

The source's claims beyond the statement above.

- [Encodings of $a$ at $u$ and of $a'$ at $v$ agree exactly when $a = a'$ and either $a = 0$ or $u = v$](wozencraft-encode-eq-iff.md), so nonzero symbols at distinct positions have distinct encodings, even when the symbols are equal.
- The code has [length $2b(|F| - 1)$](length.md) and [$|F|^K$ words](card-code.md), that is, [$2^{bK}$ words](card-code-binary.md).

## Sources

- J. Justesen, "Class of Constructive Asymptotically Good Algebraic Codes", IEEE Transactions on Information Theory, 1972.
- V. Guruswami, A. Rudra, M. Sudan, "Essential Coding Theory", draft book, 2019.
