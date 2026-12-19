# Product distance of concatenated linear codes

Let $F$ be a finite field, let $k\ge 1$, and let $E$ be an extension field of $F$ with an $F$-linear identification $E\simeq F^k$. Let $C_{\mathrm{out}}$ be a [linear code](../linear-codes/linear-code.md) over $E$ of length $N$ and dimension $K$, and $C_{\mathrm{in}}$ a linear code over $F$ of length $n$, with positive [minimum distances](../linear-codes/min-dist.md) $D$ and $d$. Choose an $F$-linear encoder from $F^k$ bijectively onto $C_{\mathrm{in}}$. In every word of $C_{\mathrm{out}}$, apply this encoder to each symbol through the chosen identification and concatenate the resulting $N$ blocks.

The image, the [concatenated code](../../not-yet-classified/part-02/concatenated-code/concatenate.md), is an $F$-linear code of length $Nn$ and dimension $Kk$. Its minimum Hamming distance $\Delta$ is finite and **at least** $Dd$. In particular its rate is $(K/N)(k/n)$ and its relative distance $\Delta/(Nn)$ is at least $(D/N)(d/n)$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), August 26, 2025, Section 10.1, Theorem 10.1.1 and the paragraph after its proof, pp. 189–190. The theorem gives the length and rate products, and its proof gives distance at least $Dd$; the exact dimension $Kk$ and rate of the linear image under the chosen identifications are derived here, and the minimum distance need not equal $Dd$.
