# Binary fraction of a bit list

The binary fraction of a finite list of bits is the rational number built from the bits as binary digits after the point, most significant first.

The *binary fraction* $0.v$ of a finite list $v$ of bits, each true or false, is the rational number defined by recursion on the list: the empty list has binary fraction $0$, and a list with first bit $b$ and remaining list $t$ has binary fraction $\beta / 2 + (0.t) / 2$, where $\beta = 1$ when $b$ is true and $\beta = 0$ when $b$ is false.

## Remarks

The source's claims beyond the statement above. Polyanskiy and Wu's book, Section 13.1, pp. 245–246, writes the binary fraction of a binary word $b_1 b_2 \cdots b_k$ as the sum $0.b_1 b_2 \ldots b_k = \sum_{i=1}^{k} b_i 2^{-i}$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); locators follow the authors' prepublication copy dated 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 13.1, pp. 245–246 (the binary fraction of a binary word, as a sum).
