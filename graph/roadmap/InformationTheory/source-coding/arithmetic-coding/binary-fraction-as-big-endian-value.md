# The binary fraction of a bit list is its big-endian value over a power of two

The binary fraction of a list of $k$ bits is the number those bits encode in big-endian binary, divided by $2^k$.

For every finite list $v$ of bits, of length $k$, its [binary fraction](binary-fraction-of-a-bit-list.md) satisfies

$$
0.v = \frac{N(v)}{2^k}
$$

in $\mathbb{Q}$, where $N(v)$ is the [big-endian decoding](../../../ComputerScience/algebraic-and-numerical-algorithms/fixed-width-binary-encodings/of-bits-be.md) of $v$. For the empty list, $k = 0$ and both sides are $0$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); locators follow the authors' prepublication copy dated 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 13.1, pp. 245–246, for a $k$-bit word $b_1 \cdots b_k$ that is the zero-padded binary expansion of an integer $m$, written there as $m 2^{-k} = 0.b_1 b_2 \ldots b_k$.
