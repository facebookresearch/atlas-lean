# The canonical encoding of a pair of bitstrings

Write true as $1$ and false as $0$. A bitstring $x=x_1\cdots x_n$, as a list of booleans, has the [canonical encoding](bit-encode.md)

$$
e(x)=1\,x_1\,0\;1\,x_2\,0\;\cdots\;1\,x_n\,0 ,
$$

the concatenation of the [self-delimiting forms](delimit.md) $1\,x_i\,0$ of the one-bit words $x_i$. A pair of bitstrings $(x,r)$ with $r=r_1\cdots r_k$ is encoded as the self-delimiting form of $e(x)$ followed by $e(r)$:

$$
e(x,r)=\bigl(1\,1\;1\,x_1\;1\,0\bigr)\cdots\bigl(1\,1\;1\,x_n\;1\,0\bigr)\;0\;\bigl(1\,r_1\,0\bigr)\cdots\bigl(1\,r_k\,0\bigr).
$$

1. $|e(x,r)|=6n+3k+1$.
2. Number the positions of the bits of a word from $1$. For fixed $n$, $k$ and $x$, the bit of $e(x,r)$ at the position $6n+1+3(j-1)+2$ is $r_j$, for $1\le j\le k$, and the bits at all other positions do not depend on $r$.
3. The map $(x,r)\mapsto e(x,r)$ is injective, and its image is the language of the regular expression $\bigl(11\,1(0|1)\,10\bigr)^*\,0\,\bigl(1(0|1)0\bigr)^*$. A deterministic finite automaton with $9$ states and one rejecting state decides whether a word is the encoding of a pair of bitstrings. It reads the blocks of the first kind, the separator $0$ and the blocks of the second kind, and it accepts exactly if the word ends directly after the separator or at the end of a full block of the second kind.

## Depends on

- [Encoding function of a bitstring encoding](bit-encode.md)
- [Self-delimiting form of a bitstring](delimit.md)

## Proof depends on

- [Decoding inverts bitstring encoding](bit-decode-bit-encode.md), for the injectivity

## Expansion

The formulas follow from the definitions of the encodings of booleans, lists and pairs in the library module `MathlibExt.Computability.Complexity`. No further steps need pages.

## Sources

- ATLAS library, `MathlibExt.Computability.Complexity`, the instances of `BitstringEncoding` for `Bool`, for lists and for pairs, for the definitions. The three items are derived here.
