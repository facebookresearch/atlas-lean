# An imprimitive concatenation with the longer codeword occurring twice

Let $x,y\in\Sigma^*$ be noncommuting words, with $|y|\le |x|$. Let $L$ be a primitive list over the two-element alphabet $\{x,y\}$ in which the entry $x$ occurs at least twice. If the word obtained by concatenating the entries of $L$ is imprimitive, then $L$ is a cyclic rotation of $[x,x,y]$, and both $x$ and $y$ are primitive words. Primitivity of the list is taken over the alphabet of codewords; primitivity of its concatenation is taken over $\Sigma$.

## Depends on

- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

- [A rotation of a word power is a power of a rotation](rotations-of-word-powers.md)
- [The two-block power equation with the longer word repeated](longer-block-power-exponents.md)
- [A binary witness cannot contain both cyclic squares](binary-witness-cannot-contain-both-cyclic-squares.md)
- [Gluing isolated codewords in a binary list](gluing-isolated-codewords.md)
- [Imprimitivity before and after repeating a suffix forces commutation](imprimitive-suffix-extension-forces-commutation.md)

## Proof

Holub, Raška and Starosta induct on the number of entries of $L$. For the list-shape conclusion, if $y$ occurs at most once, the power equation is $x^j y=z^\ell$ up to rotation; the two-block calculation gives $j=2$. If $y$ also occurs at least twice, one of $[x,x]$ and $[y,y]$ is absent as a cyclic factor. Write $r$ for the entry whose square is absent and $s$ for the other entry. Gluing each $r$ to the following $s$ gives a shorter primitive list over $\{rs,s\}$ with the same imprimitive concatenation after choosing the cyclic representative. Its longer codeword $rs$ occurs at least twice. Induction makes this new list a rotation of $[rs,rs,s]$. The proof rules this out by the suffix-extension result with $u=rsr$ and $v=s$: $uv=(rs)^2$ is imprimitive, while $uvv$ is a cyclic rotation of the imprimitive concatenation and $u,v$ do not commute.

## Sources

- Štěpán Holub, Martin Raška and Štěpán Starosta, [“Binary Codes that do not Preserve Primitivity”](https://doi.org/10.1007/s10817-023-09674-2), *Journal of Automated Reasoning* 67, article 25 (2023), §2.2.2 (binary codes), §7, Theorem 25 (`bin-imprim-longer-twice`) and its proof in §7.3.
