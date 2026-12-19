# Machine representation of a computable real number

A real number $a$ is computable if there is a Turing machine $T_a$ that, for each positive integer $n$, outputs an integer $T_a(n)$ satisfying

$$
\frac{T_a(n)-1}{n}\leq a\leq\frac{T_a(n)+1}{n}.
$$

The machine specifies the number to the required precision.

## Depends on

None.

## Proof depends on

None.

## Sources

- Erik D. Demaine and Stefan Langerman, [“Tiling with Three Polygons Is Undecidable”](https://doi.org/10.4230/LIPIcs.SoCG.2025.39), *SoCG 2025*, LIPIcs 332, article 39, §4.1, Definition 4.1, p. 39:10.
