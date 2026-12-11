# Nečiporuk’s subfunction bound for deterministic programs

Partition the inputs of a Boolean function $f:\{0,1\}^n\to\{0,1\}$ into $m$ disjoint blocks $V_i$ of equal size. Let $c_i(f)$ count the distinct functions on $V_i$ obtained by fixing every other bit. In the range $c_i(f)\ge4$ for each $i$, every deterministic branching program computing $f$ has at least

$$
\Omega\!\left(\sum_{i=1}^m\frac{\log c_i(f)}{\log\log c_i(f)}\right)
$$

labeled edges. The logarithms are base two; the implicit constant is independent of $f$ and the partition.

## Proof idea

Nečiporuk counts what can remain of a program after fixing the bits outside one block. The restricted programs must realize all $c_i(f)$ subfunctions. The bound sums the resulting requirements on edges labeled by variables in disjoint blocks.

## Depends on

- [Labeled-edge size of a branching program](branching-program-labeled-edge-size.md)
- [Number of subfunctions on a block](block-subfunction-count.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, Theorem 25, deterministic bound.
- Stasys Jukna, [*Boolean Function Complexity*](https://doi.org/10.1007/978-3-642-24508-4), Springer, 2012, §15.1, Theorem 15.1 and its proof.
