# Nečiporuk’s subfunction bound for nondeterministic and parity programs

This is the large-count specialization of Cheraghchi, Hirahara, Myrisiotis and Yoshida’s Theorem 25 used for MKTP. Partition the inputs of a Boolean function $f:\{0,1\}^n\to\{0,1\}$ into $m$ disjoint blocks $V_i$ of equal size. Let $c_i(f)$ count the distinct functions on $V_i$ obtained by fixing every other bit. Suppose $c_i(f)\ge4$ for every $i$. Then every nondeterministic or parity branching program computing $f$ has at least

$$
\Omega\!\left(\sum_{i=1}^m\sqrt{\log c_i(f)}\right)
$$

labeled edges. The logarithm is base two and the implicit constant is independent of $f$ and the partition. The two acceptance rules are existence and odd parity of input-consistent accepting paths, respectively.

## Proof idea

For each block, the labeled edges that test that block are fixed before one chooses values for the other bits. Nečiporuk’s count bounds how many different restricted computations the choices outside the block can induce. Edges labeled by different blocks contribute separately to program size.

## Depends on

- [Labeled-edge size of a branching program](branching-program-labeled-edge-size.md)
- [Number of subfunctions on a block](block-subfunction-count.md)

## Proof depends on

None.

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §4, Theorem 25, nondeterministic and parity bound.
- Stasys Jukna, [*Boolean Function Complexity*](https://doi.org/10.1007/978-3-642-24508-4), Springer, 2012, §15.1, Theorem 15.1 and Remark 15.2.
