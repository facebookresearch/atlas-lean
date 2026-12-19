# Encoding the instances of the block reduction

The bounded Set Cover problem allows any positive universe size $n$. The block reduction uses $n$ blocks of $n^2$ points, coordinate sets on a Boolean cube, and the random unions $W_S$ of target pieces. An expansion should specify the polynomial-time encoding for all input sizes and ensure its output is an MDCP instance, including the requirement that every generator be nonempty. It should relate these encoding choices to the cover gap and to the success probability of the randomized reduction.

## Depends on

- [The bounded Set Cover problem](bounded-set-cover-number.md)
- [The Minimum Discrete Complexity Problem](minimum-discrete-complexity-problem.md)
- [Block generators indexed by a set system](cover-indexed-block-generators.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, Definitions 3 and 7, pp. 22:4 and 22:14; §3.2, pp. 22:15–16.
