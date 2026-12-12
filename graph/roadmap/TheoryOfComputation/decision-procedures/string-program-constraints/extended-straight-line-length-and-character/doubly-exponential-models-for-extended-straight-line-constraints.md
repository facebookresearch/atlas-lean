# Doubly exponential total model bound for extended straight-line constraints

For an assignment to an extended straight-line constraint, its size is the sum of the lengths of the words assigned to its string variables and the binary bit-lengths of the numbers assigned to its integer variables. There is a polynomial $p$ such that every satisfiable $\Phi\in\mathrm{SL}_e$ has a satisfying assignment of total size at most

$$
2^{2^{p(|\Phi|)}}.
$$

Here $|\Phi|$ is the original explicit formula size. The bound is existential, not a restriction on the size of every solution. The witness bound transfers from a satisfiable concatenation-free branch by reassembling the copies of each word and retaining the original integer values.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)

## Proof depends on

- [Removing concatenation from extended straight-line constraints](remove-concatenation-from-extended-straight-line-constraints.md)
- [Small models for the concatenation-free extended straight-line core](small-models-for-extended-straight-line-core.md)

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), Theorem 12 (size bound), §§5.1.1–5.1.3 (reassembly, simultaneous word and integer bounds, and transfer), and §4.2.2 (the size-transfer argument for Theorem 6 to which §5.1.3 refers).
