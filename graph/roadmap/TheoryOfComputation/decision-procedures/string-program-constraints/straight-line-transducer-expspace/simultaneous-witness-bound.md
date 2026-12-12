# Doubly exponential simultaneous witnesses for straight-line constraints

Every satisfiable straight-line string constraint has one assignment in which all its words are short together: at most doubly exponential in the written input size. There is no claim that all solutions obey this bound.

There exists a polynomial $p$ such that for every satisfiable straight-line constraint $\varphi$ over a finite alphabet, with explicitly given transducers and Boolean regular constraints given by nondeterministic finite automata, there is a satisfying assignment $\iota$ with

$$
|\iota(x)| \le 2^{2^{p(|\varphi|)}}
$$

for every variable $x$ of $\varphi$, including the free inputs. Here $|\varphi|$ is the length of the written input and $|\iota(x)|$ is word length. The bound concerns the same assignment for every variable; a formula with no variables has nothing to bound.

A solution satisfies one of the [normalized conjunctions](expspace-upper-bound.md) and determines a satisfiable acyclic branch. The acyclic witness theorem bounds the length of each word in some simultaneous branch solution by a single exponential in the explicit branch size. The branch size is itself at most exponential in $|\varphi|$; reassembling a variable concatenates at most $D(\varphi)$ bounded pieces, where $D(\varphi)$ is at most exponential. Hence the product of the copy count and the bound on each piece is still doubly exponential. Reassembly proves that this one assignment satisfies the original relational and Boolean constraints.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)

## Proof depends on

- [Copy counts and dimension of a straight-line constraint](copy-counts-and-dimension.md)
- [The copy translation preserves assignments after reassembly](assignment-preserving-copy-translation.md)
- [Each chosen copy branch is an acyclic conjunction](acyclic-copy-branches.md)
- [Acyclic transducer constraints: decision and witness bounds](../acyclic-transducer-constraints-are-pspace-complete.md)

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Theorem 6 and Section 4.2.2 (small solution of one acyclic branch, then reassembly).
