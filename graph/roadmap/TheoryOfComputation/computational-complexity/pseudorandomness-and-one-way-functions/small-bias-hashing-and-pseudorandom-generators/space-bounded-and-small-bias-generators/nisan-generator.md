# Nisan's generator for read-once branching programs

Let $\mathcal{H}$ be a nonempty finite pairwise-independent family of functions $h : X \to X$ on $X = \{0,1\}^b$. Pairwise independence means that, for every distinct $x,y \in X$ and every $u,v \in X$, exactly a $1/|X|^2$ fraction of the members of $\mathcal H$ satisfy $h(x)=u$ and $h(y)=v$. _Nisan's generator_ with $k$ levels maps a seed $(x, h_1, \dots, h_k) \in X \times \mathcal{H}^k$ to $2^k$ blocks of $X$ defined recursively by $G_0(x) = x$ and

$$G_{j}(x; h_1, \dots, h_j) = G_{j-1}(x; h_2, \dots, h_j) \,\|\, G_{j-1}(h_1(x); h_2, \dots, h_j).$$

Blocks are indexed in binary order, with $0$ preceding $1$ and the first bit selecting the first split. Equivalently, the block with binary index $\beta_1 \cdots \beta_k$ equals $h_k^{\beta_k}(\cdots h_2^{\beta_2}(h_1^{\beta_1}(x)))$. Each exponent selects identity or one application. The seed has information length $b + k \cdot \log_2|\mathcal{H}|$, using $\log_2|\mathcal H|$ bits of information per hash choice without specifying a fixed-width binary encoding, and the output $b\,2^k$ bits.

## Expansion

Statement prerequisites:

- [Read-once branching program and space-bounded pseudorandom generator](read-once-branching-programs-and-space-bounded-prgs.md)
- [Universal hash family](../../../../../ComputerScience/data-structures/hashing/universal-hashing/is-universal.md)

## Sources

- N. Nisan, "Pseudorandom Generators for Space-Bounded Computation", Combinatorica 12(4), 1992.
- S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science 7(1-3), 2012.
