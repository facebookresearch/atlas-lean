# Update of a finite cellular automaton configuration

Let $(T,t)$ be a [cellular automaton](cellular-automaton.md) with default state $\square$, and let $\mathbf a=a_1\cdots a_n$ be a [finite configuration](cellular-automaton-finite-configuration.md), where $n\ge0$. Set $a_0=a_{n+1}=a_{n+2}=\square$ and define

$$
b_j=t(a_{j-1},a_j,a_{j+1})\qquad(1\le j\le n+1).
$$

The updated finite configuration is

$$
\tau(\mathbf a)=b_1\cdots b_{n+1}.
$$

For the empty word this definition gives the one-letter word $t(\square,\square,\square)$.

## Depends on

- [Cellular automaton with a default state and final states](cellular-automaton.md)
- [Finite configuration of a cellular automaton](cellular-automaton-finite-configuration.md)

## Proof depends on

None.

## Sources

- P. Gillibert, "An automaton group with undecidable order and Engel problems", Journal of Algebra 497 (2018), 363–392, https://doi.org/10.1016/j.jalgebra.2017.11.049; arXiv:1710.09733v2, Section 2, Notation 2.1.
