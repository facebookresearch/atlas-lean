# Iterated commutators of simulation palindromes are signed powers

Let $p$ and $q$ be finite words in the Mealy states of Gillibert’s simulation group, each equal to its reversal. Set $g=\sigma_{pq}$ and $h=\sigma_{\nu q}$, where juxtaposition in the subscripts denotes concatenation of state words. Use $[u,v]=u^{-1}v^{-1}uv$ and define $E_0=g$ and $E_{j+1}=[E_j,h]$ for integers $j\ge 0$. Then for every integer $n\ge 1$,

$$
E_n=g^{(-2)^n}.
$$

## Depends on

- [Gillibert’s cellular-automaton simulation group](gillibert-simulation-automaton.md)
- [Group](../../../../../GroupTheory/group-basics/group.md)
- [Iterated commutators for Engel lengths](../../../../../GroupTheory/commutators-and-engel-conditions/engel-elements/engel-comm.md)
- [Value of a word in the generators](word-value.md)

## Proof depends on

- [The inverse of a palindromic simulation word](gillibert-palindrome-inverse.md)

## Sources

- Pierre Gillibert, "An automaton group with undecidable order and Engel problems", Journal of Algebra 497 (2018), 363–392, doi:10.1016/j.jalgebra.2017.11.049; arXiv:1710.09733v2, Section 2, p. 5 (commutator convention), and Corollary 3.5, p. 8.
