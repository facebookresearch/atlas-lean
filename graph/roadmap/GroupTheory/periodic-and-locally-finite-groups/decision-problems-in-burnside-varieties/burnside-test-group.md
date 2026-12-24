# The test group of a word in a Burnside variety

Let $n$ be an odd composite integer. Let $H,G_+,G_-$ have finite presentations relative to the variety of groups satisfying $x^n=1$, with disjoint generating alphabets $S,S_+,S_-$ respectively. Take three separate cyclic groups $C,C_1,C_2$ of order $n$ with respective generators $t,x_1,x_2$. Put

$$
L_0=H\ast G_+\ast G_-\ast C\ast C_1\ast C_2.
$$

For a word $w$ in $S$ and its formal inverses, let $h$ be its value in $H$. In $L_0$ put $g_i=[h,x_i]$ for $i=1,2$, using the commutator convention $[a,b]=aba^{-1}b^{-1}$.

For each length $k$ choose a contiguous block $u_k$ of length $k$ in the Thue–Morse word on $a,b$ starting with $a$ (substitution $a\mapsto ab$, $b\mapsto ba$). Write $u_k(g_1,g_2)$ for its value at $a=g_1$, $b=g_2$.

For each $s\in S\cup S_-\cup\{t,x_1,x_2\}$ take a list of lengths $k_{s,1},\ldots,k_{s,2p_s}$ with $p_s$ a positive integer. Define $L(w)$ by imposing on $L_0$ the following relation for each such $s$, multiplying in increasing order of $j$:

$$
s=\prod_{j=1}^{2p_s}\left(u_{k_{s,j}}(g_1,g_2)\,t^{(-1)^{j+1}}\right).
$$

For these choices the **test group** is $L_n(w)=L(w)/L(w)^n$, the $n$-periodic quotient of $L(w)$.

## Depends on

- [Groups finitely presented in a Burnside variety](../higman-embedding-in-burnside-varieties/burnside-presented.md)
- [Word](../../presentations-and-decision-problems/word-problem-for-groups/word.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Free product of monoids and groups](../../free-groups/free-products/free-product.md)
- [Commutator convention](../../commutators-and-engel-conditions/commutator-subgroup.md)
- [Thue–Morse sequence](../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/thue-morse-sequence-and-its-generalizations/thue-morse.md)
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [The periodic quotient of a group](periodic-quotient.md)

## Proof depends on

None.

## Sources

- R. Coulon and D. Gruber, *Small cancellation theory over Burnside groups*, Advances in Mathematics 353 (2019), 722–775, [arXiv:1705.09651v3](https://arxiv.org/abs/1705.09651v3), §2.3, proof of Theorem 2.9, pp. 10–11, construction of $L_0$, equation (1) and the following definition of $L_n(w)$; §2.1, Example 2.5, p. 8 (the words $u_k$).
- Mathlib, [commutator convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Commutator.lean#L27-L28).
