# Denotation of a series-parallel rational expression

For an arbitrary alphabet $\Sigma$, the denotation $\llbracket e\rrbracket$ of a
[series-parallel rational expression](series-parallel-rational-expressions.md) is a set of
[pomsets](pomsets.md). The expression $0$ denotes the empty set, $1$ denotes the singleton
containing the empty pomset, and a letter $a$ denotes the singleton containing the one-event
pomset labeled $a$. The constructor $e+f$ takes the union of the two denotations.

For a [sequential or parallel product](series-parallel-pomsets.md) $\circ$, the product of
languages is $L\circ K=\{U\circ V:U\in L,\ V\in K\}$. The denotation of $e\cdot f$ uses
sequential product on the two denotations; $e\parallel f$ uses parallel product.

For either product, define $I_0^\circ(L)=\{1\}$ (with $1$ the empty pomset) and
$I_{n+1}^\circ(L)=L\circ I_n^\circ(L)$. The denotation of $e^*$ is the union over all
$n\geq 0$ of $I_n^{\cdot}(\llbracket e\rrbracket)$. The denotation of $e^\dagger$ uses
the same union with $\circ$ the parallel product. Both stars include the zero-fold case.

## Related topics

- [Every member of a denotation is series-parallel](series-parallel-of-mem.md)
- [Series-parallel rational languages](series-parallel-rational-languages.md)

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, [On series-parallel pomset languages: rationality, context-freeness and automata](https://arxiv.org/abs/1812.03058v2), *J. Log. Algebr. Methods Program.* 103 (2019), 130–153, version 2, Definitions 2.6 and 2.8.
