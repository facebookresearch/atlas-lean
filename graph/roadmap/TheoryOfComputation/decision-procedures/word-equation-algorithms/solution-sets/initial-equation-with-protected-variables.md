# The initial equation with protected variables

Consider a preprocessed system $U_i=V_i$ ($1\le i\le s$) over a finite constant alphabet $D$ with fixed-point-free letter involution and a disjoint variable alphabet $\Omega$ with involution. A substitution respects involution, fixes constants and assigns words in $D^*$ to the variables. Introduce a fresh marker $\#$ with $\bar{\#}=\#$ and put

$$
U'=U_1\#\cdots\#U_s,\qquad V'=V_1\#\cdots\#V_s.
$$

Enumerate $D\cup\Omega=\{x_1,\ldots,x_\ell\}$ with the selected output variables $X_1,\ldots,X_k$ first, in their chosen order. The initial word is

$$
W_{\mathrm{init}}=
\#x_1\#\cdots\#x_\ell\#U'\#V'\#\overline{U'}\#\overline{V'}\#\bar x_\ell\#\cdots\#\bar x_1\#.
$$

The initial equation is $W_{\mathrm{init}}=\overline{W_{\mathrm{init}}}$, where the bar reverses a word and involutes its letters. For the substitutions above, $\sigma(U')=\sigma(V')$ if and only if $\sigma(W_{\mathrm{init}})=\sigma(\overline{W_{\mathrm{init}}})$. The first $k$ fields record the selected variable images. Finite-monoid constraints on the substitution remain separate from this equality.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Coding self-involuting constants](coding-self-involuting-constants.md)
- [An involution on letters induces one on words](../word-involution-involutive.md)

## Proof depends on

- [The word involution reverses products](../word-involution-mul.md)

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), §§2.2 and 3.5, “The initial equation.”
