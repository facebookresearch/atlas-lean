# The common padding witness in the binary grammar reduction

Let $G_1,G_2$ be context-free grammars in Chomsky normal form over a finite alphabet $\Sigma$, with disjoint languages containing no word of length less than two. Let $G'_1,G'_2$ be their bracketed grammars with empty filler trees, and fix a regular word language $R$ separating $L(G'_1)$ from $L(G'_2)$ over the extended alphabet.

There exist three words $e_L,e,e_R$ over the two bracket symbols such that, for both $i\in\{1,2\}$ and every $w=t_1\cdots t_n\in L(G_i)$, some $w'\in L(G'_i)$ is syntactically equivalent for $R$ to

$$
e_Lt_1et_2e\cdots et_ne_R.
$$

The same three words work for all derivations in both grammars. Syntactic equivalence means that substituting one word for the other between any prefix and suffix does not change membership in $R$.

## Proof idea

Let $m$ be the number of elements in the syntactic monoid of $R$. Take $\omega=m!$ and $\nu=\omega-1$. For a binary rule $N\to KL$, the filler productions surround $K'$ by bracket words $b_1,b_2$ and $L'$ by bracket words $c_1,c_2$. In the construction of $c_1,c_2$, the leading block of $c_1$ and the trailing block of $c_2$ both have exponent $\nu$. Writing $\ell,r$ for the opening and closing brackets, respectively, set

$$
e_L=\ell b_1,\qquad e=b_2c_1,\qquad e_R=c_2r.
$$

Then $N'$ derives $e_L K' e L' e_R$. Following the original derivation gives a word in $L(G'_i)$ with the original terminals in order. Write $\equiv_R$ for syntactic equivalence. The identities

$$
e_Le_L\equiv_R e_L,\qquad e_Re_R\equiv_R e_R,\qquad ee_L\equiv_R e,\qquad e_Re\equiv_R e
$$

reduce the extra blocks at the ends and between adjacent terminals to the displayed padding.

## Depends on

- [The bracketed grammar with empty filler trees](bracketed-grammar.md)
- [Regular separation of two word languages](regular-separation.md)
- [Syntactic equivalence](../../../regular-languages/syntactic-monoids/syntactic-monoid/syntactic-rel.md)

## Proof depends on

- [A common idempotent exponent for syntactic equivalence](syntactic-exponent.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579), Lemmas 4.3 and 4.5; §5, equations (15)–(20) and the four syntactic equivalences in the binary construction.
