# The type-theoretic description axiom

Let $i\ge 1$ and let $\mathcal U_i$ be the $i$th predicative universe of the Calculus of Inductive Constructions. Write $\mathrm{Prop}$ for its impredicative sort of propositions. The level-$i$ type-theoretic description axiom, $\mathrm{TTDA}_i$, is the proposition that for every pair of types $A,B:\mathcal U_i$ and every relation $P:A\to B\to\mathrm{Prop}$,

$$
\bigl(\forall a:A\,\exists b:B\;P(a,b)\bigr)
\quad\Longrightarrow\quad
\exists f:(A\to B)\,\forall a:A\;P(a,f(a)).
$$

Both existential quantifiers are logical existentials in $\mathrm{Prop}$, not dependent sums.

## Depends on

None.

## Proof depends on

None.

## Sources

- Benjamin Werner, “Sets in Types, Types in Sets,” Theoretical Aspects of Computer Software (TACS 1997), 1997, [author’s 1997 PDF](https://www.lix.polytechnique.fr/Labo/Benjamin.Werner/publis/tacs97.pdf), Definition 12.
