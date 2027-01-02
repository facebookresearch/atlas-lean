# Parallel maps of étale neighborhoods have an étale coequalizer

**Lemma (Stacks Project, Lemma 15.12.1, proof, filteredness paragraph).** Let $A$ be a commutative ring, $I$ an ideal of $A$, and $B$ and $C$ étale $A$-algebras for which the canonical maps $A/I\to B/IB$ and $A/I\to C/IC$ are isomorphisms. Let $u,v:B\to C$ be $A$-algebra maps. Form $T=C\otimes_{u,B,v}C$ using $u$ on the first copy of $C$ and $v$ on the second. Use the natural map $C\otimes_A C\to T$ and the multiplication map $C\otimes_A C\to C$ to form

$$
D=T\otimes_{C\otimes_A C} C.
$$

Then $D$ is étale over $A$, and the map $C\to D$ from the last factor is a coequalizer of $u$ and $v$ in commutative $A$-algebras.

## Depends on

- [Étale neighborhoods that preserve the quotient by the ideal](etale-neighborhoods.md)
- [Universal-property criterion for a pushout square of algebras](../../algebras-and-differentials/tensor-products-and-base-change-of-algebras/is-pushout-of-forall-exists-unique-alg-h.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.1, proof, filteredness paragraph: the displayed coequalizer and its étaleness](https://stacks.math.columbia.edu/tag/0A02).
