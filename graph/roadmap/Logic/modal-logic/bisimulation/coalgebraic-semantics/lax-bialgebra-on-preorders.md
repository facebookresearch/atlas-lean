# Lax bialgebra on preorders

Let $\mathrm{Pre}$ be the category of sets with reflexive, transitive relations and monotone maps. Let $T,F:\mathrm{Pre}\to\mathrm{Pre}$ be endofunctors and let $\lambda:TF\Rightarrow FT$ be a natural transformation. A lax bialgebra for $\lambda$ consists of a preorder $X$, a monotone algebra map $\alpha:TX\to X$, and a monotone coalgebra map $\xi:X\to FX$ such that

$$
F(\alpha)\circ\lambda_X\circ T(\xi)\le \xi\circ\alpha.
$$

The inequality is between maps $TX\to FX$: at each element of $TX$, the value on the left is below the value on the right in the preorder of $FX$.

## Depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](coalgebra-of-a-set-endofunctor.md)

## Proof depends on

None.

## Sources

- F. Bonchi, D. Petrişan, D. Pous and J. Rot, "Lax Bialgebras and Up-To Techniques for Weak Bisimulations", CONCUR 2015, LIPIcs 42 (2015), doi:10.4230/LIPIcs.CONCUR.2015.240, Section 3.3, Definition 14, p. 248.
