# Recognizing words with nonidentity image in a finite quotient

Fix a finite presentation $G=\langle A\mid R\rangle$ and number the generators in $A$. Encode words as finite strings of numbered generators and their formal inverses, with the empty string representing the identity. A word is reduced if it has no adjacent pair of mutually inverse letters. The set of reduced words whose represented elements have nonidentity image under the natural map $G\to\widehat G$ is recursively enumerable: for this fixed presentation, an algorithm on reduced-word inputs halts exactly when the input word has nonidentity image in some finite quotient of $G$. Here a finite quotient is a finite group equipped with a surjective homomorphism from $G$.

## Depends on

- [Group](../../group-basics/group.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Profinite completion](../profinite-rigidity/profinite-completion.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), 839–874, doi:10.1007/s00222-015-0578-8; arXiv:1401.2273v3, Section 2, proof of Theorem 2.1, p. 6.
