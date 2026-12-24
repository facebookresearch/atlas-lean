# The existential theory of integer pairs with addition, divisibility, zero-test and swapping is undecidable

Let $\mathcal{S} = \langle \mathbb{Z} \times \mathbb{Z}, +, \mid, \mathcal{Z}, \mathcal{W} \rangle$ where $+$ denotes component-wise addition of pairs of integers, $\mid$ denotes a binary relation such that for all $n,m,s \in \mathbb{Z}$, $(n,1) \mid (m,s)$ if and only if $m = ns$, $\mathcal{Z}$ denotes a unary predicate such that for all $n,m \in \mathbb{Z}$, $\mathcal{Z}(n,m)$ if and only if $m = 0$, and $\mathcal{W}$ denotes a binary predicate such that for all $m,n,r,s \in \mathbb{Z}$, $\mathcal{W}((m,n),(r,s))$ if and only if $m = s$ and $n = r$.

The existential theory of $\mathcal{S}$, the set of existential first-order sentences in its language that are true in $\mathcal{S}$, is [undecidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

- Define the positive-existential theory of a structure: the set of existential first-order sentences without negation in its language that are true in it (used without proof in Eisentraeger, 2006, arXiv:math/0609540v1, proof of Proposition 2.2).
- Prove that the positive-existential theory of the integers with addition and multiplication is undecidable (used without proof in Eisentraeger, 2006, arXiv:math/0609540v1, proof of Proposition 2.2).

## Sources

- Kirsten Eisenträger (Eisentraeger), *Hilbert's tenth problem for function fields of varieties over $\mathbb{C}$*, Int. Math. Res. Not. 2004, no. 59, 3191–3205, https://doi.org/10.1155/S1073792804141354, arXiv:math/0609540v1, Proposition 2.2 and its proof.
- arXiv:math/0609540v1 (2006), read; published as Kirsten Eisenträger, *International Mathematics Research Notices* 2004, no. 59, 3191–3205.
