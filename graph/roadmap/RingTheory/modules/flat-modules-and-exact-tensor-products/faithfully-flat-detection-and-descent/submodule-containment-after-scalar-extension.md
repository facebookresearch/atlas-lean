# Faithfully flat scalar extension detects containment of submodules

Let $R$ be a commutative ring with identity and $A$ a unital, not necessarily commutative, $R$-algebra which is faithfully flat as an $R$-module. Let $P$ and $Q$ be $R$-submodules of an $R$-module $M$. Denote by $P_A$ the image of $A\otimes_R P\to A\otimes_R M$ and similarly by $Q_A$ the image for $Q$, with $A$ acting on the left. Then

$$P_A\subseteq Q_A\quad\Longleftrightarrow\quad P\subseteq Q.$$

Both submodules upstairs are obtained from the specified submodules of $M$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, solution to (9.4), p. 188, for the image–kernel containment test using the vanishing of a composite after applying an exact faithful functor.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.164.1, proof, Tag 033E](https://stacks.math.columbia.edu/tag/033E), for the case of a chain of ideals and a commutative scalar algebra; the pinned statement compares arbitrary submodules and allows a noncommutative scalar algebra.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.baseChange_le_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L614 "Submodule.baseChange_le_iff").
