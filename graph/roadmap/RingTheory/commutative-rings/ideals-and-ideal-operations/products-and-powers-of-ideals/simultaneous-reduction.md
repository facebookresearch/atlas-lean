# Simultaneous reduction of module elements at comaximal ideals

Let $R$ be a commutative ring with identity, $M$ any $R$-module, and $(I_j)_{j\in J}$ a finite family of pairwise comaximal ideals of $R$. Thus $I_i+I_j=R$ for distinct indices. Define the simultaneous reduction map

$$\rho:M\longrightarrow\prod_{j\in J}(R/I_j)\otimes_R M,\qquad m\longmapsto (1\otimes m)_{j\in J}.$$

The map $\rho$ is surjective. In particular the proposed residues may be prescribed independently; $M$ need not be free or finitely generated.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (1.14)(4), p. 5, for the regular module (the ring Chinese remainder theorem).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 02M9](https://stacks.math.columbia.edu/tag/02M9), proof hints of Lemma 10.78.7, for simultaneous lifting to a module at its finitely many maximal ideals. The pinned result allows arbitrary pairwise comaximal ideals and arbitrary modules.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.pi_tensorProductMk_quotient_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/ChineseRemainder.lean#L40 "Ideal.pi_tensorProductMk_quotient_surjective").
