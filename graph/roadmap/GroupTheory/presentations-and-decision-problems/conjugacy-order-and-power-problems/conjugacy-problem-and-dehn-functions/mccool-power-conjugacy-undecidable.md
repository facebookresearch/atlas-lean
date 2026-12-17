# Power conjugacy is undecidable in McCool's group

Let $\phi:\mathbb{Z}_{>0}\to\mathbb{Z}_{>0}$ be a computable injection with undecidable range: an algorithm computes $\phi(n)$ for each positive integer $n$, but no algorithm halts on every positive integer and decides membership in the range of $\phi$. For McCool's group $\Pi_2(\phi)$, no algorithm halts on every pair of finite words in the indexed generators $y_n,z_n$ and their inverses and decides whether their values $u,v$ satisfy $g u^k g^{-1}=v^l$ for some $g\in\Pi_2(\phi)$ and nonzero integers $k,l$. A word's value is the product of its letters in order, with the empty word representing the identity.

## Depends on

- [McCool's group for an injection](mccool-group-presentation.md)
- [Word Value](../conjugacy-problem-in-group-extensions/word-value.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Conjugate powers of McCool's paired generators detect the range](mccool-conjugate-powers-range.md)

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Algorithmic problems in groups with quadratic Dehn function", Groups, Geometry, and Dynamics 16 (2022), no. 4, 1289–1339, doi:10.4171/GGD/694; arXiv:2012.10417v1, Section 7, proof of Theorem 1.3(2).
