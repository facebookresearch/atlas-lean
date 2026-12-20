# Middle exactness after adic completion of a short exact sequence

Let $R$ be a commutative Noetherian ring with identity, $I\subseteq R$ an ideal, and $0\to L\xrightarrow{f}M\xrightarrow{g}N\to0$ a short exact sequence of $R$-modules. Suppose $M$ is finitely generated. After $I$-adic completion the image of $\widehat f:\widehat L\to\widehat M$ equals the kernel of $\widehat g:\widehat M\to\widehat N$.

## Related results

- [Completion preserves an injection into a finite module over a Noetherian ring](completed-injection-into-a-finite-module.md)
- [Surjectivity modulo the ideal suffices for surjectivity on completions](surjectivity-after-reduction-modulo-the-ideal.md)
- [Artin–Rees for a stable filtration](https://github.com/facebookresearch/atlas-lean/blob/3f4a43c97b360db039ec26f1b8b809de026c8d08/graph/roadmap/RingTheory/local-rings/adic-completion/artin-rees-and-krull-intersection/artin-rees-stable-filtration.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (22.17), p. 134; the source presents the short exact sequence with all modules finite. The declaration assumes finiteness of the middle module explicitly and concludes middle exactness.
- The Stacks Project, [Commutative Algebra, Lemma 10.97.1 (Tag 00MA)](https://stacks.math.columbia.edu/tag/00MA), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (2), for the middle term of the completed sequence.
- Mathlib: [AdicCompletion.map_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Exactness.lean#L182 "AdicCompletion.map_exact").
