# Equivalence of deterministic Büchi transducers is undecidable

For every fixed arity $k\ge2$, there is no algorithm that takes two [deterministic Büchi transducers](deterministic-buchi-transducer.md) $A$ and $B$ with the same tape alphabets $\Sigma_1,\ldots,\Sigma_k$ and decides whether $R_\omega(A)=R_\omega(B)$ as subsets of $\Sigma_1^\omega\times\cdots\times\Sigma_k^\omega$.

The binary case uses a many-one reduction from finite-word intersection emptiness. The higher arities follow by adding dummy tapes. By contrast, equivalence of deterministic transducers on finite words is decidable (Bird; Harju and Karhumäki).

## Depends on

- [Deterministic Büchi transducer](deterministic-buchi-transducer.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Intersection emptiness for deterministic transducers on finite words is undecidable](deterministic-finite-transducer-intersection-emptiness.md)
- [Marked-block reduction to deterministic Büchi transducer equivalence](marked-block-reduction-for-buchi-transducer-equivalence.md)

## Sources

- C. Löding and C. Spinrath, *Decision Problems for Subclasses of Rational Relations over Finite and Infinite Words*, DMTCS 21(3), 2019, Article 4, [doi:10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), [arXiv:1803.06140v5](https://arxiv.org/abs/1803.06140v5), Theorem 2 and the introduction to Section 3.
