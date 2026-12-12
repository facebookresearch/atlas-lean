# Undecidability of subword history equation solvability

There is no algorithm that, given a finite alphabet $\Sigma$ and two subword histories $H,K$
over $\Sigma$, decides whether $|w|_H=|w|_K$ for some word $w\in\Sigma^*$. The alphabet is
part of the input; the empty word is among the possible witnesses. The values are integers:
word monomials count scattered occurrences, and histories combine these counts by negation,
sum and product.

## Depends on

- [Solvability of a subword history equation](subword-equation-solvability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Evaluating a polynomial in letter counts](polynomial-in-letter-counts.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is recognizable by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Proof sketch

Seki uses one letter per variable of the input Diophantine equation. The constructed history
has value equal to the polynomial evaluated at the word’s letter counts; its value is compared
with zero, represented by the constant history $0\cdot\lambda$. Words with prescribed counts
are the interleavings of the corresponding repetitions of the letters.

## Sources

- S. Seki, “[Absoluteness of subword inequality is undecidable](https://doi.org/10.1016/j.tcs.2011.10.017),” *Theoretical Computer Science* 418 (2012), 116–120. [arXiv:1108.2758v1](https://arxiv.org/abs/1108.2758v1), §2, Theorem 1, reducing from Diophantine solvability; §1, Definition 1 for the semantics of a history.
- Z.-W. Sun, “Further results on Hilbert’s Tenth Problem,” *Science China Mathematics* 64 (2021), 281–306, [arXiv:1704.03504v7](https://arxiv.org/abs/1704.03504v7), §1, the undecidability of Hilbert’s tenth problem over the nonnegative integers following Matiyasevich’s theorem.
