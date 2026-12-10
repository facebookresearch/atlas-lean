# Approximating the entangled value of a nonlocal game is undecidable

There is no algorithm that, given a two-prover one-round game $G$ promised to satisfy $\omega^*(G) = 1$ or $\omega^*(G) \le 1/2$, decides which case holds.

## Proof sketch

A decision procedure for the promise problem would decide the halting problem through $M \mapsto G_M$.

## Remarks

Proved in Lean in this form: Thomas Vidick's [`vidick/MIPRE-formalization` at commit 7798a80300e1c63b783c214f9e0cd9c00a8721b6](https://github.com/vidick/MIPRE-formalization/tree/7798a80300e1c63b783c214f9e0cd9c00a8721b6) proves `MIPRE.Palomar.quantumValue_uncomputable`, stated in `Palomar/Challenge.lean` as `theorem quantumValue_uncomputable : ¬ ∃ f : GameData → Bool, Computable f ∧ (∀ g, quantumValue g.toGame = 1 → f g = true) ∧ (∀ g, quantumValue g.toGame ≤ 1 / 2 → f g = false)`. Its game class is narrower than that of the statement above: `GameData` describes synchronous games, with the same question and answer alphabets for both provers and natural-number question weights. Its value `quantumValue` is the supremum over finite-dimensional tensor-product strategies with projective measurements. The Palomar registry entry [PALOMAR-2026-10-09-000012, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-09-000012&version=1), registered on 9 October 2026, records the check of 8 October 2026: the Lean comparator matched `Palomar/Solution.lean` to `Palomar/Challenge.lean`, and the con-ron, nanoda and Lean default kernels accepted the proof, with no axioms beyond `propext`, `Quot.sound` and `Classical.choice`.

## Depends on

- [Uniformly generated families of two-prover one-round games](uniformly-generated-game-families.md)

## Proof depends on

- [The halting problem reduces to the entangled value gap problem](halting-problem-reduces-to-entangled-value-gap.md)
- [The halting problem is undecidable by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", arXiv:2001.04383v4, Section 12, Theorem 12.6. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 8 December 2026). An abridged version is the Research Highlight in Communications of the ACM 64(11) (2021), 131–138, under the co-chairs' note "The following paper is unusual in that it is still under review." (emphasis not reproduced).
