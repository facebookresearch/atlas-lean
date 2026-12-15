# Strict decrease of the spherical code level rates, as a statement

This is the statement that, for every $0<s<1$ and every natural $r$, the level rates of the interlacing hierarchy decrease strictly,

$$L_{r+1}(s)<L_r(s),$$

where $L_r(s)$ is the infimum of $\Phi(a,b)$ over the level-$r$ interlacing arrays with $s<2\Gamma(a,b)$. The comparison includes the first step, from level zero. The source writes $\kappa_r$ for the level rate taken under the non-strict constraint $2\Gamma_r\ge s$, with arrays indexed from one. The folder indexes from zero, which leaves $\Gamma$ and $\Phi$ unchanged.

This is one half of the first conjunct of `strict_hierarchy` in the formal development below, where $L_r$ is its `levelRate`, the infimum under the strict constraint `s < 2 * Gamma a b`.

## Depends on

- [Interlaced variational objectives for spherical codes](interlaced-spherical-code-objectives.md)

## Proof depends on

- [Strict refinement of a weakly feasible spherical-code tuple, as a statement](strict-refinement-of-a-weakly-feasible-tuple.md), which turns a weakly feasible tuple into a strictly feasible one with a smaller objective, at a level that may change; the proof needs the level-controlled forms, opening a zero terminal coordinate at the same level and raising to the next level, rather than a refinement at some level $r'$.
- The source's proof of the full strict hierarchy, its Corollary 7.6, which rests on the construction of §§4 to 7 and Appendix A, beginning with the representation graphs of its §4; on its Proposition 7.3, whose first part opens a zero terminal coordinate at the same level and whose second part raises a tuple with positive terminal coordinate to the next level, each strictly increasing $2\Gamma$ and decreasing $\Phi$; and on its Lemma 7.5, the compactified limit datum of a sequence of strictly interlacing level-$r$ tuples with bounded exponents.

## Expansion

Break the proof down: state the two parts of Proposition 7.3, the opening of a zero terminal coordinate and the passage to the next level, the compactified limit datum of Lemma 7.5, and the passage from them to the strict inequality between the level infima, over §§4 to 7 and Appendix A of the source.

## Remarks

The source's claims beyond the statement above. On the constraint, p. 31, after Theorem 1.2: "the non-strict constraint $2\Gamma_r\ge s$ follows by approximating its equality boundary with parameters satisfying $2\Gamma_r>s$", so that $\kappa_r=L_r$. The source is an unrefereed preprint.

## Sources

- OpenAI, [`strict_hierarchy`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MetricCodes.lean), in `openai/ten-proofs` at revision `94bc0feb`, lines 114336 to 114345 of that file: a complete Lean proof, listed in that revision's `formalization.yaml` with `sorry_count: 0` and axioms `propext`, `Classical.choice` and `Quot.sound`, with the Comparator check configured in [`ComparatorChallenges/B_SphericalCodes.json`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.json), documented in that revision's `ComparatorChallenges/README.md`. Its first conjunct, for $0<s<1$, is `∀ r, levelRate (r+1) s < levelRate r s ∧ localizedLevelRate (r+1) s < localizedLevelRate r s`, whose first half is the statement above.
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (version of 6 August 2026; a preprint), as the readable account: §1, Corollary 1.3, p. 31, and the remark before it that the full strict hierarchy is proved in Corollary 7.6.
