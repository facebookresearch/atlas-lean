# Ex post efficient, boundedly invariant, strategy-proof mechanisms are not sd-dominated

On the [acceptable domain](random-assignment-on-the-acceptable-domain.md), let $g$ be a mechanism that is ex post efficient, satisfies bounded invariance and is strategy-proof. Then no mechanism that satisfies bounded invariance and is strategy-proof sd-dominates $g$.

## Depends on

- [Random assignment on the acceptable domain](random-assignment-on-the-acceptable-domain.md)

## Proof depends on

None among these pages.

Suppose a boundedly invariant, strategy-proof $f$ sd-dominates $g$, so that the set of profiles where $f$ and $g$ give some agent different random assignments is nonempty. If every agent ranks a different object first, ex post efficiency gives each agent its top object with probability one under $g$, and so under $f$; so at the profiles in this set some object is ranked first by no agent. A first lemma shows that under an ex post efficient $g$, and under any $f$ that sd-dominates it, an agent never receives an object that it ranks below every object that no agent ranks first. Enumerating the objects as $z_1, \dots, z_n$, the source then shrinks the set of profiles where $f$ and $g$ differ, at step $t$ keeping the profiles at which $z_t$ is ranked as low as possible relative to the objects no agent ranks first, measured lexicographically over agents. Each step keeps the set nonempty, and in a sequence of lemmas, using bounded invariance and strategy-proofness of both mechanisms and the first lemma, the source shows that at the remaining profiles $f$ and $g$ assign $z_1, \dots, z_t$ with the same probabilities. After $n$ steps $f$ and $g$ agree on every object at a profile where they were supposed to differ, a contradiction.

## Sources

- Christian Basteck and Lars Ehlers, "On (constrained) efficiency of strategy-proof random assignment", Econometrica 93 (2025), 569–595, Section 4, Theorem 2, and its proof in Appendix B; read in the published article. <https://doi.org/10.3982/ECTA22762>
