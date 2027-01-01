# Completed-rule Gaussian policies and prior-dependent admissibility

An *action* is a pair of a stop bit and a state. A *Gaussian policy* assigns to each seed a finite initial distribution on actions, transition probabilities from the current state and the exact labelled row to the next action, and a probability measure on unit outputs at each time and state. Its *value* is obtained by summing recursively the transition probabilities times the continuation value, evaluating the output test immediately on stopping, or at the horizon if it has not stopped. The policy is *completed* if each transition atom is almost-everywhere measurable for the product of the Gaussian row with the Lebesgue label, for almost every seed. A completed policy is *admissible for a prior* if, in addition, the iterated test value is almost-everywhere measurable under the product of the prior with the seed-rows probability, for every measurable nonnegative signal/output test bounded by one; *prior-dependent admissibility* is this property of the pair of a completed policy and a prior. The *success* of a completed policy admissible for a prior is the nonnegative lower integral of the iterated angle or chord event under that product. Model-admissibility at every prior is a separate hypothesis, not part of these definitions. In ambient dimension $d\ge2$, with $n=\lfloor d/2\rfloor$, the *cube prior* samples $u$ uniformly from the half-side cube in $\mathbb R^n$ and maps it to the unit sphere of $\mathbb R^d$ by the coordinates $(u_i,\sqrt{1-u_i^2})$, $i=1,\dots,n$, scaled by $1/\sqrt n$, followed by a zero coordinate when $d$ is odd.

## Depends on

- [Action](../action.md)
- [Completed Rules](../completed-rules.md)
- [Admissible](../admissible.md)
- [Cube Prior](../cube-prior.md)
- [Seeded finite-state noiseless Gaussian learner](../seeded-noiseless-gaussian-learner.md)
- [Success](../success.md)

## Sources

- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MemoryPrecision.lean#L11-L127) (not read; unverified)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MemoryPrecision.lean#L316-L410) (not read; unverified)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MemoryPrecision.lean#L485-L486) (not read; unverified)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MemoryPrecision.lean#L719-L733) (not read; unverified)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
