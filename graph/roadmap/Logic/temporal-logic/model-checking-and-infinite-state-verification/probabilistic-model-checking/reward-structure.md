# Reward structures

A reward structure for a Markov decision process `M` with states `S`
and actions `A` is a pair `r = (r_state, r_action)` of a state reward function
`r_state : S → ℝ≥0` and an action reward function `r_action : S × A → ℝ≥0`, both with values in
the nonnegative reals. Action rewards are also called transition, impulse or state-action
rewards.

## Sources

- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for probabilistic systems*, SFM 2011, LNCS 6659, §3, Definition 5. https://www.prismmodelchecker.org/papers/sfm11.pdf
