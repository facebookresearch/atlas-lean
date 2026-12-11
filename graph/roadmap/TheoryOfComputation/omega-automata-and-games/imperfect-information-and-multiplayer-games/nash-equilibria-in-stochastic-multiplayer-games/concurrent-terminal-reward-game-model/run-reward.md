# Run Reward

The first final state supplies the payoff; nontermination pays zero. This reward is defined
on every state sequence. Bouyer, Markey and Stan (Section 2) define terminal rewards on runs only:
`0` if the run never terminates and the reward of `f` if it visits the final state `f`; final
states are absorbing, so a run visits at most one.
