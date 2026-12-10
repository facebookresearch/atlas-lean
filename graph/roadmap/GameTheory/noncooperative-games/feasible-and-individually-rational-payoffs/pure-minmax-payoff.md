# Pure minmax payoff

**Pure minmax payoff** of player `i`: `min_{a₋ᵢ} max_{aᵢ} u_i(aᵢ, a₋ᵢ)`, where the other
players are restricted to pure actions (deterministic punishments). Player `i`'s own entry of
the minimizing profile `a` is overwritten by `Function.update a i b` and so does not matter. This
is the convention of Osborne and Rubinstein §8.5. It is never below the mixed minmax payoff
(`minmaxPayoff_le_pureMinmaxPayoff`) and can be strictly above it, as in matching pennies.
