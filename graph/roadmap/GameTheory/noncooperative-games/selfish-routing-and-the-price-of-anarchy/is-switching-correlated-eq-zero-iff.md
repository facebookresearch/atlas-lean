# Remappings and single switches at zero error

Let $I$ be a finite set of players with finite action sets $S_i$, and write $S=\prod_{i\in I}S_i$
for the set of profiles. Let $c_i:S\to\mathbb R$ be player $i$'s cost and let
$\psi:S\to\mathbb R$ be any weights. The following conditions are equivalent:

- $\psi$ is a probability distribution and no player $i$ can lower expected cost by applying
  any [remapping](is-switching-correlated-eq.md) $\phi:S_i\to S_i$ to the recommended action $s_i$.
- $\psi$ is a [correlated equilibrium](../correlated-equilibria/is-correlated-eq.md): it is a
  probability distribution and no player $i$ can lower expected cost by changing a single
  recommendation $a\in S_i$ to $b\in S_i$ while following every other recommendation.

Both tests average over the full profile $s$ drawn from $\psi$, with the other players following
recommendations. Both require nonnegative weights summing to one, so both fail if $S$ is empty.
With no players, only the probability requirement remains.
