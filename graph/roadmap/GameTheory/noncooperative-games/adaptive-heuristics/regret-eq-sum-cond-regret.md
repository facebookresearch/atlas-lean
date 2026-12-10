# External regret is the sum of conditional regrets

For every history of `T` rounds, player
and comparator `a`, the total regret against always playing `a` equals `∑_j condRegret(j, a)`,
summed over all actions `j` of the player. The terms for actions never played are `0`, and so is
the term `j = a` (`condRegret_self`). These are totals; for `T > 0` the averages are
`condRegret / T`.
