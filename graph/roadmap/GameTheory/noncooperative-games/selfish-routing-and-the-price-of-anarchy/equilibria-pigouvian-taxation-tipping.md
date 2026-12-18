# Equilibria, Pigouvian taxation and tipping in interdependent security games

Let `c`,
`L`, `p` and `q` be the investment costs, losses, direct-loss probabilities and transmission
probabilities of the interdependent security game `G = interdependentSecurityGame c L p q` on a
finite player type `ι`, where investing is `true`; let `noContagionProb q i s` be the
probability that no contagion reaches player `i` at the profile `s`, and order profiles
pointwise, with `false < true`.

1. Investing is a best response of `i` to `s` if and only if
   `c i ≤ p i * L i * noContagionProb q i s`.
2. The incentive to invest, the cost saving
   `G.cost i (Function.update s i false) - G.cost i (Function.update s i true)`, is monotone in
   `s`: if `s ≤ s'`, it is at most the saving at `s'`, so it does not grow when fewer peers
   invest.
3. The iterates of the best-response map `bestResponse c L p q` from the all-unprotected
   profile are equal, from step `card ι` on, to one pure Nash equilibrium of `G`.
4. `G` has a pure Nash equilibrium.
5. In the symmetric game with cost `c₀`, loss `L₀`, direct-loss probability `p₀` and transmission
   probability `q₀` on `ι`, the probability that no contagion reaches a player when exactly `k`
   others do not invest is `π k = (1 - q₀) ^ k`; and, when `ι` is nonempty, all-invest and
   none-invest are both Nash equilibria if and only if `p₀ * L₀ * π (card ι - 1) ≤ c₀` and
   `c₀ ≤ p₀ * L₀`.
6. For the symmetric games on `Fin n` with fixed `c₀ > 0`, `L₀`, `p₀` and `q₀ > 0`, for all
   large `n`, investing is neither a weakly dominant (`StrategicGame.IsWeaklyDominant`) nor a
   strictly dominant strategy of any player.
7. For a tax `τ` on non-investment with `c i < τ` for every `i` (`taxedGame c L p q τ`),
   investing is strictly dominant for every player, all-invest is the only Nash equilibrium, and
   the point mass at all-invest is the only coarse correlated equilibrium (`IsCoarseCorrelatedEq`
   with error `0`).
8. Let `K` be a tipping coalition: at the profile where exactly the members of `K` invest,
   investing is a best response of every player outside `K`. Then, from every profile where the
   members of `K` invest, the best responses of the other players with `K` held at investing (the
   map `s ↦ (i ↦ if i ∈ K then true else bestResponse c L p q s i)`) reach all-invest in one round
   and stay there; and all-invest is a Nash equilibrium if and only if `c i ≤ p i * L i` for every
   `i ∈ K`.

## Sources

- Howard Kunreuther and Geoffrey Heal, *Interdependent Security*, Journal of Risk and Uncertainty 26 (2003), 231–249, cited by section of its working paper (NBER Working Paper 8871, 2002); Geoffrey Heal and Howard Kunreuther, *Interdependent Security: A General Model*, NBER Working Paper 10706 (2004), and *Modeling Interdependent Risks*, Risk Analysis 27 (2007), 621–634. Clauses 1 and 2 are the critical cost `cᵢ(K) = pᵢ (Lᵢ - qᵢ(K, N))` of Working Paper 10706, §3, equations (2) and (3), below which an agent invests and which rises with the set `K` of investing agents (for identical agents, Working Paper 8871, §2, "Multiple agents"). Clause 4 is Theorem 2 of Working Paper 10706, whose proof descends from the all-invest profile; neither paper states the ascending iteration of clause 3 or its bound of `card ι` rounds. Clause 5 is the range `c*(n, 0) ≤ c ≤ c**` with two equilibria of Working Paper 8871, §2, where `c** = p L` and, for the independent transmissions of its §4 ("Computer Security"), `c*(n, 0) = p (L - X(n, 0)) = p L (1 - q) ^ (n - 1)`; Proposition 3 of Working Paper 10706 states it with strict inequalities for heterogeneous agents. Clause 6 is Proposition 3 of Working Paper 8871, §4. Clause 7 concerns the tax of Working Paper 8871, §3 ("Taxation"), which makes an agent invest when no one else does once `t > c - p (L - X(n, 0))`; a tax above every cost exceeds the corresponding bound at every profile, and the uniqueness of the coarse correlated equilibrium is the standard consequence of strict dominance. Clause 8 is the critical coalition of Working Paper 10706, Definition 4 (§3.1, "Tipping"); its members keep investing at all-invest exactly when `cᵢ ≤ cᵢ(A - i) = pᵢ Lᵢ`.
