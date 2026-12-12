# Valid, basic, and monotone utility games

Players choose elements of finite strategy
sets `S i`; the underlying `StrategicGame` supplies real utilities and nonempty strategy
sets. The player type is finite so that the chosen set and total utility are finite.
Social value `V` depends only on the chosen set. Validity means submodularity, total utility
at most social value, and each utility at least that player's marginal contribution.
Basicness adds exact equality with the marginal contribution. Monotonicity of `V` is a
separate predicate. Omitting a player leaves elements also selected by other players present.

## Sources

- E. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3; A. Vetta, "Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions", FOCS 2002, §2.3.
