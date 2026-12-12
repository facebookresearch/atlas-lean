# Robustness against indirect invasions in a symmetric game

In the symmetric two-player
game in which `E a b` is the payoff of the strategy `a` against the strategy `b`, the strategy `s`
is robust against indirect invasions when it is neutrally stable and no strategy can invade
(`CanInvade`) any strategy `s'` reached from `s` by a finite chain `s = s₀, s₁, …, sₙ = s'`,
`n ≥ 0`, in which each `sᵢ₊₁` is a neutral mutant of `sᵢ` (`IsNeutralMutant`).

## Sources

- J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 2.2 (a neutrally stable strategy that resists indirect invasions, in which neutral mutants open the door to strategies that could not invade by themselves, is robust against indirect invasions, after van Veelen 2012) and Section 5.1 (an indirect invasion is a chain of strategies, each in `SE` of the one before, followed by one in `SB` of the last); chains of length `0` are included here.
