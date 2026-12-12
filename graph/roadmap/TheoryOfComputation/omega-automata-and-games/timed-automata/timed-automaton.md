# Timed Automaton

A timed automaton with finite locations, actions and clocks. Edges are given as a
relation over source, action, guard, reset set and target. `ceil` is a certified
per-clock ceiling covering every effective constant in every guard and invariant; it
is not claimed to be the least such maximum. Guards and invariants are diagonal-free
`ClockConstraint`s. The edge relation need not be finite: only the location, action
and clock types are.
