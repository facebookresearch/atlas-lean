# Greedy Fill

The greedy fill loop. `placed` is the fixed prefix and `rem` the unplaced candidates in scan
order. A step places the first `a ∈ rem` whose score on the completion
`placed ++ a :: rem.erase a` is at most `targetScore`, and fails if there is none. The fuel is
the number of slots left: with no candidates left it succeeds at any fuel, including `0`, and
with candidates left and fuel `0` it fails. `greedyManipulation` supplies exactly the number
of remaining slots as fuel, so exhaustion cannot occur there.
