# Randomized promise accuracy

`IsAccurateOn P f D ε` holds when the worst-case
error (`RandomizedProtocol.error`) on every promise pair `(x, y) ∈ D` is at most `ε`;
outside `D` anything may happen. The total-function case is `D = Set.univ`.
