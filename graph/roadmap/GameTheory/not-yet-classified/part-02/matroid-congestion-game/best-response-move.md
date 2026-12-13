# Best-response move

For costs `cost i s` of the players `i` at the profiles `s`, the
profile `t` is reached from `s` by a best-response move when, for some player `i` and strategy
`a`, `t = Function.update s i a`, the strategy `a` minimizes `cost i (Function.update s i b)` over
all strategies `b` of `i`, and `cost i t < cost i s`.

## Sources

- introduced here, for the steps of best response sequences of H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of 18 December 2007 (the version read), §1.1, which are stated there for congestion games whose strategies are sets of resources, with natural-number delays: a strategy change to a best response, a strategy minimizing its player's delay against the other players' strategies, that strictly decreases that delay (§1.1).
