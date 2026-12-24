# Is Deterministic

A register automaton with simultaneous writes is deterministic if exactly one location is
initial and rules with the same source and letter agree on both the write set and destination
whenever some valuation and input atom satisfy both guards. Even unreachable valuations count;
there need not be an enabled rule.
