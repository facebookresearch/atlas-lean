# Tree Like From

The use-once check, with `U` the clauses already used in their current stay in memory.
Each inference must use two distinct unused premises, since both parent slots count as uses.
Explicit erasure permits a later use after reintroduction; keeping a premise in memory does not.
