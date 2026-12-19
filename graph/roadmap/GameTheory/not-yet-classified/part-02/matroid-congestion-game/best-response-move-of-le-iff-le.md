# Best responses depend only on the order of the delays

Let `G` be a matroid congestion
game with `n` players, and let `G'` be a congestion game with the same strategies and resource
sets, `G'.uses = G.uses`, whose delays order the pairs of a resource and a load in `[1, n]` as
those of `G` do: `G.delay e k ≤ G.delay f k' ↔ G'.delay e k ≤ G'.delay f k'` for all resources
`e, f` and all `k, k'` with `1 ≤ k, k' ≤ n`. Then every best-response move of `G` is a
best-response move of `G'`.

Ackermann, Röglin and Vöcking's version (Lemma 2.6): for natural-number delays in a matroid
congestion game, a best response that strictly decreases a player's delay strictly decreases it
under the ranked delays as well.

## Sources

- H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of 18 December 2007 (the version read): Lemma 2.6; that the move is a best response for `G'` is derived here.
