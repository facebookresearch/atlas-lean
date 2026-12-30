# Acceptance by a realtime A1CA

`a1ca_accepts A w` holds when `A` accepts
the input word `w`. The input is read once, left to right, as `⊢w⊣`
(`extendInput`), and the counter starts at `0`. The automaton spends two steps on
each symbol `σ` of `⊢w⊣`: each step, from state `s` with
counter value `c`, branches over the pairs `(s', d)` in
`A.trans s σ (counterTest c)`, moves to `s'` and adds `d.toInt` to the counter;
the counter is tested again before the second step, and the head moves to the
next symbol only after it. The computation on `w` is the tree of configurations
(state, head position, counter value) rooted at the initial state `s₁` with the
head on `⊢` and counter `0`. A leaf is true when the computation ends, after
reading `⊣`, in the accepting state `A.accept`, and false otherwise. In particular,
a branch that gets stuck early rejects, even in a universal state. An internal
node is true if and only if some child is true for an existential state
(`StateKind.ex`), or every child is true for a universal state (`StateKind.univ`).
The automaton accepts `w` when the root is true.

## Sources

- [H. G. Demirci, M. Hirvensalo, K. Reinhardt, A. C. C. Say and A. Yakaryılmaz, *Alternating, private alternating, and quantum alternating realtime automata* (§§1–2) (not read; unverified)](<https://arxiv.org/abs/1407.0334v5>).
