# Acceptance by a realtime A1CA

`a1ca_accepts A w` holds when `A` accepts
the input word `w`. The input is read once, left to right, as `⊢w⊣`
(`extendInput`), and the counter starts at `0`. The automaton spends two steps on
each symbol `σ` of `⊢w⊣` (source Section 2): each step, from state `s` with
counter value `c`, branches over the pairs `(s', d)` in
`A.trans s σ (counterTest c)`, moves to `s'` and adds `d.toInt` to the counter;
the counter is tested again before the second step, and the head moves to the
next symbol only after it. The computation on `w` is the tree of configurations
(state, head position, counter value) rooted at the initial state `s₁` with the
head on `⊢` and counter `0`. A leaf is true when the computation ends, after
reading `⊣`, in the accepting state `A.accept`, and false otherwise; an
existential node (`StateKind.ex`) is true when some child is true and a universal
node (`StateKind.univ`) when all children are true. The automaton accepts `w`
when the root is true.

## Sources

- H. G. Demirci, M. Hirvensalo, K. Reinhardt, A. C. C. Say and A. Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", Logical Methods in Computer Science 15(3), 2019, paper 22, doi 10.23638/LMCS-15(3:22)2019 (arXiv:1407.0334v5), Section 2 (the definitions of realtime AFAs and A1CAs, with two steps on each symbol) and the conventions of Section 1 (end-markers `⊢`, `⊣` with `Σ̃ = Σ ∪ {⊢, ⊣}`).
