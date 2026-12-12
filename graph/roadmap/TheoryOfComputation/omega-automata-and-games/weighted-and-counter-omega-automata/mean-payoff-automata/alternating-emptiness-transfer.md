# The threshold transfer to alternating emptiness

The proof sketch of Theorem 5 of Chatterjee and coauthors calls for reducing quantitative universality of nondeterministic mean-payoff automata to quantitative emptiness of alternating ones. The input universality test compares the supremum of the run payoffs with a rational threshold on **every** infinite word. The target emptiness test asks for **some** infinite word whose alternating word value is at least the output threshold.

An expansion should specify the effective transformation of automaton and threshold, whether the answer is preserved or reversed, and how the comparison at equality is handled. It should distinguish lower and upper mean payoff wherever the construction exchanges them.

## Depends on

- [Mean-payoff automata and their quantitative decision problems](mean-payoff-automata-and-their-quantitative-deci.md)
- [Word values of alternating mean-payoff automata](alternating-word-value.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, [“Mean-Payoff Automaton Expressions”](https://doi.org/10.1007/978-3-642-15375-4_19), CONCUR 2010, §§2 and 5; [full version](https://arxiv.org/abs/1006.1492v1), Appendix B, opening paragraph of the proof of Theorem 5.
