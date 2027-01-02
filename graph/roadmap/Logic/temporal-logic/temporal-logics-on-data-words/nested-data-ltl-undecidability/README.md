# Nested data LTL undecidability

Satisfiability of [nested data LTL](../nested-data-ltl.md) (ND-LTL) over multi-attributed data words is undecidable over both finite and infinite words, and satisfiability of its class-past fragment ND-LTL$^-$ (omitting $\mathsf X^{=}$ and $\mathsf U^{=}$) is already undecidable over infinite words (Theorem 5 of Decker, Habermehl, Leucker and Thoma).

By contrast, satisfiability of ND-LTL$^+$ over finite and infinite data words and of ND-LTL$^-$ over finite data words is decidable (Section 6.2, Theorem 7, p. 16 of arXiv:1404.6064v1) and Ackermann-hard (Section 5, Theorem 4, p. 12). Extending basic data LTL fragments BD-LTL$^+$ or BD-LTL$^-$ with unrestricted tuple navigation is already undecidable (Section 5, Proposition 2, p. 11; Appendix C, p. 20), and emptiness of prefix-closed nested data automata (pNDA) over infinite data words is undecidable (Section 6.2, Corollary 1, p. 16).

- [Reset multi-counter systems](reset-multi-counter-systems.md)
- [Operational semantics of reset multi-counter systems](operational-semantics-of-reset-multi-counter-systems.md)
- [Repeated control-state reachability in reset multi-counter systems is undecidable](rmcs-repeated-control-state-reachability-is-undecidable.md)
- [Encoding reset multi-counter system runs in ND-LTL⁻](encoding-rmcs-runs-in-nd-ltl-minus.md)
- [Repeated control-state reachability in rMCS reduces to infinite-word ND-LTL⁻ satisfiability](rmcs-repeated-reachability-reduces-to-nd-ltl-minus.md)
- [Encoding zero-tested finite counter runs in ND-LTL](finite-zero-test-runs-in-nd-ltl.md)
- [Two-counter machine halting reduces to finite-word ND-LTL satisfiability](minsky-halting-reduces-to-finite-nd-ltl.md)
- [Finite-word satisfiability of ND-LTL is undecidable](nd-ltl-finite-satisfiability-is-undecidable.md)
- [Infinite-word satisfiability of ND-LTL⁻ is undecidable](nd-ltl-minus-infinite-satisfiability-is-undecidable.md)
- [Satisfiability of nested data LTL is undecidable](satisfiability-of-nested-data-ltl-is-undecidable.md)

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 2 (p. 5), Section 5 (Proposition 2, Lemma 4, Theorems 4 and 5, pp. 11-12), Section 6.2 (Theorem 7 and Corollary 1, p. 16), and Appendix C (pp. 20-21).
