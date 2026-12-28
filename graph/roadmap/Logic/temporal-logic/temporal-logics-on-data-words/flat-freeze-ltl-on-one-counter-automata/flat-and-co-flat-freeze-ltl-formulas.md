# Flat and co-flat freeze LTL formulas

A formula $\varphi$ of [freeze LTL](freeze-ltl-with-order-tests.md) is *flat* if every occurrence in $\varphi$ of a subformula $\varphi_1 \,\mathsf U\, \varphi_2$, and every occurrence of a subformula $\varphi_2 \,\mathsf R\, \varphi_1$, obeys this rule: when an even number of negations lie above the occurrence, $\varphi_1$ contains no freeze quantifier, and when an odd number do, $\varphi_2$ contains none. Thus, under an even number of negations, neither the left argument of an until nor the right argument of a release contains a freeze quantifier, and under an odd number of negations, neither the right argument of an until nor the left argument of a release does. Only freeze quantifiers are restricted: register tests may occur anywhere, and a formula with no until and no release, or with no freeze quantifier, is both flat and co-flat.

A formula $\varphi$ is *co-flat* when $\neg\varphi$ is flat.

## Remarks

The source's claims beyond the statement above. The flat sentence $\mathsf F\, {\downarrow_r} \mathsf G\, (({\lt}\, r) \vee ({=}\, r))$ holds on an infinite run of a [one-counter automaton](one-counter-automata-with-state-labels.md) exactly when the run takes only finitely many counter values. For propositions $\mathit{req}$ and $\mathit{serve}$, the sentence $\mathsf G\, {\downarrow_r} (\mathit{req} \to \mathsf F (\mathit{serve} \wedge ({=}\, r)))$, expressing that each request is later served at the counter value current when it was made, is not flat, but its negation is flat, so it is co-flat (Example 2.4).

## Depends on

- [Freeze LTL with order tests on infinite data words](freeze-ltl-with-order-tests.md)

## Proof depends on

None.

## Sources

- B. Bollig, K. Quaas and A. Sangnier, *The complexity of flat freeze LTL*, Logical Methods in Computer Science 15(3), paper 33 (2019), doi:10.23638/LMCS-15(3:33)2019, read in arXiv:1609.06124v8, the journal version: Definition 2.3 and Example 2.4 (§2.2, p. 33:6) for flat formulas; §5, p. 33:18, for co-flat formulas. <https://arxiv.org/abs/1609.06124v8>
