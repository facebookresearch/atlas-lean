# Empty-word membership for nondeterministic checking stack automata with two counters is undecidable

No algorithm decides, given a one-way nondeterministic checking stack automaton with two reversal-bounded counters, whether it accepts the empty word. Thus its general membership problem is undecidable even with the input fixed.

**Theorem.** For $\mathrm{NCSACM}(2)$, in the sense of [checking stack automata with reversal-bounded counters](checking-stack-automata-with-reversal-bounded.md), it is undecidable, given a machine $M$, whether $M$ accepts the empty word $\lambda$. Consequently the membership problem for $\mathrm{NCSACM}(2)$ is undecidable.

Given a $2\mathrm{DCM}(2)$ machine $M$, construct an $\mathrm{NCSACM}(2)$ machine $M'$ that, on the fixed input $\lambda$, guesses an input word $w$ for $M$ and writes it on its checking stack. The machine $M'$ then uses its two-way read-only stack and its two reversal-bounded counters to simulate $M$ on $w$. Therefore $M'$ accepts $\lambda$ exactly when $L(M)$ is nonempty.

## Depends on

- [Checking stack automata with reversal-bounded counters](checking-stack-automata-with-reversal-bounded.md)
- [NCSACM](ncsacm.md)
- [Accepts](accepts.md)
- [Membership Problem](membership-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness is undecidable for letter-bounded two-way deterministic two-counter machines](emptiness-for-two-way-deterministic-two-counter-machines-over-letter-bounded-languages.md)

## Remarks

Proposition 7 proves that membership remains decidable for deterministic checking stack automata with reversal-bounded counters, even with two-way input and several heads. For one-way nondeterministic reversal-bounded counter machines without a stack, membership and emptiness are both decidable. The companion result [Emptiness for deterministic checking stack automata with two counters is undecidable](emptiness-for-deterministic-checking-stack.md) states the deterministic emptiness claim. After Corollary 10, the source summarizes that the nondeterministic version also has an undecidable emptiness problem and adds that “this is the first (to our knowledge) model where these properties hold.”

## Sources

- O. H. Ibarra, I. McQuillan, "Variations of checking stack automata: obtaining unexpected decidability properties", *Theoretical Computer Science* 738:1–12, 2018, doi:[10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). Numbering of the version read, arXiv:1705.09732v2: Proposition 9 and its proof (membership and the fixed-empty-word reduction), Proposition 7 (deterministic membership) and the summary after Corollary 10.
