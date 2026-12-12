# A disambiguated form of Erdős Problem 728, as a statement

There is a real number $\delta > 0$ such that for every real number
$\varepsilon$ with $0 < \varepsilon < \delta$ and all real numbers $C > 0$ and $C' > C$, there are
natural numbers $a$, $b$ and $n \ge 1$ with $a > \varepsilon n$, $b > \varepsilon n$,
$a! \, b! \mid n! \, (a + b - n)!$ and $n + C \log n < a + b < n + C' \log n$.

As of 7 December 2026, Erdős Problem 728 is solved in that form only: the Lean statement
`conjecture_holds`, the disambiguated form stated above, is proved in this library (Lean 4, Mathlib
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`, `Classical.choice`,
`Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- Erdős Problem #728, https://www.erdosproblems.com/latex/728 (live page, read 7 December 2026); the erdosproblems database, `data/problems.yaml` (lines 13719–13737) and `CONTRIBUTING.md` at commit 316743ec72c7aabac8770f0702901bdfb0edb454 (7 December 2026), https://github.com/teorth/erdosproblems/blob/316743ec72c7aabac8770f0702901bdfb0edb454/data/problems.yaml#L13719-L13737.
- Nat Sothanaphan, *Resolution of Erdős Problem #728: a writeup of Aristotle's Lean proof*, arXiv:2601.07421v5 (26 January 2026, unrefereed), https://arxiv.org/abs/2601.07421v5, whose abstract states: "The system in question is a combination of GPT-5.2 Pro by OpenAI and Aristotle by Harmonic, operated by Kevin Barreto."
- P. Erdős, R. L. Graham, I. Z. Ruzsa and E. G. Straus, *On the prime factors of $\binom{2n}{n}$*, Mathematics of Computation 29 (1975), 83–92, p. 91.
