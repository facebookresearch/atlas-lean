# Log-space translation from freeze LTL to weak alternating register automata

**Theorem (Demri and Lazić, Theorem 4.1).** For every $n \in \mathbb N$ and every sentence $\varphi$ of [$\mathrm{LTL}^{\downarrow}_n(\mathsf X, \mathsf X^{-1}, \mathsf U, \mathsf U^{-1})$](freeze-ltl-over-data-words.md) over a finite alphabet $\Sigma$, there is a [weak two-way alternating register automaton](two-way-alternating-register-automata.md) $\mathcal A_\varphi \in 2\mathrm{ARA}_n$ over the same alphabet $\Sigma$, [computable in logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md) from $\varphi$ (under the standard bitstring codings), such that

$$
\mathrm{L}^{<\omega}(\varphi) = \mathrm{L}^{<\omega}(\mathcal A_\varphi) \qquad \text{and} \qquad \mathrm{L}^\omega(\varphi) = \mathrm{L}^\omega(\mathcal A_\varphi).
$$

Moreover, if $\varphi$ belongs to the future-time fragment $\mathrm{LTL}^{\downarrow}_n(\mathsf X, \mathsf U)$, then $\mathcal A_\varphi$ belongs to $1\mathrm{ARA}_n$.

## Depends on

- [Linear temporal logic with the freeze quantifier over data words](freeze-ltl-over-data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [Log-space computable functions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 4, Theorem 4.1 and its proof (p. 16).
- M. Y. Vardi, "An automata-theoretic approach to linear temporal logic", in *Banff Higher Order Workshop*, LNCS 1043, Springer, 1996, pp. 238–266 (not read; unverified), cited by Demri and Lazić (p. 16) for the classical LTL-to-alternating-automata translation extended by Theorem 4.1.
