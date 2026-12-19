# Split modal rules and split PDL-rules

The *split modal rules* are the left modal rule $(M)_1$ and the right modal rule $(M)_2$ on [split sequents](split-sequent.md):

$$
\begin{aligned}
(M)_1 &: \quad \Delta, \neg\underline{[a]}\xi; \Gamma \ /\ \Delta_a, \neg\xi; \Gamma_a, \\
(M)_2 &: \quad \Gamma; \Delta, \neg\underline{[a]}\xi \ /\ \Gamma_a; \Delta_a, \neg\xi,
\end{aligned}
$$

where $a \in \mathcal{P}_0$ is an atomic program of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), $\xi \in \mathcal{F} \cup \underline{\mathcal{F}}$ is a possibly [loaded formula](loaded-formulas.md) (so the principal sequent entry $\neg\underline{[a]}\xi \in \neg\underline{\mathcal{F}}$ has loaded payload $\underline{[a]}\xi \in \underline{\mathcal{F}}$ and the child sequent entry is $\neg\xi$), $\Delta$ and $\Gamma$ are [basic](basic-set.md) (in the sense of possibly loaded sequents, i.e., $\Delta^-$ and $\Gamma^-$ are basic), $\Delta_a$ and $\Gamma_a$ are their [projections](projection.md) under $a$, and by the rule-instance convention $\neg\underline{[a]}\xi \notin \Delta$.

Both split modal rules preserve the single-loaded-formula invariant of [Split sequents](split-sequent.md). Because the parent split sequent obeys the invariant and $\neg\underline{[a]}\xi \notin \Delta$, $\neg\underline{[a]}\xi$ is the unique negated loaded formula of the parent and both $\Delta$ and $\Gamma$ are free. Moreover, by [Projection of a sequent under an atomic program](projection.md), $\Delta_a$ and $\Gamma_a$ contain only unloaded formulas from $\mathcal{F}$ (either projection may be empty). Hence when the payload $\xi \in \mathcal{F}$ is unloaded, the child entry $\neg\xi \in \mathcal{F}$ is unloaded and the child split sequent is free; when $\xi \in \underline{\mathcal{F}}$ is loaded, $\neg\xi \in \neg\underline{\mathcal{F}}$ is the unique negated loaded formula of the child, remaining in the same component while the opposite component $\Gamma_a$ is free.

The set of *split PDL-rules* is the union of the [local split rules](local-split-rules.md) and the split modal rules $\{(M)_1, (M)_2\}$. Rules of the form $(R)_1$ are called *left rules*, and rules of the form $(R)_2$ are called *right rules*.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Basic sets of PDL formulas](basic-set.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Projection of a sequent under an atomic program](projection.md)
- [Split sequents](split-sequent.md)
- [Split tableaux over a set of inference rules](split-tableau.md)
- [Local split rules and local split PDL-tableaux](local-split-rules.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 8, Definition 8.5 and the following sentence, pp. 23:66–23:67.
