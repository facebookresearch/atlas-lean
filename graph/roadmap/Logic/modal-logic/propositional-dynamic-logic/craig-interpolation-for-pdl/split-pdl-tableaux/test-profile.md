# Test profiles and signature formulas

Let $\alpha \in \mathcal{P}$ be a program of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), and let $\mathit{Tests}(\alpha)$ be its finite set of [shallow tests](shallow-tests.md). A *test profile* for $\alpha$ is any subset $\ell \subseteq \mathit{Tests}(\alpha)$. The finite set of all test profiles for $\alpha$ is denoted

$$
\mathit{TP}(\alpha) := \{ \ell \mid \ell \subseteq \mathit{Tests}(\alpha) \}.
$$

For each test profile $\ell \in \mathit{TP}(\alpha)$, a *signature formula* $\sigma^\ell \in \mathcal{F}$ is a finite conjunction (formed with the binary constructor $\wedge$ of $\mathcal{F}$ using an arbitrary ordering and parenthesization of the conjuncts) of the finite set $\{\pm_\ell \tau \mid \tau \in \mathit{Tests}(\alpha)\}$, written

$$
\sigma^\ell := \bigwedge \{ \pm_\ell \tau \mid \tau \in \mathit{Tests}(\alpha) \},
$$

where $\pm_\ell \tau$ denotes $\tau$ if $\tau \in \ell$, and $\neg\tau$ if $\tau \notin \ell$. When $\mathit{Tests}(\alpha) = \emptyset$, the sole test profile is $\ell = \emptyset$ and the empty conjunction $\sigma^\emptyset = \bigwedge \emptyset$ is $\top$ (defined as $\neg\bot$ in $\mathcal{F}$; read as $\top$ in the proof of Lemma 3.23, case $\alpha = a$, p. 23:29). Distinct tests can give the same signed conjunct: if the tests are $p$ and $\neg p$ and only $\neg p$ is selected, both give $\neg p$. When there are at least two distinct signed conjuncts, their order and bracketing are not prescribed, so $\sigma^\ell$ is not syntactically unique as a formula tree; it is uniquely determined only up to [semantic equivalence](pdl-semantics-neg-and.md) ($\equiv$; cf. the Remarks after Definition 3.1, p. 23:16).

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Kripke semantics for PDL with negation and conjunction](pdl-semantics-neg-and.md)
- [Shallow tests of a PDL program](shallow-tests.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 3.1, p. 23:16, and the proof of Lemma 3.23, case $\alpha = a$, p. 23:29.
