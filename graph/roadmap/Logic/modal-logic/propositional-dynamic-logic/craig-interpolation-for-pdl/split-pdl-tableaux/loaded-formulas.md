# Loaded PDL programs and formulas

Over the sets $\mathcal{F}$ of formulas and $\mathcal{P}$ of programs of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), the set $\underline{\mathcal{P}}$ of *loaded programs* and the set $\underline{\mathcal{F}}$ of *loaded formulas* are defined by

$$
\begin{aligned}
\underline{\mathcal{P}} \ni \beta &::= \underline{\alpha}, \\
\underline{\mathcal{F}} \ni \xi &::= [\underline{\alpha}]\varphi \mid [\underline{\alpha}]\xi,
\end{aligned}
$$

where $\alpha \in \mathcal{P}$ and $\varphi \in \mathcal{F}$. Every loaded formula therefore has the form $[\underline{\alpha_1}]\cdots[\underline{\alpha_{n+1}}]\varphi$ for some $n \ge 0$, programs $\alpha_1, \ldots, \alpha_{n+1} \in \mathcal{P}$, and $\varphi \in \mathcal{F}$, abbreviated $\underline{[\alpha_1]\cdots[\alpha_{n+1}]}\varphi$. Elements of $\mathcal{F} \cup \underline{\mathcal{F}}$ are called *possibly loaded formulas*. In tableau sequents (Definitions 3.31, 3.33, 4.2, 8.3 and 8.5), loaded formulas never appear positively: a loaded *payload* $\xi \in \underline{\mathcal{F}}$ enters a sequent only as the *negated loaded formula* (sequent entry) $\neg\xi \in \neg\underline{\mathcal{F}} := \{\neg\xi \mid \xi \in \underline{\mathcal{F}}\}$, so tableau sequents are finite subsets of $\mathcal{F} \cup \neg\underline{\mathcal{F}}$.

A [sequent](tableau-over-rules.md) $\Gamma \subseteq \mathcal{F} \cup \neg\underline{\mathcal{F}}$ is *loaded* if it contains a negated loaded formula $\neg\xi$ ($\xi \in \underline{\mathcal{F}}$), and *free* (or *unloaded*) otherwise (that is, $\Gamma \subseteq \mathcal{F}$). A sequent satisfies the *single-loaded-formula invariant* when it contains at most one negated loaded formula $\neg\xi$ ($\xi \in \underline{\mathcal{F}}$): either it is free, or it has the form $\Delta \cup \{\neg\xi\}$ with $\Delta \subseteq \mathcal{F}$ free and a unique payload $\xi \in \underline{\mathcal{F}}$. A node in a tableau is *loaded* (respectively *free*) if its label is a loaded (respectively free) sequent.

For any unloaded formula $\varphi \in \mathcal{F}$, loaded payload $\xi \in \underline{\mathcal{F}}$, or negated loaded sequent entry $\neg\xi \in \neg\underline{\mathcal{F}}$, its *unloaded version* in $\mathcal{F}$ is obtained by replacing every loaded program $\underline{\alpha}$ with $\alpha$ while leaving the rest of the formula unchanged (so $\varphi^- = \varphi$, $\xi^- \in \mathcal{F}$, and $(\neg\xi)^- = \neg(\xi^-)$ for $\xi \in \underline{\mathcal{F}}$). For a set $\Gamma \subseteq \mathcal{F} \cup \neg\underline{\mathcal{F}}$ (or $\Gamma \subseteq \mathcal{F} \cup \underline{\mathcal{F}}$), its unloaded version is $\Gamma^- := \{\chi^- \mid \chi \in \Gamma\} \subseteq \mathcal{F}$.

The [Kripke semantics](pdl-semantics-neg-and.md) over a [PDL model](../../propositional-dynamic-logic-pdl/model.md) $\mathcal{M} = (W, \{R_a \mid a \in \mathcal{P}_0\}, V)$ extends to $\underline{\mathcal{P}}$ and $\underline{\mathcal{F}}$ by setting

$$
R_{\underline{\alpha}} := R_\alpha \quad \text{and} \quad \mathcal{M}, v \Vdash [\underline{\alpha}]\varphi \iff \mathcal{M}, v \Vdash [\alpha]\varphi
$$

for $\varphi \in \mathcal{F}$, together with the box clause $\mathcal{M}, v \Vdash [\underline{\alpha}]\xi$ iff $\mathcal{M}, w \Vdash \xi$ for all $w \in W$ with $(v, w) \in R_{\underline{\alpha}}$ (for $\xi \in \underline{\mathcal{F}}$), and $\mathcal{M}, v \Vdash \neg\xi \iff \mathcal{M}, v \not\Vdash \xi$ for negated loaded formulas.

## Remarks

The source's claims beyond the statement above. Fact 3.29 (p. 23:32) states that for every Kripke model $\mathcal{M}$ and state $w$, $\mathcal{M}, w \Vdash \underline{[\alpha_1]\cdots[\alpha_n]}\varphi$ if and only if $\mathcal{M}, w \Vdash [\alpha_1]\cdots[\alpha_n]\varphi$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Kripke semantics for PDL with negation and conjunction](pdl-semantics-neg-and.md)
- [PDL model](../../propositional-dynamic-logic-pdl/model.md)
- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 3.3, Definitions 3.27–3.28, p. 23:31, and Fact 3.29, p. 23:32 (with negated loaded formulas in sequents in Definitions 3.31, 3.33, 4.2, 8.3 and 8.5, pp. 23:32, 23:36, 23:66–23:67).
