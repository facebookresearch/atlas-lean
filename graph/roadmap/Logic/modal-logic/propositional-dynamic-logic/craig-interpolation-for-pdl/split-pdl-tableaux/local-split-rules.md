# Local split rules and local split PDL-tableaux

In the side conditions below, a [sequent](tableau-over-rules.md) $\Sigma$ of formulas of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md) and negated [loaded formulas](loaded-formulas.md) is *basic* when its unloaded version $\Sigma^-$ is a [basic set](basic-set.md) (that is, every formula of $\Sigma$ has one of the forms $\bot$, $\neg\bot$, $p$, $\neg p$, $[a]\varphi$, $\neg[a]\varphi$, or $\neg\underline{[a]}\xi$ with $p \in \mathcal{F}_0$ and $a \in \mathcal{P}_0$; cf. Fact 3.34, p. 23:33, and Lemma 3.39, p. 23:35). A [split sequent](split-sequent.md) $\Delta; \Gamma$ is *basic* when both $\Delta$ and $\Gamma$ are basic.

The *local split rules* consist of eight left rules (acting on the left component while leaving the right component $\Gamma$ unchanged) and eight symmetric right rules (acting on the right component while leaving the left component $\Gamma$ unchanged). Throughout, $\varphi, \psi \in \mathcal{F}$, $\alpha \in \mathcal{P}$ is non-atomic, $\alpha_1, \ldots, \alpha_n \in \mathcal{P}$ ($n \ge 0$), $a \in \mathcal{P}_0$ is atomic, $\xi \in \mathcal{F} \cup \underline{\mathcal{F}}$ is a possibly loaded formula, and by the rule-instance convention the principal formula does not belong to the context $\Delta$ of the acted-on component.

Left local split rules:

$$
\begin{aligned}
(\neg)_1 &: \quad \Delta, \neg\neg\varphi; \Gamma \ /\ \Delta, \varphi; \Gamma \\
(\wedge)_1 &: \quad \Delta, \varphi \wedge \psi; \Gamma \ /\ \Delta, \varphi, \psi; \Gamma \\
(\neg\wedge)_1 &: \quad \Delta, \neg(\varphi \wedge \psi); \Gamma \ /\ \Delta, \neg\varphi; \Gamma \mid \Delta, \neg\psi; \Gamma \\
(\Box)_1 &: \quad \Delta, [\alpha]\varphi; \Gamma \ /\ \{ (\Delta, \Sigma); \Gamma \mid \Sigma \in \mathsf{unfold}_\Box(\alpha, \varphi) \} \qquad (\alpha \text{ non-atomic}) \\
(\Diamond)_1 &: \quad \Delta, \neg[\alpha]\varphi; \Gamma \ /\ \{ (\Delta, \Sigma); \Gamma \mid \Sigma \in \mathsf{unfold}_\Diamond(\alpha, \varphi) \} \qquad (\alpha \text{ non-atomic}) \\
(\underline{\Diamond})_1 &: \quad \Delta, \neg\underline{[\alpha]}\xi; \Gamma \ /\ \{ (\Delta, \Sigma); \Gamma \mid \Sigma \in \underline{\mathsf{unfold}}_\Diamond(\alpha, \xi) \} \qquad (\alpha \text{ non-atomic}) \\
(L+)_1 &: \quad \Delta, \neg[a][\alpha_1]\cdots[\alpha_n]\varphi; \Gamma \ /\ \Delta, \neg\underline{[a][\alpha_1]\cdots[\alpha_n]}\varphi; \Gamma \\
&\qquad (\Delta \text{ and } \Gamma \text{ free and basic, } n \ge 0 \text{ maximal}) \\
(L-)_1 &: \quad \Delta, \neg\underline{[a][\alpha_1]\cdots[\alpha_n]}\varphi; \Gamma \ /\ \Delta, \neg[a][\alpha_1]\cdots[\alpha_n]\varphi; \Gamma \\
&\qquad (\Delta \text{ and } \Gamma \text{ basic})
\end{aligned}
$$

Right local split rules:

$$
\begin{aligned}
(\neg)_2 &: \quad \Gamma; \Delta, \neg\neg\varphi \ /\ \Gamma; \Delta, \varphi \\
(\wedge)_2 &: \quad \Gamma; \Delta, \varphi \wedge \psi \ /\ \Gamma; \Delta, \varphi, \psi \\
(\neg\wedge)_2 &: \quad \Gamma; \Delta, \neg(\varphi \wedge \psi) \ /\ \Gamma; \Delta, \neg\varphi \mid \Gamma; \Delta, \neg\psi \\
(\Box)_2 &: \quad \Gamma; \Delta, [\alpha]\varphi \ /\ \{ \Gamma; (\Delta, \Sigma) \mid \Sigma \in \mathsf{unfold}_\Box(\alpha, \varphi) \} \qquad (\alpha \text{ non-atomic}) \\
(\Diamond)_2 &: \quad \Gamma; \Delta, \neg[\alpha]\varphi \ /\ \{ \Gamma; (\Delta, \Sigma) \mid \Sigma \in \mathsf{unfold}_\Diamond(\alpha, \varphi) \} \qquad (\alpha \text{ non-atomic}) \\
(\underline{\Diamond})_2 &: \quad \Gamma; \Delta, \neg\underline{[\alpha]}\xi \ /\ \{ \Gamma; (\Delta, \Sigma) \mid \Sigma \in \underline{\mathsf{unfold}}_\Diamond(\alpha, \xi) \} \qquad (\alpha \text{ non-atomic}) \\
(L+)_2 &: \quad \Gamma; \Delta, \neg[a][\alpha_1]\cdots[\alpha_n]\varphi \ /\ \Gamma; \Delta, \neg\underline{[a][\alpha_1]\cdots[\alpha_n]}\varphi \\
&\qquad (\Delta \text{ and } \Gamma \text{ free and basic, } n \ge 0 \text{ maximal}) \\
(L-)_2 &: \quad \Gamma; \Delta, \neg\underline{[a][\alpha_1]\cdots[\alpha_n]}\varphi \ /\ \Gamma; \Delta, \neg[a][\alpha_1]\cdots[\alpha_n]\varphi \\
&\qquad (\Gamma \text{ and } \Delta \text{ basic})
\end{aligned}
$$

Here $\mathsf{unfold}_\Box$, $\mathsf{unfold}_\Diamond$ and $\underline{\mathsf{unfold}}_\Diamond$ are the [box unfolding](box-unfolding.md), [diamond unfolding](diamond-unfolding.md) and [loaded diamond unfolding](loaded-diamond-unfolding.md). In $(\underline{\Diamond})_i$, the principal sequent entry $\neg\underline{[\alpha]}\xi$ has loaded payload $\underline{[\alpha]}\xi \in \underline{\mathcal{F}}$ (with inner payload $\xi \in \mathcal{F} \cup \underline{\mathcal{F}}$), and each child replaces it with $X \cup \{\neg\underline{\Box}(\vec{\delta}, \xi)\}$ where $X \subseteq \mathcal{F}$ is unloaded. Maximality of $n \ge 0$ in $(L+)_1$ and $(L+)_2$ means that $\varphi$ is not itself a box formula, so all leading boxes are loaded together (when $n = 0$, the principal sequent entry is $\neg[a]\varphi$ in $(L+)_i$ and $\neg\underline{[a]}\varphi$, with payload $\underline{[a]}\varphi \in \underline{\mathcal{F}}$, in $(L-)_i$). The rules $(L+)_i$ are called *loading rules* and the rules $(L-)_i$ are called *unloading rules*.

Every local split rule preserves the single-loaded-formula invariant of [Split sequents](split-sequent.md):

- the unloaded local rules $(\neg)_i$, $(\wedge)_i$, $(\neg\wedge)_i$, $(\Box)_i$ and $(\Diamond)_i$ replace an unloaded principal formula in $\mathcal{F}$ by unloaded formulas in $\mathcal{F}$ while leaving $\Delta$ and $\Gamma$ unchanged, preserving both components' loadedness and any unique negated loaded formula;
- the loading rules $(L+)_1$ and $(L+)_2$ require $\Delta$ and $\Gamma$ to be free and act on an unloaded principal formula, so the parent is free and the child has the unique negated loaded formula $\neg\underline{[a][\alpha_1]\cdots[\alpha_n]}\varphi$ in component $i$;
- the unloading rules $(L-)_1$ and $(L-)_2$ and the loaded diamond rules $(\underline{\Diamond})_1$ and $(\underline{\Diamond})_2$ act on a negated loaded principal entry not in $\Delta$; since the parent split sequent satisfies the single-loaded-formula invariant, $\Delta$ and $\Gamma$ are free, so $(L-)_i$ yields a free child and $(\underline{\Diamond})_i$ yields in each child at most one negated loaded formula $\neg\underline{\Box}(\vec{\delta}, \xi)$ (in component $i$, and none when $\vec{\delta} = \varepsilon$ and $\xi \in \mathcal{F}$).

A *local split PDL-tableau* for a [split sequent](split-sequent.md) $\Delta; \Gamma$ is a [split tableau](split-tableau.md) $(V, \lessdot, r, \Lambda, L)$ over the local split rules subject to the restriction that for each $i \in \{1, 2\}$, if $t$ is a child of $s$ and $L(s) = (L+)_i$, then $L(t) \neq (L-)_i$ (an unloading rule cannot be applied immediately after the matching loading rule).

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Basic sets of PDL formulas](basic-set.md)
- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)
- [Box unfolding for PDL programs](box-unfolding.md)
- [Diamond unfolding for PDL programs](diamond-unfolding.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Loaded diamond unfolding for PDL programs](loaded-diamond-unfolding.md)
- [Split sequents](split-sequent.md)
- [Split tableaux over a set of inference rules](split-tableau.md)

## Proof depends on

None.

## Expansion

Definition 8.3 (p. 23:66) prints the conclusions of $(L-)_1$ and $(L-)_2$ without the leading $[a]$, whereas the unsplit unloading rule $(L-)$ of Definition 3.33 (p. 23:32) keeps $[a]$, Section 8 (p. 23:65) introduces the split system as the split counterpart of the standard PDL-tableau system, and Lemma 8.4 (p. 23:66) states that all split local rules are locally sound and locally invertible. Retaining $[a]$ in $(L-)_1$ and $(L-)_2$ needs a source that states the split unloading rules with $[a]$ explicitly.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 3.4, Definition 3.33, Fact 3.34 and Lemma 3.39, pp. 23:32–23:35, and Section 8, Definition 8.3 and Lemma 8.4, pp. 23:65–23:66.
