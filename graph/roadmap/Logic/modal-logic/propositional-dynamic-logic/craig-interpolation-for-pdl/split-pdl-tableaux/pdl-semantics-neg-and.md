# Kripke semantics for PDL with negation and conjunction

Let $\mathcal{M} = (W, \{R_a \mid a \in \mathcal{P}_0\}, V)$ be a [PDL model](../../propositional-dynamic-logic-pdl/model.md) (called a *Kripke model* in the source), where $W$ is a set of states, $R_a \subseteq W^2$ is an accessibility relation for each atomic program $a \in \mathcal{P}_0$, and $V \colon \mathcal{F}_0 \to \mathcal{P}(W)$ assigns to each proposition letter the set of states where it holds. A *pointed model* is a pair $(\mathcal{M}, v)$ with $v \in W$.

For binary relations $R, S \subseteq W^2$, write $\mathsf{Id}_W := \{(v, v) \mid v \in W\}$, $R; S := \{(v, w) \mid \exists u \in W,\ (v, u) \in R \text{ and } (u, w) \in S\}$, $R^0 := \mathsf{Id}_W$, $R^n := R^{n-1}; R$ for $n \ge 1$, and $R^* := \bigcup_{n \in \mathbb{N}} R^n$. For formulas $\varphi \in \mathcal{F}$ and programs $\alpha \in \mathcal{P}$ of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), the *truth* relation $\mathcal{M}, v \Vdash \varphi$ (at a state $v \in W$) and the relational interpretation $R_\alpha \subseteq W^2$ are defined by mutual induction:

$$
\begin{aligned}
\mathcal{M}, v \Vdash \bot &\quad\text{never holds,} \\
\mathcal{M}, v \Vdash p &\quad\text{iff}\quad v \in V(p), \\
\mathcal{M}, v \Vdash \neg\varphi &\quad\text{iff}\quad \mathcal{M}, v \not\Vdash \varphi, \\
\mathcal{M}, v \Vdash \varphi \wedge \psi &\quad\text{iff}\quad \mathcal{M}, v \Vdash \varphi \text{ and } \mathcal{M}, v \Vdash \psi, \\
\mathcal{M}, v \Vdash [\alpha]\varphi &\quad\text{iff}\quad \mathcal{M}, w \Vdash \varphi \text{ for all } w \in W \text{ with } (v, w) \in R_\alpha,
\end{aligned}
$$

Definition 2.12 (p. 23:9) lists no clause for $\bot$; the source reads $\bot$ as false at every state (proof of Lemma 9.1, p. 23:72). For complex programs (with $R_a$ for $a \in \mathcal{P}_0$ given by $\mathcal{M}$):

$$
\begin{aligned}
R_{\varphi?} &:= \{(v, v) \mid v \in W \text{ and } \mathcal{M}, v \Vdash \varphi\}, \\
R_{\alpha \cup \beta} &:= R_\alpha \cup R_\beta, \\
R_{\alpha; \beta} &:= R_\alpha; R_\beta, \\
R_{\alpha^*} &:= R_\alpha^* = \bigcup_{n \in \mathbb{N}} R_\alpha^n.
\end{aligned}
$$

For a set $X \subseteq \mathcal{F}$ of formulas, $\mathcal{M}, v \Vdash X$ means $\mathcal{M}, v \Vdash \varphi$ for every $\varphi \in X$ (which holds vacuously when $X = \emptyset$).

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [PDL model](../../propositional-dynamic-logic-pdl/model.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 2, p. 23:6 (relation composition and reflexive-transitive closure), Section 2.2, Definitions 2.11–2.12, p. 23:9, and the proof of Lemma 9.1, p. 23:72.
