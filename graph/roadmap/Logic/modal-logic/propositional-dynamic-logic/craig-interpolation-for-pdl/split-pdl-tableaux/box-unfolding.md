# Box unfolding for PDL programs

Let $\alpha_0 \in \mathcal{P}$ be a program of [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), and let $\ell \in \mathit{TP}(\alpha_0)$ be a [test profile](test-profile.md) for $\alpha_0$. For every [shallow subprogram](shallow-subprograms.md) $\alpha \in \mathit{Progs}(\alpha_0)$, define the finite set $P^\ell(\alpha)$ of finite lists of programs by induction on the shallow program structure of $\alpha$:

$$
\begin{aligned}
P^\ell(a) &:= \{a\}, \\
P^\ell(\tau?) &:= \begin{cases} \emptyset & \text{if } \tau \notin \ell, \\ \{\varepsilon\} & \text{if } \tau \in \ell, \end{cases} \\
P^\ell(\beta \cup \gamma) &:= P^\ell(\beta) \cup P^\ell(\gamma), \\
P^\ell(\beta; \gamma) &:= \{ \vec{\beta}\gamma \mid \vec{\beta} \in P^\ell(\beta) \setminus \{\varepsilon\} \} \cup \{ \vec{\gamma} \mid \vec{\gamma} \in P^\ell(\gamma),\ \varepsilon \in P^\ell(\beta) \}, \\
P^\ell(\beta^*) &:= \{\varepsilon\} \cup \{ \vec{\beta}\beta^* \mid \vec{\beta} \in P^\ell(\beta) \setminus \{\varepsilon\} \},
\end{aligned}
$$

where $a \in \mathcal{P}_0$, $\tau \in \mathcal{F}$, $\varepsilon$ is the empty list, and $\vec{\beta}\gamma$ (respectively $\vec{\beta}\beta^*$) appends $\gamma$ (respectively $\beta^*$) to the right end of the list $\vec{\beta}$.

Define the set of negated failed [shallow tests](shallow-tests.md) of $\alpha$ under $\ell$ by

$$
F^\ell(\alpha) := \{ \neg\tau \mid \tau \in \mathit{Tests}(\alpha) \text{ and } \tau \notin \ell \}.
$$

For any formula $\psi \in \mathcal{F}$, define the sequent

$$
B^\ell_{\alpha, \psi} := F^\ell(\alpha) \cup \{ \Box(\vec{\alpha}, \psi) \mid \vec{\alpha} \in P^\ell(\alpha) \}
$$

using the [box sequence](box-sequence.md) $\Box(\vec{\alpha}, \psi)$, and define the *box unfolding* of $(\alpha, \psi)$ as the finite set of sequents

$$
\mathsf{unfold}_\Box(\alpha, \psi) := \{ B^\ell_{\alpha, \psi} \mid \ell \in \mathit{TP}(\alpha) \}.
$$

When $\alpha = a \in \mathcal{P}_0$ is atomic, $\mathit{TP}(a) = \{\emptyset\}$, $F^\emptyset(a) = \emptyset$, and $P^\emptyset(a) = \{a\}$, so $\mathsf{unfold}_\Box(a, \psi) = \{\{[a]\psi\}\}$; in the local tableau rules, $\mathsf{unfold}_\Box(\alpha, \psi)$ is applied only to non-atomic $\alpha$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Shallow tests of a PDL program](shallow-tests.md)
- [Shallow subprograms of a PDL program](shallow-subprograms.md)
- [Box sequence of a list of PDL programs](box-sequence.md)
- [Test profiles and signature formulas](test-profile.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Definition 3.4, p. 23:17.
