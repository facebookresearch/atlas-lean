# Alternation hierarchy of the modal μ-calculus

Consider positive-form [formulas of the modal $\mu$-calculus](../../../../Logic/modal-logic/modal-calculus/mu-formula.md) (built from atomic propositions, negated atomic propositions, fixpoint variables, $\vee$, $\wedge$, the modalities $\langle a \rangle$ and $[a]$, and the fixpoint binders $\mu Z.\varphi$ and $\nu Z.\varphi$, interpreted as least and greatest fixpoints as in [satisfaction in the modal $\mu$-calculus](../../../../Logic/modal-logic/modal-calculus/sat.md)).

In Niwiński's definition of the *modal $\mu$-calculus alternation hierarchy*, the classes $\Sigma^{N\mu}_n$ and $\Pi^{N\mu}_n$ for $n \in \mathbb{N}$ are defined inductively as follows:

- $\Sigma^{N\mu}_0$ and $\Pi^{N\mu}_0$ both consist of all positive-form formulas containing no fixpoint operators ($\mu$ or $\nu$).
- For each $n \in \mathbb{N}$, $\Sigma^{N\mu}_{n+1}$ (respectively $\Pi^{N\mu}_{n+1}$) is the smallest class containing $\Sigma^{N\mu}_n \cup \Pi^{N\mu}_n$ and closed under:
  1. Boolean and modal operations: if $\varphi_1, \varphi_2 \in \Sigma^{N\mu}_{n+1}$ (respectively $\Pi^{N\mu}_{n+1}$), then $\varphi_1 \vee \varphi_2$, $\varphi_1 \wedge \varphi_2$, $\langle a \rangle \varphi_1$, and $[a]\varphi_1$ belong to $\Sigma^{N\mu}_{n+1}$ (respectively $\Pi^{N\mu}_{n+1}$);
  2. fixpoint binding of the matching type: if $\varphi \in \Sigma^{N\mu}_{n+1}$ then $\mu Z.\varphi \in \Sigma^{N\mu}_{n+1}$, and if $\varphi \in \Pi^{N\mu}_{n+1}$ then $\nu Z.\varphi \in \Pi^{N\mu}_{n+1}$;
  3. capture-avoiding substitution: if $\varphi(Z), \psi \in \Sigma^{N\mu}_{n+1}$ (respectively $\Pi^{N\mu}_{n+1}$) and no free variable of $\psi$ is captured by a fixpoint binder in $\varphi$, then $\varphi(\psi) \in \Sigma^{N\mu}_{n+1}$ (respectively $\Pi^{N\mu}_{n+1}$).

Omitting clause 3 yields the *simple syntactic alternation classes* $\Sigma^{S\mu}_n$ and $\Pi^{S\mu}_n$; restricting clause 3 to closed formulas $\psi$ yields the *Emerson–Lei alternation classes* $\Sigma^{EL\mu}_n$ and $\Pi^{EL\mu}_n$. For any of the three variants $\Sigma^\mu_n, \Pi^\mu_n$, the symmetric *alternation depth* of a formula $\varphi$ is the least $n \in \mathbb{N}$ such that $\varphi \in \Sigma^\mu_{n+1} \cap \Pi^\mu_{n+1}$.

## Depends on

- [Formulas of the modal μ-calculus](../../../../Logic/modal-logic/modal-calculus/mu-formula.md)
- [Satisfaction in the modal μ-calculus](../../../../Logic/modal-logic/modal-calculus/sat.md)

## Proof depends on

None.

## Expansion

This page becomes ready once multimodal (action-indexed) syntax and satisfaction pages for the modal $\mu$-calculus, with one modality pair $\langle a \rangle$ and $[a]$ per action $a$ over transition systems carrying an accessibility relation per action (Bradfield and Stirling, authors' preprint dated 15 November 2005, Sections 3.3–3.4, pp. 7–9), are added and linked under `## Depends on` in place of the single-relation links.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem, and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, pp. 721–756, doi:10.1016/S1570-2464(07)80015-2 (not read; unverified); read as the authors' preprint, dated 15 November 2005 (<https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf>), whose page numbers are used: Section 7, p. 22 (the Niwiński classes $\Sigma^{N\mu}_n, \Pi^{N\mu}_n$, the Emerson–Lei classes $\Sigma^{EL\mu}_n, \Pi^{EL\mu}_n$, the simple syntactic classes $\Sigma^{S\mu}_n, \Pi^{S\mu}_n$, and symmetric alternation depth; the chapter uses named fixpoint variables whereas the linked Lean formula page uses de Bruijn indices, and credits the class presentation to D. Niwiński, *On fixed-point clones*, ICALP 1986, LNCS 226, pp. 464–473 (not read; unverified)).
