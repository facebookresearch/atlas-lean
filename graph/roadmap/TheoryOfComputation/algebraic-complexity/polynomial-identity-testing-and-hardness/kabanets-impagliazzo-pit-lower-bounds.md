# Kabanets–Impagliazzo: derandomizing identity testing implies circuit lower bounds

Kabanets and Impagliazzo proved that derandomizing polynomial identity testing implies circuit lower bounds, either for NEXP against Boolean circuits or for the permanent against arithmetic circuits.

**Theorem (Kabanets–Impagliazzo, 2004).** If polynomial identity testing for arithmetic circuits over $\mathbb{Z}$ is in $\mathrm{NSUBEXP} = \bigcap_{\varepsilon > 0} \mathrm{NTIME}(2^{n^{\varepsilon}})$ (in particular if it is in $\mathrm{P}$), then $\mathrm{NEXP} \not\subseteq \mathrm{P/poly}$ or the permanent has no polynomial-size arithmetic circuits over $\mathbb{Z}$ (that is, $\mathrm{per} \notin \mathrm{VP}_{\mathbb{Z}}$).

## Expansion

Assume both lower bounds fail. Then $\mathrm{NEXP} \subseteq \mathrm{P/poly}$ gives $\mathrm{NEXP} = \mathrm{MA}$ by Impagliazzo–Kabanets–Wigderson, and $\mathrm{MA} \subseteq \mathrm{P}^{\#\mathrm{P}}$ reduces to computing the permanent. A nondeterministic machine guesses a small arithmetic circuit for the permanent and verifies it by identity testing the downward self-reducibility relations $\mathrm{per}_n = \sum_j x_{1j} \mathrm{per}_{n-1}(X_{1j})$, which the assumed derandomization makes nondeterministically subexponential. This puts $\mathrm{NEXP}$ in $\mathrm{NSUBEXP}$, contradicting the nondeterministic time hierarchy.

Key unstated prerequisites needed before this node is ready for formalization:

- Downward self-reducibility of the permanent, checked by polynomial identities.
- Impagliazzo–Kabanets–Wigderson: $\mathrm{NEXP} \subseteq \mathrm{P/poly} \Rightarrow \mathrm{NEXP} = \mathrm{MA}$.

## Depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Proof depends on

- [Deterministic polynomial identity testing](../../randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing polynomial identity tests means proving circuit lower bounds", Computational Complexity 13(1–2) (2004), 1–46, [doi:10.1007/s00037-004-0182-6](https://doi.org/10.1007/s00037-004-0182-6) (main theorem, stated in the abstract and Section 1).
