# Conservativity of CK over the box-only system

Let $\varphi$ be any formula of $\mathcal L_\Box$, the language with no occurrence of $\Diamond$. Then

$$
\varnothing\vdash_{\mathrm{CK}}\varphi
\quad\Longleftrightarrow\quad
\varphi\text{ is a theorem of }\mathrm{CK}_\Box.
$$

On the left the proof may use both modalities. On the right every formula in the proof, including every substitution instance, must be diamond-free.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)
- [The box-only Hilbert system](ck-box-derivability.md)

## Proof depends on

- [Soundness and completeness of LCK for CK theorems](lck-ck-equivalence.md)
- [Diamond-freeness in cut-free LCK derivations](lck-subformula.md)
- [Diamond-free LCK inferences in the box-only system](lck-box-steps.md)

## Sources

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Corollary 6 (p. 287) (not read; unverified). The notation $\mathrm{iK}$ corresponds to $\mathrm{CK}_\Box$ here (not read; unverified).
- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, §VII, footnote 5 (not read; unverified); [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF p. 9 (not read; unverified).
