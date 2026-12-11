# Conservativity of CK over the box-only system

For every formula $\varphi\in\mathcal L_\Box$, $\varnothing\vdash_{\mathrm{CK}}\varphi$ if and only if $\varphi$ is a theorem of $\mathrm{CK}_\Box$.

## Depends on

- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)
- [The box-only Hilbert system](ck-box-derivability.md)

## Proof depends on

See the missing proof prerequisites in the expansion below.

## Expansion

Add the cut-free, single-conclusion sequent calculus LCK (Das and Marin, Figure 3), its soundness and completeness for CK (Theorem 5), and the subformula property used in Corollary 6. Link the proof prerequisites. The subformula property restricts a cut-free derivation of a diamond-free sequent to diamond-free formulas; the resulting inference steps are derivable in the box-only calculus.

## Sources

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Corollary 6 (p. 287); Figure 3 (p. 286) and Theorem 5 (p. 287) for the proof prerequisites. Their $\mathrm{iK}$ is $\mathrm{CK}_\Box$ here.
- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, §VII, footnote 5; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF p. 9.
