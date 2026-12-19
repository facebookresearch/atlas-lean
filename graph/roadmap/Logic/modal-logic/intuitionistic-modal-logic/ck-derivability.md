# Hilbert derivability in CK and its axiom extensions

For a set $E$ of additional axioms in $\mathcal L$, write $\Gamma\vdash_E\varphi$ for derivability in $\mathrm{CK}\oplus E$. Here $\Gamma$ is a set of formulas, not necessarily finite. The relation is given by finite proof trees with the following leaves and rules:

- **Axiom:** $\Gamma\vdash_E\varphi$ if $\varphi$ is a uniform substitution instance of a theorem of intuitionistic propositional logic, of an element of $E$, or of one of the following modal axiom schemata:

    $$
    \begin{aligned}
    K_\Box\colon&\quad \Box(\varphi\to\psi)\to(\Box\varphi\to\Box\psi),\\
    K_\Diamond\colon&\quad \Box(\varphi\to\psi)\to(\Diamond\varphi\to\Diamond\psi).
    \end{aligned}
    $$

- **Assumption:** if $\varphi\in\Gamma$, then $\Gamma\vdash_E\varphi$.
- **Modus ponens:** from $\Gamma\vdash_E\varphi$ and $\Gamma\vdash_E\varphi\to\psi$, infer $\Gamma\vdash_E\psi$.
- **Necessitation:** from $\varnothing\vdash_E\varphi$, infer $\Gamma\vdash_E\Box\varphi$ for any $\Gamma$. The premise must be a theorem, not a derivation from the local context $\Gamma$.

A substitution replaces propositional letters by arbitrary formulas of $\mathcal L$. The base relation $\vdash_{\mathrm{CK}}$ is $\vdash_\varnothing$; theorems of a system are the formulas derivable with empty context.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Natural deduction for intuitionistic propositional logic](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/natural-deduction-for-intuitionistic-propositional-logic.md)

## Proof depends on

None.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, §I ($K_\Box$, $K_\Diamond$), Definition III.1 (the contextual rules, including theorem-only necessitation), and §III (finitarity and the deduction theorem); [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 1, 3–4.
