# Internalisation in Morrill's 2015 bracketed calculus without stoups

Let $A_1, \ldots, A_N$ be formulas. The meta-formula

$$
\Phi = {!}\big((s / s) / {!}[]^{-1}A_1\big), {!}[]^{-1}A_1, \ldots, {!}\big((s / s) / {!}[]^{-1}A_N\big), {!}[]^{-1}A_N
$$

[internalises](internalising-finite-sets-of-formulas.md) $\{A_1, \ldots, A_N\}$ in $!^{2015}_{\mathbf b}\mathbf L^* \mathbf b$, the version without stoups of the 2015 system of [Morrill's calculi](../morrill-s-calculi-with-brackets-and-a.md) restricted to formulas without additive connectives.

## Depends on

- [Internalising a finite set of formulas by a meta-formula](internalising-finite-sets-of-formulas.md)
- [Morrill's calculi with brackets and a subexponential](../morrill-s-calculi-with-brackets-and-a.md)

## Proof depends on

None.

## Expansion

- Define ${!}^{2015}_{\mathbf b}\mathbf L^* \mathbf b$ as the calculus on formulas without additive connectives whose meta-formulas have empty stoups, with the axiom and the rules for $\backslash$, $/$, $\cdot$, $\mathbf 1$, $[]^{-1}$ and $\langle\rangle$ of [Morrill's calculi](../morrill-s-calculi-with-brackets-and-a.md) restricted to empty stoups, and these rules for ${!}$: from $\Xi(\Delta_1, A, \Delta_2) \Rightarrow C$ infer $\Xi(\Delta_1, {!}A, \Delta_2) \Rightarrow C$; from $\Xi(\Delta_1, {!}A, \Phi, \Delta_2) \Rightarrow C$ infer $\Xi(\Delta_1, \Phi, {!}A, \Delta_2) \Rightarrow C$, and conversely, for a sequence $\Phi$ of tree terms; for $n \ge 1$, from ${!}A_1, \ldots, {!}A_n \Rightarrow B$ infer ${!}A_1, \ldots, {!}A_n \Rightarrow {!}B$; and for $n \ge 1$, from $\Xi({!}A_1, \ldots, {!}A_n, \Gamma_1, [{!}A_1, \ldots, {!}A_n, \Gamma_2], \Gamma_3) \Rightarrow C$ infer $\Xi({!}A_1, \ldots, {!}A_n, \Gamma_1, \Gamma_2, \Gamma_3) \Rightarrow C$ (Kanovich, Kuznetsov and Scedrov, Section 7).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 7 (the systems without stoups) and Section 9 (Proposition 7 with its proof).
