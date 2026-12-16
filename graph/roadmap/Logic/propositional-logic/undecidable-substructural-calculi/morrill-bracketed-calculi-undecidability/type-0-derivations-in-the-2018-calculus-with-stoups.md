# Type-0 derivations in Morrill's 2018 bracketed calculus with stoups

Let $G$ be an [unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) whose productions have nonempty left-hand sides, whose letters are variables and whose initial symbol is $s$, let $q$ be a variable not among its letters, let $\mathcal A_G = \{A_1, \ldots, A_N\}$ be the set of the formulas $(x_1 \cdot \ldots \cdot x_k) / (y_1 \cdot \ldots \cdot y_m)$ for the productions $x_1 \cdots x_k \to y_1 \cdots y_m$ of $G$ with $m \ge 1$ and $x_1 \cdot \ldots \cdot x_k$ for the productions $x_1 \cdots x_k \to \varepsilon$, and let $Z_i = \big([]^{-1}({!}A_i \cdot \langle\rangle\langle\rangle q)\big) / q$ for $i = 1, \ldots, N$. For every word $a_1 \cdots a_n$ over the letters of $G$, the sequent

$$
{!}\big((s / s) / {!}Z_1\big), {!}{!}Z_1, \ldots, {!}\big((s / s) / {!}Z_N\big), {!}{!}Z_N, {!}\big((s / s) / \langle\rangle\langle\rangle q\big), [[q]], a_1, \ldots, a_n \Rightarrow s
$$

is derivable in ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b(\mathrm{st})$, the 2018 system of [Morrill's calculi](../morrill-s-calculi-with-brackets-and-a.md) without additive connectives, if and only if $s$ [derives](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md) $a_1 \cdots a_n$ in $G$.

## Depends on

- [Unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md)
- [Morrill's calculi with brackets and a subexponential](../morrill-s-calculi-with-brackets-and-a.md)

## Proof depends on

- [Type-0 derivations through an internalising meta-formula](type-0-derivations-through-internalisation.md)

## Expansion

- Define ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b$ as the calculus on formulas without additive connectives whose meta-formulas have empty stoups, with the axiom and the rules for $\backslash$, $/$, $\cdot$, $\mathbf 1$, $[]^{-1}$ and $\langle\rangle$ of [Morrill's calculi](../morrill-s-calculi-with-brackets-and-a.md) restricted to empty stoups, and these rules for ${!}$: from $\Xi(\Delta_1, A, \Delta_2) \Rightarrow C$ infer $\Xi(\Delta_1, {!}A, \Delta_2) \Rightarrow C$; from $\Xi(\Delta_1, {!}A, \Phi, \Delta_2) \Rightarrow C$ infer $\Xi(\Delta_1, \Phi, {!}A, \Delta_2) \Rightarrow C$, and conversely, for a sequence $\Phi$ of tree terms; from ${!}A \Rightarrow B$ infer ${!}A \Rightarrow {!}B$; and from $\Xi({!}A, \Gamma_1, [{!}A, \Gamma_2], \Gamma_3) \Rightarrow C$ infer $\Xi({!}A, \Gamma_1, [[\Gamma_2]], \Gamma_3) \Rightarrow C$ (Kanovich, Kuznetsov and Scedrov, Section 7).
- Prove that for the meta-formula $\Phi = (s / s) / {!}Z_1, {!}Z_1, \ldots, (s / s) / {!}Z_N, {!}Z_N, (s / s) / \langle\rangle\langle\rangle q; [[q]]$, whose stoup holds every formula before the semicolon, the sequent $\Phi, s \Rightarrow s$ is derivable in ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b(\mathrm{st})$ (Kanovich, Kuznetsov and Scedrov, Proposition 9).
- Prove that for the same meta-formula $\Phi$ and each $A_i \in \mathcal A_G$, the rule from $\Phi, \Delta_1, A_i, \Delta_2 \Rightarrow C$ to $\Phi, \Delta_1, \Delta_2 \Rightarrow C$ is admissible in ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b(\mathrm{st})$ (Kanovich, Kuznetsov and Scedrov, Proposition 9).
- Prove that a sequent without stoups derivable in ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b(\mathrm{st})$ is derivable in ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b$ (Kanovich, Kuznetsov and Scedrov, Proposition 3).
- Prove that the cut rule is admissible in ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b$ (Kanovich, Kuznetsov and Scedrov, Proposition 1).
- Prove that the meta-formula ${!}((s / s) / {!}Z_1), {!}Z_1, \ldots, {!}((s / s) / {!}Z_N), {!}Z_N, {!}((s / s) / \langle\rangle\langle\rangle q), [[q]]$ internalises $\mathcal A_G$ in ${!}^{2018}_{\mathbf b}\mathbf L^* \mathbf b$ (Kanovich, Kuznetsov and Scedrov, Proposition 8).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 4 (the modified 2018 system), Section 6 (Proposition 1), Section 7 (Proposition 3 and the systems without stoups) and Section 9 (Propositions 8 and 9, and Lemma 2 with its proof).
