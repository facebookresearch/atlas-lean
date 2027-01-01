# The marked calculus ELᵐᵏ

Types are those of the [calculus $\mathbf{EL}^-$](el-minus.md). A *marked type* $B_{(m)}$ is a type $B$ together with a bit $m \in \{0, 1\}$; it is *unmarked* when $m = 0$ and *marked* when $m = 1$. A *marked sequent* $\Pi \to A$ pairs a finite sequence $\Pi$ of marked types, its antecedent, with a type $A$, its succedent. Below, $\Pi, \Gamma, \Delta, \Delta_1, \Delta_2$ stand for finite sequences of marked types, possibly empty, and $m, m_1, m_2$ for bits; for $\Gamma = (B_1)_{(m_1)}, \ldots, (B_k)_{(m_k)}$, the sequence ${!}\Gamma$ is $(!B_1)_{(m_1)}, \ldots, (!B_k)_{(m_k)}$.

The calculus $\mathbf{EL}^{\mathrm{mk}}$ derives marked sequents from the axioms $p_{(0)} \to p$, one for each primitive type $p$, by the following rules.

- $(\to /)$ and $(\to \backslash)$, each allowed only when $\Pi$ contains an unmarked type: from $\Pi, A_{(m)} \to B$ infer $\Pi \to B / A$, and from $A_{(m)}, \Pi \to B$ infer $\Pi \to A \backslash B$.
- $(/ \to)$ and $(\backslash \to)$: from $\Pi \to A$ and $\Delta_1, B_{(m)}, \Delta_2 \to C$ infer $\Delta_1, (B / A)_{(m)}, \Pi, \Delta_2 \to C$, and from the same two premises infer $\Delta_1, \Pi, (A \backslash B)_{(m)}, \Delta_2 \to C$.
- $(! \to)$, allowed only when $\Delta_1, \Delta_2$ contains an unmarked type: from $\Delta_1, A_{(m)}, \Delta_2 \to B$ infer $\Delta_1, (!A)_{(1)}, \Delta_2 \to B$.
- $(\to !)$: from ${!}\Gamma, \Delta \to A$ infer ${!}\Gamma, {!}\Delta \to {!}A$.
- Weakening, at any place of the antecedent and for any type $B$: from $\Delta_1, \Delta_2 \to C$ infer $\Delta_1, (!B)_{(1)}, \Delta_2 \to C$.
- Contraction, at the left end of the antecedent: from $(!A)_{(m_1)}, (!A)_{(m_2)}, \Delta \to B$ infer $(!A)_{(\min\{m_1, m_2\})}, \Delta \to B$.
- Permutation: from $\Delta_1, B_{(m_2)}, (!A)_{(m_1)}, \Delta_2 \to C$ infer $\Delta_1, (!A)_{(m_1)}, B_{(m_2)}, \Delta_2 \to C$, and from $\Delta_1, (!B)_{(m_2)}, A_{(m_1)}, \Delta_2 \to C$ infer $\Delta_1, A_{(m_1)}, (!B)_{(m_2)}, \Delta_2 \to C$.

Cut is not a rule. The bits are used only inside derivations: a sequent $\Pi \to A$ in the sense of $\mathbf{EL}^-$ is derivable in $\mathbf{EL}^{\mathrm{mk}}$ when giving each type of $\Pi$ a suitable bit yields a derivable marked sequent. The right-division fragment $\mathbf{EL}^{\mathrm{mk}}_{/}$ has only the types built from primitive types by $/$ and $!$, the same axioms, and all the rules above except $(\to \backslash)$ and $(\backslash \to)$.

## Depends on

- [The calculus EL⁻: an exponential under Lambek's restriction](el-minus.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §6, pp. 13–14 (marked sequents, the notation ${!}\Gamma$ for them, the axioms and rules of $\mathbf{EL}^{\mathrm{mk}}$ with cut-free derivations, and the bits being forgotten at the end) and §9, p. 20 (the fragment $\mathbf{EL}^{\mathrm{mk}}_{/}$ in Theorem 12).
