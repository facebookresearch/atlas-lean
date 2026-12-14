# The value of a formula in a Gödel chain is the value of its translation in the connected rotation

Let $\mathcal{A}$ be a [Gödel chain](goedel-chains.md) with universe $A$, and let $\mathcal{A}_{\mathrm{NM}}$, with universe $B \cup \{f\} \cup B'$ where $B = A \setminus \{0\}$, be its [connected rotation](connected-rotation-of-a-goedel-chain.md). Regard $A$ as the subset $B \cup \{0\}$ of $\mathcal{A}_{\mathrm{NM}}$: each $a \in A \setminus \{0\}$ is the element $a$ of $B$, and $0 \in A$ is the minimum $0$ of $\mathcal{A}_{\mathrm{NM}}$. Let $\mathbf{M} = (M, (m_c)_{c \in \mathbf{C}}, (r_P)_{P \in \mathbf{P}})$ be a safe $\mathcal{A}$-model, where $\mathbf{C}$ and $\mathbf{P}$ are the sets of constant and predicate symbols of the language, and let $\mathbf{M}' = (M, (m_c)_{c \in \mathbf{C}}, (r_P)_{P \in \mathbf{P}})$ be the $\mathcal{A}_{\mathrm{NM}}$-model with the same domain, constants and interpretations of the predicate symbols, read in $\mathcal{A}_{\mathrm{NM}}$, so that every atomic formula has the same value in $\mathbf{M}$ and in $\mathbf{M}'$ under every evaluation. Then for every formula $\varphi$ without $\exists$, with [squaring translation](squaring-translation.md) $\varphi^*$, and every evaluation $v$ of the variables in $M$, the value $\|\varphi^*\|^{\mathcal{A}_{\mathrm{NM}}}_{\mathbf{M}',v}$ is defined and

$$
\|\varphi\|^{\mathcal{A}}_{\mathbf{M},v} = \|\varphi^*\|^{\mathcal{A}_{\mathrm{NM}}}_{\mathbf{M}',v},
$$

where $\|\psi\|^{\mathcal{C}}_{\mathbf{N},v}$ is the truth value of $\psi$ in a $\mathcal{C}$-model $\mathbf{N}$ under $v$.

## Remarks

The source states: "**Theorem 16.** Let $\varphi$ be a formula, and $\mathcal{A}$ be a Gödel chain. Consider a safe $\mathcal{A}$-model $\mathbf{M} = \langle M, \langle m_c \rangle_{c \in \mathbf{C}}, \langle r_P \rangle_{P \in \mathbf{P}} \rangle$: construct an $\mathcal{A}_{\mathrm{NM}}$-model $\mathbf{M}' = \langle M, \langle m_c \rangle_{c \in \mathbf{C}}, \langle r'_P \rangle_{P \in \mathbf{P}} \rangle$ such that, for every evaluation $v$ and *atomic* formula $\psi$ $\|\psi\|^{\mathcal{A}}_{\mathbf{M},v} = \|\psi\|^{\mathcal{A}_{\mathrm{NM}}}_{\mathbf{M}',v}$. Then for every evaluation $v$ we have $\|\varphi\|^{\mathcal{A}}_{\mathbf{M},v} = \|\varphi^*\|^{\mathcal{A}_{\mathrm{NM}}}_{\mathbf{M}',v}$." (p. 19). The page adds the identification of $A$ with $B \cup \{0\}$, which the source leaves implicit, and states the result for the formulas without $\exists$, for which the source's Definition 2 defines $\varphi^*$.

## Depends on

- [Gödel chains](goedel-chains.md)
- [Connected rotation of a Gödel chain](connected-rotation-of-a-goedel-chain.md)
- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [The squaring translation of formulas without existential quantifiers](squaring-translation.md)

## Proof depends on

None.

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.3, pp. 8–9 (models, truth values and safe models), Definition 1, p. 7, and Theorem 16 with its proof, p. 19.
