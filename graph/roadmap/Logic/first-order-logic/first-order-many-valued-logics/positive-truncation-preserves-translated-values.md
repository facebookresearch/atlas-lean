# Replacing atomic values that are not positive by 0 preserves the values of translated formulas

Let $\mathcal{A}$ be an NM-chain with universe $A$ and strong negation $n$, as on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md), and let $A^+ = \{x \in A : x > n(x)\}$ be its set of positive elements. For an $\mathcal{A}$-model $\mathbf{M}$ write $\|\psi\|^{\mathcal{A}}_{\mathbf{M},v}$ for the truth value of a formula $\psi$ in $\mathbf{M}$ under an evaluation $v$ of the variables. Let $\mathbf{M} = (M, (m_c)_{c \in \mathbf{C}}, (r_P)_{P \in \mathbf{P}})$ be a safe $\mathcal{A}$-model, where $\mathbf{C}$ and $\mathbf{P}$ are the sets of constant and predicate symbols of the language, and let $\mathbf{M}^+ = (M, (m_c)_{c \in \mathbf{C}}, (r^+_P)_{P \in \mathbf{P}})$ be the $\mathcal{A}$-model with the same domain and constants in which, for every predicate symbol $P$ and tuple $\bar{m}$ of elements of $M$ of its arity, $r^+_P(\bar{m}) = r_P(\bar{m})$ if $r_P(\bar{m}) \in A^+$ and $r^+_P(\bar{m}) = 0$ otherwise. Then for every formula $\varphi$ without $\exists$ and every evaluation $v$, the value in $\mathbf{M}^+$ of its [squaring translation](squaring-translation.md) $\varphi^*$ is defined and

$$
\|\varphi^*\|^{\mathcal{A}}_{\mathbf{M},v} = \|\varphi^*\|^{\mathcal{A}}_{\mathbf{M}^+,v}.
$$

## Remarks

The source states: "**Lemma 3.** Let $\varphi$, $\mathcal{A}$, $\mathbf{M} = \langle M, \langle m_c \rangle_{c \in \mathbf{C}}, \langle r_P \rangle_{P \in \mathbf{P}} \rangle$ be a formula, an NM-chain (call $\mathcal{A}^+$ the set of its positive elements) and a safe $\mathcal{A}$-model. Construct an $\mathcal{A}$-model $\mathbf{M}^+ = \langle M, \langle m_c \rangle_{c \in \mathbf{C}}, \langle r'_P \rangle_{P \in \mathbf{P}} \rangle$ such that, for every evaluation $v$ and atomic formula $\psi$ $\|\psi\|^{\mathcal{A}}_{\mathbf{M}^+,v} = \|\psi\|^{\mathcal{A}}_{\mathbf{M},v}$ if $\|\psi\|^{\mathcal{A}}_{\mathbf{M},v} \in \mathcal{A}^+$, $0$ otherwise. Then $\|\varphi^*\|^{\mathcal{A}}_{\mathbf{M},v} = \|\varphi^*\|^{\mathcal{A}}_{\mathbf{M}^+,v}$, for every $v$." (p. 18). The page states it for the formulas without $\exists$, for which the source's Definition 2 defines $\varphi^*$.

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [The squaring translation of formulas without existential quantifiers](squaring-translation.md)

## Proof depends on

None.

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.2, p. 5 (positive elements), Section 2.3, pp. 8–9 (models, truth values and safe models), and Lemma 3 with its proof, p. 18.
