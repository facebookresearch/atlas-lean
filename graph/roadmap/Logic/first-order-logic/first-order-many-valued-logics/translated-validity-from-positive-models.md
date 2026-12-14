# Validity of a translated formula is decided by the models whose atomic values are positive or 0

Let $\mathcal{A}$ be an NM-chain with universe $A$ and strong negation $n$, as on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md), and let $A^+ = \{x \in A : x > n(x)\}$ be its set of positive elements. For an $\mathcal{A}$-model $\mathbf{M}$, let $\mathbf{M}^+$ be the $\mathcal{A}$-model with the same domain and constants in which each predicate symbol $P$ is interpreted by $r^+_P(\bar{m}) = r_P(\bar{m})$ if $r_P(\bar{m}) \in A^+$ and $r^+_P(\bar{m}) = 0$ otherwise, where $r_P$ interprets $P$ in $\mathbf{M}$. Then for every formula $\varphi$ without $\exists$, with [squaring translation](squaring-translation.md) $\varphi^*$, $\mathcal{A} \models \varphi^*$ if and only if $\|\varphi^*\|^{\mathcal{A}}_{\mathbf{M}^+,v} = 1$ for every safe $\mathcal{A}$-model $\mathbf{M}$ and every evaluation $v$. Here $\mathcal{A} \models \varphi^*$ means that $\|\varphi^*\|^{\mathcal{A}}_{\mathbf{M},v} = 1$ for every safe $\mathcal{A}$-model $\mathbf{M}$ and every evaluation $v$, where $\|\psi\|^{\mathcal{A}}_{\mathbf{M},v}$ is the truth value of $\psi$ in $\mathbf{M}$ under $v$.

## Remarks

The source states: "**Theorem 15.** Let $\varphi$ be a formula and $\mathcal{A}$ be an NM-chain. 1. $\mathcal{A} \models \varphi^*$ iff $\|\varphi^*\|^{\mathcal{A}}_{\mathbf{M}^+,v}$, for every safe $\mathcal{A}$-model $\mathbf{M}$ and evaluation $v$." (p. 18), with the proof "Immediate from Lemma 3." (p. 18). The printed condition has no "$= 1$"; the page reads it with "$= 1$". The page states it for the formulas without $\exists$, for which the source's Definition 2 defines $\varphi^*$.

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)
- [The squaring translation of formulas without existential quantifiers](squaring-translation.md)

## Proof depends on

- [Replacing atomic values that are not positive by 0 preserves the values of translated formulas](positive-truncation-preserves-translated-values.md)

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.3, pp. 8–9 (truth values, safe models and validity), and Theorem 15 (1) with its proof, p. 18.
