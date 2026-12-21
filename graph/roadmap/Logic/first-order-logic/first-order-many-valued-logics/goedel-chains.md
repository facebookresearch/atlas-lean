# Gödel chains

A *Gödel algebra* is an MTL-algebra $(A, *, \Rightarrow, \sqcap, \sqcup, 0, 1)$, as defined on [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md), that satisfies $x * x = x$ for every $x \in A$. A *Gödel chain* is a totally ordered Gödel algebra. In every Gödel chain, for all elements $x$ and $y$,

$$
x * y = \min(x, y), \qquad x \Rightarrow y = \begin{cases} 1 & \text{if } x \leq y, \\ y & \text{otherwise.} \end{cases}
$$

Examples are the chains with these operations, ordered as real numbers, on the sets $G_\uparrow = \{1 - 1/n : n \geq 1\} \cup \{1\}$, $G_\downarrow = \{1/n : n \geq 1\} \cup \{0\}$, $G_n = \{0, \tfrac{1}{n-1}, \dots, \tfrac{n-2}{n-1}, 1\}$ for each integer $n \geq 2$, and $[0,1]$, the last of which is written $[0,1]_{\mathrm{G}}$.

For a Gödel chain $\mathcal{A}$, first-order formulas, $\mathcal{A}$-models, safe models, the truth value $\|\varphi\|^{\mathcal{A}}_{\mathbf{M},v}$ of a formula $\varphi$ in a model $\mathbf{M}$ under an evaluation $v$ of the variables, and the set $\mathrm{TAUT}_{\mathcal{A}}\forall$ of first-order tautologies are defined as for NM-chains on that page, with the operations of $\mathcal{A}$. One writes $\mathcal{A} \models \varphi$ when $\varphi \in \mathrm{TAUT}_{\mathcal{A}}\forall$, that is, when $\|\varphi\|^{\mathcal{A}}_{\mathbf{M},v} = 1$ for every safe $\mathcal{A}$-model $\mathbf{M}$ and every evaluation $v$.

## Remarks

The source's claims beyond the statement above. The source observes, citing N. Preining's 2003 thesis, that every finite Gödel chain with $n$ elements is isomorphic to $G_n$ (Section 2.2, p. 5).

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)

## Proof depends on

None.

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.2, p. 5 (Gödel algebras, the operations of a Gödel chain, the chains $G_\uparrow$, $G_\downarrow$, $G_n$ and $[0,1]_{\mathrm{G}}$), and Section 2.3, pp. 7–9 (first-order semantics over the chains of NM and of Gödel logic).
