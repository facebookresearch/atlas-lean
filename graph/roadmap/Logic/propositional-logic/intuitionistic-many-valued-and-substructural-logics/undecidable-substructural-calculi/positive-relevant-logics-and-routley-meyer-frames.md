# The positive relevant logics TWJ⁺, C⁺, T⁺, E⁺ and R⁺

Positive relevant logics are sets of formulas in $\wedge$, $\vee$, $\to$ closed under modus ponens and adjunction. The weakest one considered here, $\mathsf{TWJ}^+$, has the basic axioms of the connectives together with hypothetical syllogism, prefixing and suffixing, and $\mathsf{C}^+$, $\mathsf{T}^+$, $\mathsf{E}^+$ and $\mathsf{R}^+$ add further axioms cumulatively.

**Language.** Formulas are $\varphi ::= p_i \mid \varphi \wedge \varphi \mid \varphi \vee \varphi \mid \varphi \to \varphi$, with one propositional letter $p_i$ for each natural number $i$; there is no negation, fusion or truth constant.

**The logics.** For $\mathsf{L}$ one of $\mathsf{TWJ}^+$, $\mathsf{C}^+$, $\mathsf{T}^+$, $\mathsf{E}^+$ and $\mathsf{R}^+$, the logic $\mathsf{L}$ is the least set of formulas that contains every instance of each axiom scheme of $\mathsf{L}$ and is closed under modus ponens ($\varphi, \varphi \to \psi / \psi$) and adjunction ($\varphi, \psi / \varphi \wedge \psi$). The axiom schemes of $\mathsf{TWJ}^+$ are

$$
\varphi \to \varphi, \quad \varphi \wedge \psi \to \varphi, \quad \varphi \wedge \psi \to \psi, \quad (\varphi \to \psi) \wedge (\varphi \to \chi) \to (\varphi \to \psi \wedge \chi),
$$

$$
\varphi \to \varphi \vee \psi, \quad \psi \to \varphi \vee \psi, \quad (\varphi \to \chi) \wedge (\psi \to \chi) \to (\varphi \vee \psi \to \chi), \quad \varphi \wedge (\psi \vee \chi) \to (\varphi \wedge \psi) \vee (\varphi \wedge \chi),
$$

hypothetical syllogism $(\varphi \to \psi) \wedge (\psi \to \chi) \to (\varphi \to \chi)$, prefixing $(\varphi \to \psi) \to ((\chi \to \varphi) \to (\chi \to \psi))$ and suffixing $(\varphi \to \psi) \to ((\psi \to \chi) \to (\varphi \to \chi))$. $\mathsf{C}^+$ adds pseudo-modus ponens $\varphi \wedge (\varphi \to \psi) \to \psi$; $\mathsf{T}^+$ adds to $\mathsf{C}^+$ contraction $(\varphi \to (\varphi \to \psi)) \to (\varphi \to \psi)$; $\mathsf{E}^+$ adds to $\mathsf{T}^+$ the two E schemes $((\varphi \to \varphi) \to \psi) \to \psi$ and $\Box\varphi \wedge \Box\psi \to \Box(\varphi \wedge \psi)$, where $\Box\varphi$ abbreviates $(\varphi \to \varphi) \to \varphi$; and $\mathsf{R}^+$ adds to $\mathsf{E}^+$ assertion $\varphi \to ((\varphi \to \psi) \to \psi)$. No other schemes are included.

## Remarks

Other pages state the inclusions $\mathsf{TWJ}^+ \subseteq \mathsf{C}^+ \subseteq \mathsf{T}^+ \subseteq \mathsf{E}^+ \subseteq \mathsf{R}^+$ ([the inclusions of the five logics](system-inclusions.md)) and their strictness ([strictness of the first inclusion](twj-ssubset-c.md) and [strictness of the other three](proper-extensions.md)), and define the logic $\mathsf{B}^+$, in which the last three axioms of $\mathsf{TWJ}^+$ are replaced by rules ([derivability in B⁺](basic-derives.md)). The logics are interpreted on [Routley–Meyer frames](frame.md), by [truth at a point](sat.md) and [validity](valid-2.md). Each logic is [sound for its class of frames](sound-2.md), and $\mathsf{TWJ}^+$, $\mathsf{C}^+$, $\mathsf{T}^+$ and $\mathsf{R}^+$ are [complete for theirs](complete-of-ne-e.md). Over [semilattice frames](semilattice-frame.md) one obtains the [semilattice logic](semilattice-logic.md) $\mathsf{S}$ and the [logic of the single frame of finite sets of naturals](finset-logic.md) $\mathrm{Log}(\mathcal{P}_{\mathrm{fin}}(\mathbb{N}), \cup, \varnothing)$. The logic $\mathsf{SetFr}$ of set frames, the $\mathsf{R}^+$-frames with $x \cdot x \subseteq N \cdot x$, is on [its own page](set-frame-logic.md), and $\mathsf{R}^+ \subseteq \mathsf{SetFr} \subseteq \mathsf{S} \subseteq \mathrm{Log}(\mathcal{P}_{\mathrm{fin}}(\mathbb{N}), \cup, \varnothing)$ ([the semantic inclusions](logic-inclusions.md)).

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, 2026, pp. 1–27, doi:10.1017/jsl.2026.10277; read as arXiv:2605.29880v2, <https://arxiv.org/abs/2605.29880v2>: Section 2.1 (syntax and the axiomatic logics); Section 2.2 for the frames named in the remarks.
