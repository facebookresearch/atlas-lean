# Soundness and completeness of multi-agent K

Fix a finite nonempty set of agents of size $n$ and a nonempty set of propositional letters. Use the [basic modal language](pal-formulas.md#basic-modal-fragment) built from letters, negation, conjunction and the knowledge operators $K_a$, with implication and falsity as abbreviations and with no announcements or common knowledge. The Hilbert system $K_n$ consists of all substitution instances of classical propositional tautologies and the distribution schema

$$
K_a(\varphi \to \psi) \to (K_a\varphi \to K_a\psi)
$$

for each $a$, with modus ponens and necessitation (from a theorem $\varphi$ infer $K_a\varphi$ for any $a$). There are no additional axioms about any $K_a$ or about interactions between agents.

In an epistemic model $M$, the world set $W$ is nonempty and each $R_a$ is an arbitrary binary relation; in particular it need not be an equivalence relation. Interpret letters by the valuation, negation and conjunction classically, and $K_a\varphi$ at $w$ by truth of $\varphi$ at every $R_a$-successor of $w$. For every formula $\varphi$ of the basic modal language, $K_n\vdash\varphi$ if and only if $M,w\models\varphi$ at every world $w$ of every such model $M$ over the fixed letters and agents.

## Depends on

- [Basic modal fragment of the source grammar](pal-formulas.md#basic-modal-fragment)
- [Epistemic models](../model.md)

## Expansion

State the Hilbert derivability relation on this fragment separately. For completeness, state the extension of a consistent set to a maximal consistent one and the canonical epistemic model on those sets, with $X R_a Y$ exactly when $\{\varphi : K_a\varphi \in X\} \subseteq Y$ and each letter true at $X$ exactly when it belongs to $X$. Link the truth lemma for that model, including the existence of an $a$-successor falsifying $\varphi$ whenever $K_a\varphi \notin X$.

## Sources

- R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, MIT Press, 1995; first paperback edition, 2003, whose pagination is cited here. Section 2.1, pp. 16 and 18 (nonempty letters and worlds); §3.1, pp. 51–52 (the language and unrestricted models), p. 53 (axioms A1–A2 and rules R1–R2), pp. 55–56 (Lemma 3.1.2), and pp. 56–58 (Theorem 3.1.3 and its canonical-model proof).
- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, [§2.1](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi) (the basic modal language and PAL-friendly theories), [Appendix A, “Kripke model”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke), [Appendix D, “Normal modal logic”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-D-normal-ML.html) (the displayed form of the K axiom and rules), and [Appendix E, §1, “Schematic validity”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-E-PAL.html#Pub-Tautology) (soundness and completeness of multi-modal K for all pointed Kripke models).
