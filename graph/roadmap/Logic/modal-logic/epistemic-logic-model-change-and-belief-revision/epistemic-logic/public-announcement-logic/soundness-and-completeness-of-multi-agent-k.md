# Soundness and completeness of multi-agent K

Fix a finite nonempty set $A$ of $n$ agents and a nonempty set $P$ of propositional letters. The [basic modal fragment](pal-formulas.md) uses letters, negation, conjunction and $K_a$ for $a\in A$. Implication and falsity are abbreviations. Neither announcements nor common knowledge occur.

Write $K_n\vdash F$ for [Hilbert derivability](multi-agent-k/derivability.md) from propositional tautology instances and distribution for each agent, by modus ponens and necessitation. Let $M$ range over [epistemic models](../model.md) over $A,P$ with nonempty world set $W^M$. Each agent's relation is arbitrary, not necessarily an equivalence relation. Write $M,w\models F$ for [truth at $w$](multi-agent-k/satisfaction.md), with $K_a$ quantifying over all successors for agent $a$.

For every formula $F$ of the fragment,

$$
K_n\vdash F \quad\Longleftrightarrow\quad
\text{for every }M\text{ and every }w\in W^M,\quad M,w\models F.
$$

## Depends on

- [Formulas of public announcement logic (basic modal fragment)](pal-formulas.md)
- [Epistemic models](../model.md)
- [Hilbert derivability in multi-agent K](multi-agent-k/derivability.md)
- [Satisfaction in the basic modal fragment](multi-agent-k/satisfaction.md)

## Proof depends on

- [Soundness of multi-agent K](multi-agent-k/soundness.md)
- [Consistency in multi-agent K](multi-agent-k/consistency.md)
- [Lindenbaum's lemma for multi-agent K](multi-agent-k/maximal-extension.md)
- [The canonical model of multi-agent K](multi-agent-k/canonical-model.md)
- [Truth lemma for multi-agent K](multi-agent-k/truth-lemma.md)

## Sources

- R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About Knowledge*, MIT Press, 1995; first paperback edition, 2003, whose pagination is cited here. Section 2.1, pp. 16 and 18 (nonempty letters and worlds); §3.1, pp. 51–52 (the language and unrestricted models), p. 53 (axioms A1–A2 and rules R1–R2), pp. 55–56 (Lemma 3.1.2), and pp. 56–58 (Theorem 3.1.3 and its canonical-model proof).
- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, [§2.1](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi) (the basic modal language and PAL-friendly theories), [Appendix A, “Kripke model”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke), [Appendix D, “Normal modal logic”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-D-normal-ML.html) (the displayed form of the K axiom and rules), and [Appendix E, §1, “Schematic validity”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-E-PAL.html#Pub-Tautology) (soundness and completeness of multi-modal K for all pointed Kripke models).
- H. van Ditmarsch, J. Y. Halpern, W. van der Hoek and B. Kooi, [*An Introduction to Logics of Knowledge and Belief*](https://arxiv.org/abs/1503.00806v1), in *Handbook of Epistemic Logic*, College Publications, 2015, Definitions 1.15–1.17 (pp. 32–34), §1.2.5 (pp. 38–40, canonical countermodel) and Theorem 1.9(1) (p. 41, no optional axioms).
- J. Y. Halpern and Y. Moses, [*A guide to completeness and complexity for modal logics of knowledge and belief*](https://www.cs.cornell.edu/home/halpern/papers/guide.pdf), *Artificial Intelligence* 54 (1992), authors' version of October 2, 1996, Lemma 2.2 and the proof of Theorem 2.3 (pp. 6–8, maximal consistent sets and the truth lemma).
