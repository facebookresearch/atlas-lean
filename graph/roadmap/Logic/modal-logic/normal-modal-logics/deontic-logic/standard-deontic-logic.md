# Standard deontic logic

Standard deontic logic (SDL, also called KD) reads the box of a normal modal logic as "it is obligatory that".

**Syntax and axioms.** Fix a set of atoms (propositional variables). Formulas are built from the atoms and $\bot$ by implication $\to$ and the unary operator $\Box$, read "it is obligatory that" (deontic texts write $\mathsf{O}$ for $\Box$). As abbreviations, $\neg\varphi$ is $\varphi \to \bot$ and $\Diamond\varphi$ is $\neg\Box\neg\varphi$. SDL is the least set of formulas that contains, for all formulas $\varphi$, $\psi$ and $\chi$,

- the propositional axioms $\varphi \to (\psi \to \varphi)$, $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$ and $\neg\neg\varphi \to \varphi$,
- the distribution axiom $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$,
- every instance $\Box\varphi \to \Diamond\varphi$ of axiom D (a formula and its negation are not both obligatory),

and is closed under modus ponens (from $\varphi \to \psi$ and $\varphi$ infer $\psi$) and necessitation (from $\varphi$ infer $\Box\varphi$).

**Semantics.** A Kripke model consists of a nonempty set of worlds, a relation on the worlds (the worlds related to a world are those acceptable from its standpoint) and a valuation saying which atoms are true at each world. At a world, an atom holds when the valuation makes it true, $\bot$ never holds, $\varphi \to \psi$ holds when $\varphi$ fails or $\psi$ holds there, and $\Box\varphi$ holds when $\varphi$ holds at every world related to it. A formula is valid in the model when it holds at every world. The model is serial when every world is related to at least one world.

**Soundness.** Every formula derivable in SDL is valid in every serial Kripke model.

## Sources

- P. McNamara and F. Van De Putte, "Deontic Logic", *Stanford Encyclopedia of Philosophy*, Fall 2024 Edition (entry first published 2006, substantive revision 2021), [entry text](https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/) and [notes](https://plato.stanford.edu/archives/fall2024/entries/logic-deontic/notes.html), §2.1 (SDL axiomatized by TAUT, $\mathsf{O}$-K, NC, MP and $\mathsf{O}$-NEC; derived $\mathsf{O}$-OD, $\mathsf{O}$-M, $\mathsf{O}$-N, $\mathsf{O}$-RM, $\mathsf{O}$-RE; the axiom $\mathsf{O}$-U is not a theorem), note 20 (SDL is the normal modal logic often called D or KD, NC being the D axiom), §2.3 (serial acceptability semantics, validity of NC by seriality, secondary seriality for $\mathsf{O}$-U), §4.1 (Chisholm's puzzle).
- J. F. Horty, "Reasoning with moral conflicts", *Noûs* 37(4) (2003), 557–605, doi:[10.1046/j.1468-0068.2003.00452.x](https://doi.org/10.1046/j.1468-0068.2003.00452.x); published version posted on the author's publications page: [source text](http://www.horty.umiacs.io/articles/2001-rmc-pub.pdf), Appendix A.2 (standard deontic models $\langle W,f,v\rangle$ with $f(\alpha)\neq\emptyset$; standard deontic logic is a normal modal logic).
