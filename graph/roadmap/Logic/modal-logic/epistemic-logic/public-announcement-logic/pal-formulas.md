# Formulas of public announcement logic

The public announcement language without common knowledge has two presentations here.
The planned calculus uses the source grammar below. The existing Lean presentation uses
a different Boolean basis, so its primitive formulas are not the source's primitive formulas.

## Source grammar

Fix a nonempty set $P$ of propositional letters and a finite nonempty set $A$ of agents.
The source grammar is

$$
F ::= p \mid \neg F \mid F \land F \mid K_a F \mid [F!]F, \qquad p \in P,\ a \in A.
$$

In $[F!]G$, both the announcement $F$ and the postcondition $G$ range over this grammar.
In particular, either side can contain further announcements. The language has no
common-knowledge constructor.

In this presentation $F\to G$ abbreviates $\neg(F\land\neg G)$ and $F\leftrightarrow G$
abbreviates $(F\to G)\land(G\to F)$. Fix one letter $p_0\in P$ to write falsity as
$\bot := p_0\land\neg p_0$. This convention uses the assumption that $P$ is nonempty.

### Basic modal fragment

The basic modal language uses the same letters, agents, and Boolean abbreviations, but
omits the announcement constructor throughout the grammar. It also has no
common-knowledge constructor.

## Lean presentation

The linked [announcement language without common knowledge](../../modal-logics-of-model-change/announcement-elimination/ann-formula.md)
uses atoms, primitive falsity, primitive implication, individual knowledge, and two-place
announcements. Its atom and agent types need not be nonempty or finite. Negation, conjunction,
and equivalence are derived connectives. The linked
[basic-formula predicate](../is-basic.md) picks out expressions with no announcement anywhere,
including under knowledge or in either operand of an implication.

## Sources

- A. Baltag and B. Renne, [Dynamic Epistemic Logic, §2.1](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi), *Stanford Encyclopedia of Philosophy*, grammars (ML) and (PAL) and the letter and agent assumptions. The source writes $[a]F$ for $K_a F$.
- [Appendix A, “Kripke models for modal logic”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke), for the use of Boolean abbreviations; the choice of $p_0$ above specifies the falsity abbreviation used here.
