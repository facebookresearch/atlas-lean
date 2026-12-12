# The cover construction and disjunctive formulas of the modal μ-calculus

Disjunctive formulas are a normal form for the modal μ-calculus in which conjunction is used only in a tightly controlled way, through a construction that says exactly which formulas the successors of a state cover.

Formulas of the multimodal μ-calculus over propositional letters $p$, variables $X$ and actions $a$ are built from the constants $\top$ and $\bot$, from $p$, $\neg p$ and $X$ by $\vee$, $\wedge$, $\langle a\rangle$, $[a]$, $\mu X$ and $\nu X$, with negation only on propositional letters and constants; $\top$ holds at every state and $\bot$ at none. They are interpreted on transition systems with one accessibility relation for each action, as in the [one-relation case](../sat.md). Variables, propositional letters, the constants $\top$ and $\bot$, and their negations are *literals*.

For an action $a$ and a finite set $A$ of formulas, the *cover construction* $a \to A$ abbreviates

$$\bigwedge_{\alpha \in A} \langle a\rangle\alpha \;\wedge\; [a]\bigvee A ,$$

with the empty conjunction read as $\top$ and the empty disjunction as $\bot$: a state satisfies $a \to A$ when every formula of $A$ holds at some $a$-successor and every $a$-successor satisfies some formula of $A$. Ordinary modalities are expressible: $\langle a\rangle\alpha$ is equivalent to $a \to \{\alpha, \top\}$ and $[a]\alpha$ to $(a \to \{\alpha\}) \vee (a \to \emptyset)$.

The set of *disjunctive formulas* is the smallest set such that

1. every variable is disjunctive;
2. if $\alpha$ and $\beta$ are disjunctive, so is $\alpha \vee \beta$; if moreover $X$ occurs only positively in $\alpha$ and never in a context $X \wedge \gamma$, then $\mu X.\alpha$ and $\nu X.\alpha$ are disjunctive;
3. a conjunction $\alpha_1 \wedge \dots \wedge \alpha_n$ is disjunctive when each $\alpha_i$ is a literal or a formula $a \to A$ with $A$ a finite set of disjunctive formulas, and for each action $a$ at most one conjunct has the form $a \to A$.

For example, $\mu X.\big((a \to \{X\}) \vee \nu Y.(q \wedge a \to \{Y\})\big)$ is disjunctive; Janin and Walukiewicz give it for "$q$ holds almost always". It holds at a state exactly when every $a$-path from it is infinite and reaches a state from which $q$ holds at every state along every $a$-path. This is stronger than "every $a$-path from it is infinite and eventually always satisfies $q$": a $q$-state $s_0$ with an $a$-loop and an $a$-step to a $\neg q$-state $s_1$, whose only $a$-step goes to a $q$-state $s_2$ with an $a$-loop, satisfies the second property but not the formula, since no state on the path that stays at $s_0$ has $q$ along all its $a$-paths. In the handbook account of Bradfield and Stirling the same normal form appears as automaton normal form, written with the abbreviation $(a)\Gamma$ for $a \to \Gamma$, with the remark that Walukiewicz calls these formulas disjunctive; formulas in automaton normal form are weakly aconjunctive.

## Depends on

- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)

## Proof depends on

None.

## Expansion

A good expansion adds multimodal versions of the syntax and satisfaction pages, with one modality pair $\langle a\rangle$, $[a]$ for each action, the constants $\top$ and $\bot$ and named variables, so that the action-indexed construction becomes a direct dependency. The two expressibility equivalences of Remark 2.6 are small lemmas for their own pages.

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, 552–562; read in the extended version, BRICS Report RS-95-27 ([doi:10.7146/brics.v2i27.19929](https://doi.org/10.7146/brics.v2i27.19929), [PDF](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf)), whose numbering is cited here: Section 2 (syntax and semantics of the multimodal μ-calculus, with $\bot$ and $\top$ among the propositional letters, and literals), Definition 2.5 and Remark 2.6 (the construction $a \to A$ and the expressibility of $\langle a\rangle$ and $[a]$), Definition 4.1 and Remark 4.2 (disjunctive formulas and the examples).
- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 5.4 (automaton normal form, the abbreviation $(a)\Gamma$, the sublogic of anf formulas, footnote 4 identifying them with Walukiewicz's disjunctive formulae, and weak aconjunctivity).
