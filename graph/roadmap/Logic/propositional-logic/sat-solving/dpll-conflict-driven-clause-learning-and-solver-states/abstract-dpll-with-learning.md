# Abstract DPLL with learning

An Abstract DPLL step relates two [states](../../dpll-algorithm/abstract-dpll-states-and-decision-levels/state.md). A state is either FailState or a pair $M \parallel F$, where $F$ is a propositional formula in conjunctive normal form, represented by a finite set of clauses, and $M$ is a [trail](../../dpll-algorithm/abstract-dpll-states-and-decision-levels/trail.md). A literal is a variable (a natural number) with a polarity. A clause is a list of literals read as a disjunction; $F,C$ means $F \cup \{C\}$. In $C \vee l$, the clause contains $l$ and $C$ denotes the remainder after removing all occurrences of $l$.

The trail lists literals in assignment order, marking decisions as $l^d$ and leaving other entries unmarked. Juxtaposition appends an entry or a suffix $N$. Occurrences of a variable must agree in polarity. A literal is undefined if neither polarity occurs on the trail. Write $M \models \neg C$ when the complement of each literal of $C$ occurs in $M$, including the vacuous case of the empty clause. Write $F \models C$ for [entailment over partial models](../../dpll-algorithm/abstract-dpll-states-and-decision-levels/entails.md): every partial assignment making at least one literal true in each clause of $F$ also makes a literal of $C$ true.

Write $S \Longrightarrow_R S'$ for a step from $S$ to $S'$ under [rule set](../../dpll-algorithm/abstract-dpll-states-and-decision-levels/rule-set.md) $R$. We omit the subscript in the rules below. The *Basic DPLL system* $\mathcal{B}$ has four transition rules:

- **UnitPropagate:** $M \parallel F, C \vee l \Longrightarrow M\, l \parallel F, C \vee l$ if $M \models \neg C$ and $l$ is undefined in $M$.
- **Decide:** $M \parallel F \Longrightarrow M\, l^d \parallel F$ if $l$ or $\neg l$ occurs in a clause of $F$ and $l$ is undefined in $M$.
- **Fail:** $M \parallel F, C \Longrightarrow \mathrm{FailState}$ if $M \models \neg C$ and $M$ contains no decision literal.
- **Backjump:** $M\, l^d\, N \parallel F, C \Longrightarrow M\, l' \parallel F, C$ if $M\, l^d\, N \models \neg C$, and some *backjump clause* $C' \vee l'$ satisfies:
    - $F, C \models C' \vee l'$;
    - $M \models \neg C'$;
    - $l'$ is undefined in $M$;
    - $l'$ or $\neg l'$ occurs in the current database $F,C$ or in $M\, l^d\, N$.

The *DPLL system with learning* $\mathcal{L}$ adds two rules:

- **Learn:** $M \parallel F \Longrightarrow M \parallel F, C$ if every atom of $C$ occurs in $F$ or in $M$, and $F \models C$.
- **Forget:** $M \parallel F, C \Longrightarrow M \parallel F$ if $F \models C$.

The restart-enabled system adds **Restart** to $\mathcal{L}$: $M \parallel F \Longrightarrow \emptyset \parallel F$, where $\emptyset$ denotes the empty trail.

For runs of this system and its two restrictions, see [finite reachability](abstract-dpll-and-failing-search-trees/reachable.md), [infinite derivations](abstract-dpll-and-failing-search-trees/infinite-derivation.md) and [finality with respect to Basic DPLL](abstract-dpll-and-failing-search-trees/basic-final.md). The [guide to the rules](abstract-dpll-and-failing-search-trees/README.md) describes decision levels and chronological backtracking.

## Sources

- R. Nieuwenhuis, A. Oliveras and C. Tinelli, "Solving SAT and SAT modulo theories: from an abstract Davis–Putnam–Logemann–Loveland procedure to DPLL(T)", *Journal of the ACM* 53(6):937–977, 2006, <https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf>, Section 2: Definition 2.1 (the Classical DPLL rules, decision levels), Definition 2.4 (the Basic DPLL system with Backjump), Definition 2.5 (the DPLL system with learning: Learn and Forget), and Definition 2.14 (the Restart rule).
