# The binary tag-system halting problem

A binary tag system has a two-symbol alphabet $\Sigma$, a rule $R(a)\in\Sigma^*$ for each symbol $a$, and a deletion number $\beta\ge 1$. Its configuration is a finite word over $\Sigma$. If the word has at least $\beta$ symbols, one step deletes its first $\beta$ symbols and appends $R(a)$, where $a$ was the first symbol of the original word. A shorter word has no next step.

The input to the **binary tag-system halting problem** is such a system $T$ and an initial word $w\in\Sigma^*$. The question is whether $w\vdash^* w'$ for some word $w'$ with $|w'|<\beta$, where $\vdash^*$ denotes zero or more steps of $T$. The alphabet size is fixed at two; the deletion number is part of the system supplied as input.

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)
- [The stopping condition for a tag step](step-eq-none-iff.md)

## Sources

- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, pp. 650–651, Definitions 1 and 5.
