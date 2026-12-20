# Complete first-order theory

Let $L$ be a first-order language with equality and $T$ an $L$-theory, meaning a set of $L$-sentences (closed $L$-formulas with no free variables). A nonempty $L$-structure $M$ models $T$ if $M \models \sigma$ for every $\sigma \in T$, and $T$ is *satisfiable* if it has a nonempty model in the universe of the symbols of $L$. For an $L$-sentence $\varphi$, write $T \models \varphi$ if every nonempty model of $T$ in that universe satisfies $\varphi$.

The theory $T$ is *complete* if $T$ is satisfiable and, for every $L$-sentence $\varphi$, either $T \models \varphi$ or $T \models \neg \varphi$.

No deductive closure of $T$ is assumed: completeness requires semantic entailment of $\varphi$ or $\neg \varphi$ rather than syntactic membership of $\varphi$ or $\neg \varphi$ in $T$. An unsatisfiable theory is not complete.

## Sources

- [Mathlib: `FirstOrder.Language.Theory.IsComplete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Satisfiability.lean#L386-L387), with [satisfiability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Satisfiability.lean#L66-L67) and [semantic entailment `ModelsBoundedFormula`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Satisfiability.lean#L279-L280).
- B. van den Berg, [*Model Theory 2015/2016*, Chapter 1 (`syllabus_week_1.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_1.pdf), University of Amsterdam, Spring 2016, Exercise 1, p. 3, and [Chapter 4 (`syllabus_week_3.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_3.pdf), §1, p. 1.
