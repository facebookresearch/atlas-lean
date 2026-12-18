# Tarski–Vaught test for elementary substructures

Let $L$ be a first-order language with equality, $M$ an $L$-structure, and $S$ an $L$-substructure of $M$. Suppose that for every $n \in \mathbb{N}$, every $L$-formula $\varphi(y_1, \dots, y_n, x)$ in $n + 1$ variables with no extra free variables, every tuple $\bar{a} \in S^n$, and every element $m \in M$ such that $M \models \varphi(\bar{a}, m)$, there exists an element $b \in S$ such that $M \models \varphi(\bar{a}, b)$.

Then $S$ is an *elementary substructure* of $M$: for every $n \in \mathbb{N}$, every $L$-formula $\psi(x_1, \dots, x_n)$ in $n$ free variables, and every tuple $\bar{a} \in S^n$,

$$
M \models \psi(\bar{a}) \quad \Longleftrightarrow \quad S \models \psi(\bar{a}).
$$

No nonemptiness assumption on $M$ is required. The case $n = 0$ is included in the hypothesis, so any one-variable $L$-formula satisfied by an element of $M$ has a witness in $S$.

## Sources

- [Mathlib: `FirstOrder.Language.Substructure.isElementary_of_exists`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/ElementarySubstructures.lean#L128-L133), with [`Substructure.IsElementary`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/ElementarySubstructures.lean#L41-L42).
- B. van den Berg, [*Model Theory 2015/2016*, Chapter 3 (`syllabus_week_2.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_2.pdf), University of Amsterdam, Spring 2016, §3.1, Theorem 3.6, pp. 2–3 (stating the equivalence for an arbitrary embedding $h \colon M \to N$).
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, Lemma 1.2.5, p. 6 (stating the equivalence for an arbitrary subset $M \subseteq N$, where the witness condition also implies that $M$ is the domain of a substructure).
