# Realizing and omitting a partial type

Let $L$ be a first-order language with equality, $n \in \mathbb{N}$, and $\bar{x} = (x_1, \dots, x_n)$ a fixed sequence of $n$ distinct variables. A *partial $n$-type* in $L$ is a set $\Phi(\bar{x})$ of $L$-formulas whose free variables are contained in $\{x_1, \dots, x_n\}$. No consistency or completeness assumption is placed on $\Phi$: it may be empty, incomplete, or unsatisfiable.

Let $M$ be a nonempty $L$-structure.

- A tuple $\bar{a} = (a_1, \dots, a_n) \in M^n$ *realizes* $\Phi$ in $M$ if $M \models \varphi(\bar{a})$ for every $\varphi \in \Phi$.
- The structure $M$ *realizes* $\Phi$ if there exists a tuple $\bar{a} \in M^n$ that realizes $\Phi$ in $M$.
- The structure $M$ *omits* $\Phi$ if no tuple $\bar{a} \in M^n$ realizes $\Phi$ in $M$.

When $n = 1$, a partial $1$-type is a set of $L$-formulas with free variables among $\{x_1\}$, and $M$ realizes $\Phi$ if some element $a \in M$ satisfies every formula in $\Phi$. For the degenerate case $\Phi = \emptyset$, every tuple in $M^n$ realizes $\emptyset$ vacuously, so every nonempty $L$-structure realizes $\emptyset$. For $n = 0$, a partial $0$-type is a set of $L$-sentences, and $M$ realizes $\Phi$ if and only if $M \models \sigma$ for every $\sigma \in \Phi$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 7 (`syllabus_week_6.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_6.pdf), University of Amsterdam, Spring 2016, §1, Definition 7.2, p. 1, with [Chapter 1 (`syllabus_week_1.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_1.pdf), Definitions 1.4–1.6, pp. 1–2 (formulas with free variables in $\{x_1, \dots, x_n\}$ and nonempty structures).
- W. Hodges and T. Scanlon, *First-order model theory*, Stanford Encyclopedia of Philosophy, substantive revision 25 January 2024, §3.4 "The omitting types theorem", <https://plato.stanford.edu/entries/modeltheory-fo/> (the one-variable case $n = 1$).
