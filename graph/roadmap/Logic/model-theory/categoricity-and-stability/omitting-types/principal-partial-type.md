# Principal (isolated) partial type over a theory

Let $L$ be a first-order language with equality, $T$ an $L$-theory (not necessarily complete), $n \in \mathbb{N}$, and $\Phi(\bar{x})$ a [partial $n$-type](realizing-and-omitting-a-partial-type.md) in $L$ in the distinct free variables $\bar{x} = (x_1, \dots, x_n)$.

An $L$-formula $\psi(\bar{x})$ with free variables contained in $\{x_1, \dots, x_n\}$ *isolates* $\Phi$ over $T$ (or is a *principal formula* for $\Phi$ over $T$) if:

1. the $L$-theory $T \cup \{\exists \bar{x}\, \psi(\bar{x})\}$ is satisfiable (that is, some nonempty model of $T$ contains a tuple satisfying $\psi$); and
2. for every $\varphi \in \Phi$,

$$
T \models \forall \bar{x}\, (\psi(\bar{x}) \to \varphi(\bar{x})).
$$

The partial $n$-type $\Phi$ is *principal* (or *isolated*) over $T$ if there exists an $L$-formula $\psi(\bar{x})$ that isolates $\Phi$ over $T$, and *non-principal* (or *non-isolated*) over $T$ otherwise.

If $T$ is unsatisfiable, condition 1 fails for every formula $\psi$, so no partial type is principal over $T$. If $T$ is satisfiable and $\Phi = \emptyset$, condition 2 holds vacuously for $\psi(\bar{x}) \equiv \top$ (or $x_1 = x_1$ when $n \ge 1$), so the empty partial type is principal over $T$. If no nonempty model of $T$ realizes $\Phi$, conditions 1 and 2 cannot both hold, so $\Phi$ is non-principal over $T$. When $n = 0$, the quantifier blocks $\exists \bar{x}$ and $\forall \bar{x}$ are empty: $\psi$ is an $L$-sentence such that $T \cup \{\psi\}$ is satisfiable and $T \models \psi \to \varphi$ for every sentence $\varphi \in \Phi$.

## Depends on

- [Realizing and omitting a partial type](realizing-and-omitting-a-partial-type.md)

## Proof depends on

None.

## Sources

- B. van den Berg, [*Model Theory 2015/2016*, Chapter 8 (`syllabus_week_6.pdf`)](https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Model%20theory%202016/syllabus_week_6.pdf), University of Amsterdam, Spring 2016, §1, Definition 8.3, p. 8 (an arbitrary partial $n$-type isolated in an $L$-theory $T$).
- P. Schlicht, [*Lecture Notes: An Introduction to Model Theory*](http://www.math.uni-bonn.de/ag/logik/teaching/2017WS/Model%20theory/Notes.pdf), University of Bonn, 7 January 2018, §4.1, Definition 4.1.5, p. 19.
- University of Oxford, [*C1.1: Model Theory*](https://courses.maths.ox.ac.uk/pluginfile.php/95259/mod_resource/content/1/MT.pdf), 24 October 2021, §2 "Omitting a partial type", p. 20 (using the term *principal* for a partial type of $T$ satisfying the same two conditions).
