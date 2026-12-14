# Regular-ordered equations with regular constraints are PSPACE-complete

With regular constraints given by explicit nondeterministic finite automata, satisfiability of regular-ordered word equations is PSPACE-complete, already for the equations $x_1 \# x_2 \# \cdots \# x_{m-1} = x_2 \# x_3 \# \cdots \# x_m$.

Let the input be a word equation $\alpha = \beta$, with $\alpha$ and $\beta$ nonempty words over an alphabet of constants $A$ and a set of variables, together with, for each variable $x$ of the equation, a regular constraint $L_x \subseteq A^*$ given by an explicitly listed nondeterministic finite automaton. The alphabet $A$ is part of the input. The question is whether some solution $h$ of $\alpha = \beta$ (a substitution of possibly empty words over $A$ for the variables, fixing every constant) satisfies $h(x) \in L_x$ for every variable $x$. The size of the input is the length of its encoding, including all states and transitions of the automata.

Restricted to [regular-ordered](restricted-classes-of-word-equations.md) equations, this problem is PSPACE-complete. PSPACE-hardness holds already for the equations

$$x_1 \# x_2 \# \cdots \# x_{m-1} \;=\; x_2 \# x_3 \# \cdots \# x_m \qquad (m \ge 2),$$

with pairwise distinct variables $x_1, \dots, x_m$ and one constant $\# \in A$ on which no automaton has a transition, so that no word of any $L_{x_i}$ contains $\#$.

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Nielsen transformations decide quadratic word equations](nielsen-transformations-solve-quadratic-equations.md)
- [Intersection nonemptiness of deterministic finite automata is PSPACE-complete](../../automata-and-formal-languages/regular-languages-and-finite-automata/decision-problems-for-finite-automata/intersection-nonemptiness-of-finite-automata-is-pspace-complete.md)

## Expansion

Membership is part of Proposition 19 of Day, Manea and Nowotka, which states that the problem is PSPACE-complete; for its proof they refer to Theorem 7 of Manea, Nowotka and Schmid, whose statement includes membership for regular equations, a class that contains the regular-ordered ones. Manea, Nowotka and Schmid support membership with the remark that regular constraints can be easily incorporated into algorithms for the general solvability problem, which they cite as being in PSPACE (Plandowski; Jeż). The page on Nielsen transformations for quadratic equations is listed for a second route to membership: its third statement puts quadratic equations with regular constraints in PSPACE, and regular-ordered equations are regular and regular equations are quadratic. That is not the argument of Manea, Nowotka and Schmid, and the sources of that statement are marked there as not read, so the membership stated here rests on Proposition 19 of Day, Manea and Nowotka and Theorem 7 of Manea, Nowotka and Schmid.

Hardness, by the reduction of Manea, Nowotka and Schmid, which Day, Manea and Nowotka note is also sufficient for the regular-ordered case. Given finite automata $M_1, \dots, M_m$ over $\Sigma$, with $m \ge 2$, $\# \notin \Sigma$ and $A = \Sigma \cup \{\#\}$, take $\alpha = x_1 \# x_2 \# \cdots \# x_{m-1}$, $\beta = x_2 \# x_3 \# \cdots \# x_m$ and the constraints $L_{x_i} = L(M_i)$. If $w$ lies in $\bigcap_i L(M_i)$, then $h(x_i) = w$ for all $i$ is a solution satisfying the constraints, since $h(\alpha) = (w\#)^{m-2}w = h(\beta)$. Conversely, in a solution that satisfies the constraints no $h(x_i)$ contains $\#$, so comparing the $\#$-separated blocks of $h(\alpha) = h(\beta)$ gives $h(x_1) = h(x_2) = \cdots = h(x_m)$, a word in every $L(M_i)$. Each variable occurs at most once on each side, and the variables $x_2, \dots, x_{m-1}$, the only ones occurring on both sides, occur in the same order on both sides, so the equation is regular-ordered; it is not strictly regular-ordered, since $x_1$ and $x_m$ occur on one side only. The sources reduce from intersection nonemptiness for nondeterministic automata; Kozen's hard instances are deterministic automata, which are in particular nondeterministic ones, so his result supplies the hardness used here. The sources do not name the class of reductions; the map above copies the automata and writes down the equation.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>: Section 2 (equations with nonempty sides, ordered regular equations, regular constraints given as NFAs) and Section 4, the paragraph before Proposition 19 and Proposition 19 (PSPACE-completeness for regular-ordered equations, the proof for regular equations of Manea, Nowotka and Schmid being also sufficient), p. 18:11.
- Florin Manea, Dirk Nowotka and Markus L. Schmid, "On the Solvability Problem for Restricted Classes of Word Equations", Developments in Language Theory (DLT 2016), LNCS 9840, pp. 306–318, 2016, <https://doi.org/10.1007/978-3-662-53132-7_25>; read as the author preprint <http://www.mlschmid.de/preprints/conferences/2016_DLT_preprint.pdf>: Section 1 (the general solvability problem is in PSPACE, citing Plandowski and Jeż), Section 2 (regular constraints given as NFAs) and Section 4, the paragraph before Theorem 7 (regular constraints can be easily incorporated into algorithms for the general solvability problem), Theorem 7 and its proof (the reduction above from the PSPACE-hard intersection emptiness problem for NFAs), p. 7 of the preprint.
