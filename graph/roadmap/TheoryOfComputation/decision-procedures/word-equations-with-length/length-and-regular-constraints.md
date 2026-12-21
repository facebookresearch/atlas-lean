# Word equations with length and regular constraints

A length constraint restricts the lengths of the words a solution assigns to the variables by linear arithmetic; a regular constraint requires the word assigned to a variable to lie in a given regular language. Adding either kind to a word equation defines a satisfiability problem.

Let $A$ be a nonempty finite alphabet of constants and $X$ a finite set of variables disjoint from $A$. A word equation $\alpha = \beta$ is a pair of words $\alpha, \beta \in (A \cup X)^*$, and a solution is a substitution $\sigma : X \to A^*$ (extended to $(A \cup X)^*$ as the morphism fixing every constant) with $\sigma(\alpha) = \sigma(\beta)$. Variables may be mapped to the empty word: solutions are taken in the free monoid $A^*$, not in the free semigroup $A^+$.

- A **length constraint** restricts the vector $(|\sigma(x)|)_{x \in X}$ of lengths, in one of three presentations: (i) a first-order Presburger formula over the natural numbers whose atoms say that a signed affine expression $c_0 + \sum_{x} c_x |x|$ with integer coefficients is zero or is at most zero, its quantifiers ranging over all natural numbers; (ii) a finite list of such expressions, each required to be zero (the empty list imposes nothing); (iii) a quantifier-free Boolean combination of equalities $c_0 + \sum_{x} c_x |x| = 0$. The substitution $\sigma$ satisfies the constraint when it holds with $|x|$ interpreted as $|\sigma(x)|$.
- A **regular constraint** names a variable $x$ and gives an explicitly listed nondeterministic finite automaton over $A$, possibly with $\varepsilon$-transitions (initial and final states, letter transitions and $\varepsilon$-transitions), together with a list of states that contains every state the automaton mentions. A solution $\sigma$ satisfies it when $\sigma(x)$ lies in the language of the automaton.

An instance is a word equation together with an optional length constraint and a finite list of regular constraints. It is **satisfiable** when a single substitution $\sigma$ solves the equation, satisfies the length constraint if there is one, and satisfies every regular constraint in the list.

## Remarks

The source's claims beyond the statement above. Ciobanu (arXiv:2406.02160v1, Section 2) recalls that nobody knows whether satisfiability can be decided for word equations under length constraints of the form (1); the question is a famous open one.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; read as the accepted version arXiv:2007.15478v6, Section 2 (length constraints as Presburger formulas, regular constraints, the satisfiability problem) and Section 1 (open status). (not read; unverified)
- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Definitions 2–4 and Remark 2 (length atoms as linear equalities in a quantifier-free Boolean logic; simulation of strict inequalities by fresh variables), and Section 1 (open status).
- Joel D. Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Word Equations: Decidable and Undecidable Theories", Reachability Problems (RP 2018), LNCS 11123, pp. 15–29, 2018, <https://doi.org/10.1007/978-3-030-00250-3_2>, Section 2 (linear length constraints as systems of linear Diophantine equations, regular constraints by finite automata) and Section 1 (open status, Matiyasevich's reduction).
- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68:662–739, 2024 (online 2021), <https://doi.org/10.1007/s00224-021-10058-5>, Section 1 (PSPACE-completeness with regular constraints, open status with length constraints). (not read; unverified)
- Laura Ciobanu, "Word Equations, Constraints, and Formal Languages", Developments in Language Theory (DLT 2024), LNCS 14791, 2024, <https://doi.org/10.1007/978-3-031-66159-4_1>; read as arXiv:2406.02160v1, Section 2 (problems (WordEqn, LEN) and (WordEqn, RAT)).
