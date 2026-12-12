# Regular-ordered equations with regular constraints are PSPACE-complete

With regular constraints given by explicit nondeterministic finite automata, satisfiability is PSPACE-complete for regular-ordered and for regular word equations, and in PSPACE for all quadratic equations.

Let the input be a word equation $\alpha = \beta$ over an alphabet of constants $A$ together with, for each variable $x$ of the equation, a regular constraint $L_x \subseteq A^*$ given by an explicitly listed nondeterministic finite automaton; the question is whether some solution $h$ (variables mapped to possibly empty words) satisfies $h(x) \in L_x$ for every $x$. The size of the input is the length of its encoding, including all states and transitions of the automata.

1. For quadratic equations the problem is in PSPACE.
2. For regular-ordered equations, and for regular equations, with both sides nonempty (the convention of the two sources of this statement), the problem is PSPACE-complete. Hardness holds already for the regular-ordered equations $x_1 \# x_2 \# \cdots \# x_{m-1} = x_2 \# x_3 \# \cdots \# x_m$ with one constant $\#$ not in the alphabets of the automata.

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Length-directed Levi's lemma](../string-constraints-and-word-equations/levi-of-le.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../complexity-classes/savitch.md)

## Expansion

(1) Lin and Majumdar (Section 3.2 and Proposition 3.2) use their variant of the rules (Levi's method) annotated with transition matrices. Let the automata have $r$ states in total. For a word $w$, let $M_w$ be the Boolean $r \times r$ matrix whose $(p, q)$ entry records whether some automaton has a run from $p$ to $q$ on $w$; $w \mapsto M_w$ is a morphism into the finite monoid of Boolean matrices. A configuration is a pair $(E', f)$ where $f$ assigns a matrix to each variable. Initially one guesses $f$ that is consistent with the constraints (for $x \in L(\mathcal A)$, the entry from an initial to a final state of $\mathcal A$ in $f(x)$ is $1$) and realizable, meaning each $f(x)$ equals $M_w$ for some word $w$; realizability is checked by guessing $w$ letter by letter while storing only the current matrix. When a rule replaces $x$ by $yx$ or $ax$, the annotation is split into factors whose product is the old matrix, with the new value of $x$ again realizable; an erased variable must have the identity matrix, which is the matrix of the empty word. The trivial configuration is reached exactly when a solution satisfying the constraints exists. Configurations have polynomial size and the matrix monoid has at most $2^{r^2}$ elements, so a guessed accepting path can be bounded by an exponential cutoff and searched in nondeterministic polynomial space, hence PSPACE by Savitch's theorem.

Membership in (2) follows from (1), since regular-ordered equations are regular and regular equations are quadratic.

(2) reduces the *intersection nonemptiness* problem for nondeterministic finite automata, deciding whether $\bigcap_{i=1}^m L(M_i) \ne \varnothing$ for given NFAs $M_1, \dots, M_m$ over $\Sigma$, which is PSPACE-hard (Kozen). With $\# \notin \Sigma$, take $\alpha = x_1 \# x_2 \# \cdots \# x_{m-1}$, $\beta = x_2 \# x_3 \# \cdots \# x_m$ and constraints $L_{x_i} = L(M_i)$. If $w$ lies in the intersection, then $h(x_i) = w$ for all $i$ is a solution. Conversely, in a solution no $h(x_i)$ contains $\#$, so comparing the $\#$-separated blocks gives $h(x_1) = h(x_2) = \cdots = h(x_m)$, a word in every $L(M_i)$. Each variable occurs at most once per side, and the shared variables $x_2, \dots, x_{m-1}$ occur in the same order on both sides, so the equation is regular-ordered; it is not strictly regular-ordered, since $x_1$ and $x_m$ occur on one side only. The PSPACE-hardness of intersection nonemptiness is a classical result without a page here. Since the hard instances are also quadratic, (1) and (2) together make the problem PSPACE-complete for quadratic equations as well; this consequence is derived here and is not a classification stated by the sources.

## Sources

- Florin Manea, Dirk Nowotka and Markus L. Schmid, "On the Solvability Problem for Restricted Classes of Word Equations", Developments in Language Theory (DLT 2016), LNCS 9840, pp. 306–318, 2016, <https://doi.org/10.1007/978-3-662-53132-7_25>; read as the author preprint <http://www.mlschmid.de/preprints/conferences/2016_DLT_preprint.pdf>, Theorem 7 (PSPACE-completeness for regular equations, with the reduction above from the PSPACE-hard intersection emptiness problem for NFAs) and Section 2 (equations with nonempty sides, regular constraints given as NFAs).
- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 2 (equations with nonempty sides, regular constraints as NFAs) and Proposition 19 (PSPACE-completeness for regular-ordered equations).
- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; read as the accepted version arXiv:2007.15478v6, Proposition 3.2 (PSPACE for quadratic equations with regular constraints).
