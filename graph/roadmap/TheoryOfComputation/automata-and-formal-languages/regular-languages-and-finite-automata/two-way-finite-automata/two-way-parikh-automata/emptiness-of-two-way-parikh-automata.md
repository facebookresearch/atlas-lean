# Emptiness of two-way nondeterministic Parikh automata is undecidable

A two-way Parikh automaton is a two-way nondeterministic finite automaton whose transitions add integer vectors, accepting when the final sum satisfies an existential Presburger formula; no algorithm decides whether it accepts any word, while emptiness is PSPACE-complete when each position may be visited only boundedly often.

A two-way Parikh automaton is given by a code listing an alphabet size $a$, a state count $n$, a dimension $d$, an initial state, a list of final states, a list of transitions $(q,x,q',r,v)$ with states $q,q'$, a symbol $x$, a direction $r$ and a vector $v\in\mathbb Z^d$, and a finite list of pairs $(b,B)$ of a base $b\in\mathbb Z^d$ and a finite list $B$ of periods in $\mathbb Z^d$. A code is well formed when its initial state, its final states and the states of every transition are below $n$, every transition symbol is below $a+2$, and all its vectors have length $d$. Codes are read through the primitive-recursive encodings of numbers, products and lists.

The symbols $0$ and $1$ are the left and right end-markers, and a letter $x<a$ is stored as $x+2$; a word $w$ over $\{0,\dots,a-1\}$ is read as $0$, then the stored letters of $w$, then $1$. The head starts on the left end-marker in the initial state with the zero vector, moves right when $r$ is true and left otherwise, cannot move left of the left end-marker, and each transition adds its vector to the current sum. The automaton accepts $w$ when some finite run ends in a final state just beyond the right end-marker with a sum $z$ in $\bigcup_{(b,B)}\bigl(b+\langle B\rangle_{\mathbb N}\bigr)$, that is, $z=b+\sum_{p\in B}k_p\,p$ for some listed $(b,B)$ and nonnegative integers $k_p$; this finite semilinear form is how the existential Presburger acceptance constraint is supplied.

**Theorem (Filiot, Guha and Mazzocchi).** There is no predicate on codes, decidable by a multi-stack machine, that holds on every well-formed code exactly when the coded automaton accepts no word (Theorem 4.1 of arXiv:1907.09362v1).

By contrast, emptiness is PSPACE-complete for deterministic and for bounded-visit two-way Parikh automata, and non-emptiness is NP-complete for $k$-visit ones with $k$ fixed, so emptiness is coNP-complete there (one-way Parikh automata being the case $k=1$); two-way deterministic Parikh automata are effectively equivalent to unambiguous one-way ones, and their inclusion, universality and equivalence problems are coNEXPTIME-complete, while these problems are undecidable for one-way nondeterministic Parikh automata (Klaedtke and Rueß).

## Depends on

- [Semilinear set of vectors](../../../context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some multi-stack machine has an undecidable halting set](../../../../computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

The reduction is from solvability in $\mathbb N$ of systems of polynomial equations $p_1=p_2$ with natural coefficients (Hilbert's tenth problem). For each polynomial $p$, words over an alphabet with letters $0_x$ for the variables and $1_{p'}$ for the subpolynomials $p'$ of $p$ encode a valuation $\nu$ by the number of $0_x$'s and a value by the number of $1_p$'s. By induction on $p$, a two-way Parikh automaton accepts exactly the correct encodings: for a sum it checks the two summands in separate passes and then counts letters in fresh dimensions with a linear constraint, and for a product it makes a nondeterministically chosen number $k$ of passes, adding the number of $1_{p_2}$'s to a counter on each pass, and requires $k$ to equal the number of $1_{p_1}$'s and the counter to equal the number of $1_{p_1\times p_2}$'s. Combining the automata for both sides of each equation gives one accepting a word iff the system has a solution.

## Sources

- Emmanuel Filiot, Shibashis Guha and Nicolas Mazzocchi, "Two-Way Parikh Automata", in *39th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2019)*, LIPIcs 150, 2019, pp. 40:1–40:14, doi:[10.4230/LIPIcs.FSTTCS.2019.40](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.40); read in arXiv:1907.09362v1 ([arXiv](https://arxiv.org/abs/1907.09362v1)), whose numbering is used: the introduction (contributions), Section 2 (definition of two-way Parikh automata), Theorems 4.1 and 4.3 in Section 4, and the proof of Theorem 4.1 in the appendix.
