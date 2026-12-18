# A recursively enumerable language not expressible by word equations with length and regular constraints

Over one specific six-letter alphabet, word equations with length and regular constraints do not express every recursively enumerable language.

Let $\Sigma$ be the alphabet of the six distinct letters $a$, $b$, $c$, $d$, `@` and `$`. Some recursively enumerable language $L \subseteq \Sigma^*$, that is, one accepted by a Turing machine, is not expressible in WE + LEN + REG over $\Sigma$: no formula $\psi$ of WE + LEN + REG has a variable $x$ with $\{h(x) : h \text{ an assignment satisfying } \psi\} = L$. The statement concerns this alphabet only.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md)

## Proof depends on

- [Systems of word equations over at least two letters reduce to one equation](../word-equation-algorithms/satisfiability/system-of-word-equations-to-one-equation.md)

## Expansion

The proof adapts the inexpressibility method of Karhumäki, Mignosi and Plandowski, "The expressibility of languages and relations by word equations", *Journal of the ACM* 47(3):483–505, 2000, and compares growth functions. These steps of it have no page yet:

- the normal form of a formula of WE + LEN + REG as a disjunction of clauses, each a single positive word equation together with a quantifier-free Presburger formula in the lengths of the variables and one deterministic finite automaton constraint for each variable, the automata sharing no states, with the same values of the original variables (the source's Lemma 4 and its proof, through its Lemma 3, from Karhumäki, Mignosi and Plandowski). Its conjunction step, turning a conjunction of word equations into one equation, is the page under `## Proof depends on`; its disjunction and negation steps have no page;
- synchronising factorisation schemes (the source's Definition 6) and the source's Lemma 5, a rephrasing of Theorems 16 and 17 of Karhumäki, Mignosi and Plandowski: the bound on the number of anchored factors of a solution, and the replacement of an unanchored factor;
- Claims 1–7 in the proof of the source's Theorem 3, on the growth function of the witness language, the regular languages $L_R$ of admissible replacements, the replacement of unanchored factors under length and regular constraints, and the growth of regular languages along infinitely many lengths (Claim 7, whose proof uses the source's Lemma 2).

A good expansion adds a page for each of these, from the source or from Karhumäki, Mignosi and Plandowski, and lists them under `## Proof depends on`.

## Remarks

The source's claims beyond the statement above. Day, Ganesh, Grewal, Konefal and Manea (Section 1, p. 325): “The inclusion L(WE + LEN + REG) ⊂ RE is relevant to the open problem regarding the decidability status for satisfiability in this logic, which is of importance in the field of string solving. In particular, if the inclusion were not strict, but rather an equality, then satisfiability would necessarily be undecidable.” The same source (Section 3, p. 338): “The existence of examples of recursively enumerable languages which are not expressible is a necessary condition for having a decidable satisfiability problem, and if we wish to settle this open problem we must also settle the existence of such examples.”

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Theorem 3 and its proof (Claims 1–7, growth functions; the proof fixes the alphabet of the letters $a$, $b$, $c$, $d$, `@` and `$`), Lemma 4, Section 2.2 (Lemma 5), and Sections 1 and 3 (the decidability remarks quoted above).
