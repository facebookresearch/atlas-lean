# A regular language not expressible by word equations with length constraints

Over sufficiently large finite alphabets, length constraints do not let word equations express the regular language of words over two letters followed by a third letter.

There is a constant $N$ such that the following holds for every finite alphabet $\Sigma$ with more than $N$ letters, that is, every "sufficiently large" finite alphabet. Let $a, b, c$ be three distinct letters of $\Sigma$. The language

$$\{vc : v \in \{a, b\}^*\}$$

is not expressible in WE + LEN over $\Sigma$: there is no formula $\psi$ of WE + LEN with a variable $x$ such that $\{h(x) : h \text{ an assignment satisfying } \psi\} = \{vc : v \in \{a, b\}^*\}$.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)

## Proof depends on

- [Systems of word equations over at least two letters reduce to one equation](../word-equation-algorithms/satisfiability/system-of-word-equations-to-one-equation.md)

## Expansion

The proof adapts the inexpressibility method of Karhumäki, Mignosi and Plandowski, "The expressibility of languages and relations by word equations", *Journal of the ACM* 47(3):483–505, 2000. These steps of it have no page yet:

- the normal form of a formula of WE + LEN as a disjunction of clauses, each a single positive word equation together with a quantifier-free Presburger formula in the lengths of the variables, with the same values of the original variables (the source's Lemma 4 and its proof, through its Lemma 3, from Karhumäki, Mignosi and Plandowski). Its conjunction step, turning a conjunction of word equations into one equation, is the page under `## Proof depends on`; its disjunction and negation steps have no page;
- synchronising factorisation schemes (the source's Definition 6) and the source's Lemma 5, a rephrasing of Theorems 16 and 17 of Karhumäki, Mignosi and Plandowski: the bound on the number of anchored factors of a solution, and the replacement of an unanchored factor.

A good expansion adds a page for each of these, from the source or from Karhumäki, Mignosi and Plandowski, and lists them under `## Proof depends on`.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Remark 1 (a sufficiently large alphabet), Lemma 6 and its proof, and Section 2.2 (synchronising factorisation schemes and Lemma 5, which the proof uses, adapted from Karhumäki, Mignosi and Plandowski).
