# Recursively enumerable languages are exactly those expressible with visibly pushdown constraints

Let $\Sigma_0$ be a finite alphabet. A language $L \subseteq \Sigma_0^*$ is recursively enumerable if and only if it is expressible by word equations with visibly pushdown constraints: there are a finite alphabet $\Sigma \supseteq \Sigma_0$, a formula $\varphi$ over words in $\Sigma^*$, and a distinguished variable $x$ such that

$$
L = \{h(x) : h \text{ is a satisfying assignment of } \varphi\}.
$$

A WE + VPL formula is built from word equations and atoms $x \in K$ using the Boolean connectives $\land$, $\lor$ and $\lnot$, where $K$ is a visibly pushdown language. All the visibly pushdown languages in one formula use the same pushdown alphabet on $\Sigma$. Assignments may send variables to the empty word. The alphabet extension and its pushdown partition may depend on $L$; the statement does not assert one fixed partition for all recursively enumerable languages. Moreover, $\varphi$ can be taken to be a conjunction of word equations and atoms $x \in K$.

## Depends on

- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Visibly pushdown automata and visibly pushdown languages](../../context-free-languages/visibly-pushdown-languages/visibly-pushdown-automata.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Proof depends on

- [Single-tape recognizable predicates are exactly the r.e. predicates](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-recognizable-iff-re-pred.md)
- [Every regular language is visibly pushdown for every partition](../../context-free-languages/visibly-pushdown-languages/is-visibly-pushdown-of-is-regular.md)

## Expansion

Normalize a one-tape deterministic Turing machine recognizing $L$ so that it has a left-end marker, one accepting state, and a fixed final head position. Encode an accepting computation as equal-length configurations in a palindromic arrangement. The source constructs a visibly pushdown automaton $E$ that checks adjacent configurations, uses the offset-copy language $L_2$ to carry the result of one checked step into the next, and combines these constraints with word equations in $\varphi$ so that the distinguished variable is exactly the input word. The Turing-machine normal form and the $E$/$L_2$/$\varphi$ construction are internal to the source.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Section 2.3 (pushdown alphabets, visibly pushdown automata and the common partition), Definition 5 (expressibility), Definition 8 (WE + VPL syntax), Theorem 5 (the equality between the expressible languages and the recursively enumerable languages, including the displayed formula in its proof on p. 354), and Remark 6 (the conjunctive form, p. 355).
