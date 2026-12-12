# Recursively enumerable languages are exactly those expressible with visibly pushdown constraints

Let $\Sigma_0$ be a finite alphabet. A language $L \subseteq \Sigma_0^*$ is recursively enumerable if and only if it is expressible by word equations with visibly pushdown constraints: there are a finite alphabet $\Sigma \supseteq \Sigma_0$, a formula $\varphi$ over words in $\Sigma^*$, and a distinguished variable $x$ such that

$$
L = \{h(x) : h \text{ is a satisfying assignment of } \varphi\}.
$$

A WE + VPL formula is built from word equations and atoms $x \in K$ using the Boolean connectives $\land$, $\lor$ and $\lnot$, where $K$ is a visibly pushdown language. All the visibly pushdown languages in one formula use the same pushdown alphabet on $\Sigma$. Assignments may send variables to the empty word. The alphabet extension and its pushdown partition may depend on $L$; the statement does not assert one fixed partition for all recursively enumerable languages.

## Depends on

- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Visibly pushdown automata and visibly pushdown languages](../../context-free-languages/visibly-pushdown-languages/visibly-pushdown-automata.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Definition 8 (the formula syntax and fixed pushdown partition) and Theorem 5 (the equality between the expressible languages and the recursively enumerable languages, and the construction over an extended alphabet).
