# Recursively enumerable languages are exactly those expressible with visibly pushdown constraints

Let $\Sigma_0$ be a finite alphabet. A language $L \subseteq \Sigma_0^*$ is recursively enumerable if and only if it is expressible by word equations with visibly pushdown constraints: there are a finite alphabet $\Sigma \supseteq \Sigma_0$, a formula $\varphi$ over words in $\Sigma^*$, and a distinguished variable $x$ such that

$$
L = \{h(x) : h \text{ is a satisfying assignment of } \varphi\}.
$$

Here $\varphi$ may be taken to be a finite conjunction of word equations and membership constraints $T \in K$, where $T$ is a concatenation of variables and constants and every $K$ is a visibly pushdown language over one common pushdown alphabet on $\Sigma$. Assignments may send variables to the empty word. The alphabet extension and its pushdown partition may depend on $L$; the statement does not assert one fixed partition for all recursively enumerable languages.

## Depends on

- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Visibly pushdown automata and visibly pushdown languages](../../context-free-languages/visibly-pushdown-languages/visibly-pushdown-automata.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Definition 8 (the fixed pushdown partition for a formula), Theorem 5 (the equality between the expressible languages and the recursively enumerable languages, and the construction over an extended alphabet) and Remark 6 (the conjunction-only form using atoms $T \in K$).
