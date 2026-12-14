# Muller–Schupp theorem on context-free groups

A finitely generated group has a context-free word problem exactly when it has a free subgroup of finite index.

**Theorem (Muller and Schupp, 1983; with Dunwoody, 1985).** All groups are finitely generated; for a finite generating set $X$ of $G$ with $\pi : (X \cup X^{-1})^{\ast} \to G$ the evaluation map, the *word problem* of $G$ is $W(G, X) = \{w : \pi(w) = 1\}$. For a finitely generated group $G$ the following are equivalent: (i) $W(G, X)$ is a context-free language for some finite generating set $X$; (ii) $W(G, X)$ is context-free for every finite generating set $X$; (iii) $G$ is virtually free, that is, $G$ has a free subgroup of finite index.

## Expansion

*Independence of the generating set.* If $Y$ is another finite generating set, writing each $y \in Y$ as a word over $X \cup X^{-1}$ gives a homomorphism $\phi : (Y \cup Y^{-1})^{\ast} \to (X \cup X^{-1})^{\ast}$ with $W(G, Y) = \phi^{-1}(W(G, X))$, and context-free languages are closed under inverse homomorphisms; so (i) and (ii) are equivalent.

*(iii) implies (ii).* If $F \le G$ is free of finite index, a pushdown automaton keeps in its finite control a coset representative of $F$ and on its stack the freely reduced word of the current element of $F$ in a free basis, using a Schreier transversal to rewrite each generator step; it accepts when the stack is empty and the coset is $F$.

*(i) implies (iii).* Muller and Schupp first show that a group with context-free word problem is finitely presented, and that its Cayley graph has the property that closed paths can be triangulated with uniformly bounded diagonals, from which they deduce: if $G$ is infinite, its Cayley graph has more than one end. By Stallings' theorem, a finitely generated group with more than one end splits as an amalgamated free product or HNN extension over a finite subgroup. The factors (vertex groups) of the splitting are finitely generated and have context-free word problems again, since the word problem of a finitely generated subgroup is the preimage of $W(G, X)$ under the homomorphism sending its generators to words over $X \cup X^{-1}$. Iterating, one decomposes $G$ as the fundamental group of a graph of groups with finite edge groups; the iteration terminates because finitely presented groups are accessible (Dunwoody), and Muller and Schupp proved the theorem assuming accessibility. The final graph has finitely many vertices, all of whose vertex groups are finite (an infinite one would split further), and the fundamental group of a finite graph of finite groups is virtually free (Karrass, Pietrowski and Solitar).

Key unstated prerequisites needed before this node is ready for formalization:

- Closure of context-free languages under inverse homomorphisms, and word problems of finitely generated subgroups as inverse homomorphic images
- Finite presentability of groups with context-free word problem, and the fact that infinite such groups have more than one end
- Stallings' ends theorem: a finitely generated group with more than one end splits over a finite subgroup
- Dunwoody's accessibility of finitely presented groups, ensuring the iterated splitting terminates
- Fundamental groups of finite graphs of finite groups are virtually free; pushdown automata simulating free reduction with a finite coset component

## Depends on

- [Context-free languages are exactly the languages of finite pushdown automata](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)

## Proof depends on

- [Context-free languages are exactly the languages of finite pushdown automata](../../context-free-grammars-and-parsing/pushdown-automata-and-context-free-grammars/is-context-free-iff-exists-pda-accepts.md)

## Sources

- D. E. Muller and P. E. Schupp, "Groups, the theory of ends, and context-free languages", *Journal of Computer and System Sciences* 26 (1983), 295–310, [https://doi.org/10.1016/0022-0000(83)90003-X](https://doi.org/10.1016/0022-0000(83)90003-X) (main theorem).
- M. J. Dunwoody, "The accessibility of finitely presented groups", *Inventiones Mathematicae* 81 (1985), 449–457, [https://doi.org/10.1007/BF01388581](https://doi.org/10.1007/BF01388581) (accessibility, completing the proof).
