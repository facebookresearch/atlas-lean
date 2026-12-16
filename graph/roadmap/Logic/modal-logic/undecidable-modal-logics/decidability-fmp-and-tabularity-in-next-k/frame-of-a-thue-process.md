# The frame of the monoid presented by a Thue process

Let $\mathfrak T$ be a Thue process over the alphabet $A = \{w, b\}$, as on [the bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md). For words $u, v \in A^*$ write $u \approx_{\mathfrak T} v$ when the equation $u \approx v$ is derivable in $\mathfrak T$, and let $[u] = \{v \in A^* : v \approx_{\mathfrak T} u\}$. The page assumes that $u \approx v$ is derivable in $\mathfrak T$ exactly when $u$ and $v$ are equal in the monoid presented by $\mathfrak T$, the quotient of $A^*$ by the least congruence containing the equations of $\mathfrak T$ ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)); so $[u]$ is the element of that monoid represented by $u$.

The *frame* $\mathfrak{Sgr}(\mathfrak T)$ of $\mathfrak T$ is the [Kripke frame for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\prec_1 = \triangleleft$ and $\prec_2 = \blacktriangleleft$,

$$
\mathfrak{Sgr}(\mathfrak T) = \big(\{[u] : u \in A^*\},\ \triangleleft,\ \blacktriangleleft\big), \qquad [u] \triangleleft [v] \iff u \cdot w \in [v], \qquad [u] \blacktriangleleft [v] \iff u \cdot b \in [v].
$$

The relations do not depend on the chosen representatives, because $\approx_{\mathfrak T}$ is a congruence. Bimodal formulas are read on it with $\Box = \Box_1$ along $\triangleleft$ and $\blacksquare = \Box_2$ along $\blacktriangleleft$.

## Remarks

The source's claims beyond the statement above. Kracht and Wolter write $\mathfrak{Fr}_{SG}(A)/\mathfrak T$ for the semigroup presented by $\mathfrak T$, and they note that each relation of $\mathfrak{Sgr}(\mathfrak T)$ holds between two classes exactly when it holds for every representative of the first class (§12, p. 41). Their Kripke $n$-frames consist of a set together with one binary relation on it for each $i < n$ (§3.2, p. 5). The page adds the assumption on derivability in $\mathfrak T$.

## Depends on

- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)

## Proof depends on

None.

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §3.2, p. 5 (kripke $n$-frames), and §12, p. 41 (the frame $\mathfrak{Sgr}(\mathfrak T)$).
