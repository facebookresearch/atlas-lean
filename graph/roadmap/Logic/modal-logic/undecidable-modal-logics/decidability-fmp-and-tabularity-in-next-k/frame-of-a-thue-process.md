# The frame of the monoid presented by a Thue process

Let $\mathfrak T$ be a Thue process over the alphabet $A = \{w, b\}$, as on [the bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md). For words $u, v \in A^*$ write $u \approx_{\mathfrak T} v$ when the equation $u \approx v$ is derivable in $\mathfrak T$, and let $[u] = \{v \in A^* : v \approx_{\mathfrak T} u\}$. The page assumes that $u \approx v$ is derivable in $\mathfrak T$ exactly when $u$ and $v$ are equal in the monoid presented by $\mathfrak T$, the quotient of $A^*$ by the least congruence containing the equations of $\mathfrak T$ ([semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)); so $[u]$ is the element of that monoid represented by $u$.

The *frame* $\mathfrak{Sgr}(\mathfrak T)$ of $\mathfrak T$ is the [Kripke frame for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md), with $\prec_1 = \triangleleft$ and $\prec_2 = \blacktriangleleft$,

$$
\mathfrak{Sgr}(\mathfrak T) = \big(\{[u] : u \in A^*\},\ \triangleleft,\ \blacktriangleleft\big), \qquad [u] \triangleleft [v] \iff u \cdot w \in [v], \qquad [u] \blacktriangleleft [v] \iff u \cdot b \in [v].
$$

The relations do not depend on the chosen representatives, because $\approx_{\mathfrak T}$ is a congruence. Bimodal formulas are read on it with $\Box = \Box_1$ along $\triangleleft$ and $\blacksquare = \Box_2$ along $\blacktriangleleft$.

## Remarks

The source states: "Now take a Thue–process $\mathfrak T$. Denote by $\mathfrak{Fr}_{SG}(A)/\mathfrak T$ the semigroup presented by $\mathfrak T$. Then this semigroup can be turned into a kripke frame as follows. Let $\vec x \approx_{\mathfrak T} \vec y$ if the equation $\vec x \approx \vec y$ is derivable in $\mathfrak T$. Furthermore, let $[\vec x] := \{\vec y : \vec y \approx_{\mathfrak T} \vec x\}$. Put $[\vec x] \triangleleft [\vec y]$ iff $\vec x \cdot w \in [\vec y]$ (iff $\forall\vec v \in [\vec x] : \vec v \cdot w \in [\vec y]$), and $[\vec x] \blacktriangleleft [\vec y]$ iff $\vec x \cdot b \in [\vec y]$ (iff $\forall\vec v \in [\vec x] : \vec v \cdot b \in [\vec y]$). We denote by $\mathfrak{Sgr}(\mathfrak T)$ the frame $\langle\{[\vec x] | \vec x \in A^*\}, \triangleleft, \blacktriangleleft\rangle$." (Kracht and Wolter, p. 41).

The source states: "A kripke $n$–frame is a pair $\mathfrak f := \langle f, \langle\triangleleft_i | i < n\rangle\rangle$, where $f$ is a set and $\triangleleft_i \subseteq f^2$ a binary relation over $f$ for each $i < n$." (p. 5), and identifies $b$ with $\blacktriangleleft$ and $w$ with $\triangleleft$ (p. 41).

The page adds the assumption on derivability in $\mathfrak T$.

## Depends on

- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)

## Proof depends on

None.

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §3.2, p. 5 (kripke $n$-frames), and §12, p. 41 (the frame $\mathfrak{Sgr}(\mathfrak T)$).
