# Translation of three-variable many-sorted formulas into LFD

Let $(V, \mathit{Pred}, \mathit{ar})$ be a vocabulary of the [logic of functional dependence](../logic-of-functional-dependence.md) and let $x$, $y$, $z$ be distinct variables in $V$; write $W = \{x, y, z\}$. For a finite set $X \subseteq V$ and an LFD formula $\varphi$, write $\mathbb{E}_X\varphi$ for $\neg\mathbb{D}_X\neg\varphi$, which is true at an admissible assignment $s$ if and only if $\varphi$ is true at some admissible assignment $t$ with $s =_X t$. The translation $\tau$ sends each [three-variable formula](three-variable-many-sorted-first-order-logic.md) over $(\mathit{Pred}, \mathit{ar})$ to an LFD formula over $(V, \mathit{Pred}, \mathit{ar})$, by recursion:

$$
\tau(P\mathbf{u}) = P\mathbf{u}, \qquad \tau(\neg\varphi) = \neg\tau(\varphi), \qquad \tau(\varphi \wedge \psi) = \tau(\varphi) \wedge \tau(\psi), \qquad \tau(\exists u\,\varphi) = \mathbb{E}_{W \setminus \{u\}}\tau(\varphi).
$$

## Remarks

The source writes: "Formulas $\varphi$ of the latter language with variables $x, y, z$ can be translated into formulas $\tau(\varphi)$ of LFD as indicated at several places earlier on, replacing first-order quantifiers $\exists u\psi$ by existential LFD modalities $\mathbb{E}_{\{x,y,z\}-\{u\}}\tau(\psi)$." (p. 982), and, of the same reduction for the Stepwise axiom, "In particular, one just replaces first-order quantifiers $\exists u$ by their obvious LFD-counterparts $\mathbb{E}_{\{x,y,z\}-\{u\}}$." (p. 976). It defines "$\mathbb{E}_X\varphi := \neg\mathbb{D}_X\neg\varphi$", with "$s \models \mathbb{E}_X\varphi$ iff $t \models \varphi$ for some $t \in A$ with $s =_X t$" (p. 954). The page adds the clauses for atoms, negation and conjunction, which the source leaves to "as indicated at several places earlier on".

## Depends on

- [The three-variable fragment of many-sorted first-order logic](three-variable-many-sorted-first-order-logic.md)
- [Logic of functional dependence](../logic-of-functional-dependence.md)

## Proof depends on

None.

## Sources

- A. Baltag and J. van Benthem, "A simple logic of functional dependence", *Journal of Philosophical Logic* 50(5):939–1005, 2021, [doi:10.1007/s10992-020-09588-z](https://doi.org/10.1007/s10992-020-09588-z); read in the publisher's open-access copy, with its page numbers: Section 3.1, p. 954 (abbreviation (b) and its truth condition), Section 5.3, p. 976 (the proof of Fact 5.16), and Section 6.3, p. 982 (the proof of Theorem 6.10).
