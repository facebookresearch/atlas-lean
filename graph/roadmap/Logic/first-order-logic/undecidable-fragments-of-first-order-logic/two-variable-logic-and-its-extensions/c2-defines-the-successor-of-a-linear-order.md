# C² defines the successor relation of a finite linear order

On finite structures in which $<$ is a strict linear order, one sentence of two-variable logic with counting holds exactly when a further binary symbol $s$ is interpreted as the successor relation of $<$.

**Lemma (Charatonik and Witkowski).** Let $<$ and $s$ be distinct binary predicate symbols. For a finite structure $\mathfrak M$ with universe $M$ in which $<^{\mathfrak M}$ is a [strict total order](../../../../Order/ordered-sets/strict-total-orders/strict-total-order.md), the *successor relation* of $<^{\mathfrak M}$ is the set of pairs $(a, b) \in M \times M$ with $a <^{\mathfrak M} b$ such that no $c \in M$ satisfies $a <^{\mathfrak M} c$ and $c <^{\mathfrak M} b$. Let $\varphi_s$ be the [C²](two-variable-logic-and-its-counting-extension.md) sentence $\psi_1 \wedge \psi_2 \wedge \psi_3$, where

$$
\psi_1 = \forall x\, \forall y\, \bigl(s(x, y) \to x < y\bigr),
$$

$$
\psi_2 = \forall x\, \Bigl(\bigl(\forall y\, (y < x \vee y = x)\bigr) \vee \exists^{=1} y\, s(x, y)\Bigr),
$$

$$
\psi_3 = \forall y\, \Bigl(\bigl(\forall x\, (y < x \vee y = x)\bigr) \vee \exists^{=1} x\, s(x, y)\Bigr).
$$

So $\psi_1$ says that $s$ is contained in $<$, $\psi_2$ that every element other than the greatest one has exactly one $s$-successor, and $\psi_3$ that every element other than the least one has exactly one $s$-predecessor. The sentence $\varphi_s$ uses no unary symbol and, besides $<$, the single binary symbol $s$, so it is a sentence of $\mathrm{C}^2(*, 1, \{<\})$. Then for every finite structure $\mathfrak M$ that interprets $<$ as a strict total order, and $s$ and any further symbols arbitrarily, $\mathfrak M \models \varphi_s$ if and only if $s^{\mathfrak M}$ is the successor relation of $<^{\mathfrak M}$.

## Remarks

The source states: "**Lemma 3.1.** There exists a formula $\varphi_s$ of $\mathrm{C}^2(*, 1, \{<\})$ such that for every finite structure $\mathcal M$, we have $\mathcal M \models \varphi_s$ if and only if $s^{\mathcal M}$ is the induced successor relation of $<^{\mathcal M}$." (p. 3), and its proof begins "Define $\varphi_s$ as conjunction of the following three formulas." (p. 3), followed by the formulas (3.1), (3.2) and (3.3) that the page writes as $\psi_1$, $\psi_2$ and $\psi_3$. Its structures interpret $<$ as a linear order in the strict sense: "for a linear order $\leq$ we write $a < b$ iff $a \leq b$ and $a \neq b$. In the rest of the paper by a linear order we mean the relation $<$ rather than $\leq$." (p. 3). The page states the lemma for the sentence that the proof defines, and spells out the successor relation, which the source describes as "$+1(x, y)$ means that $y$ is a successor of $x$ in this order" (p. 3).

The source glosses the formulas as follows: "Conjuncts (3.2) and (3.3) state that every non-least (respectively, non-greatest) element w.r.t. $<^{\mathcal M}$ has precisely one $s$-successor (respectively, $s$-predecessor)." (p. 3). The page's gloss follows the formulas (3.2) and (3.3) themselves, in which the element without an $s$-successor is the greatest one and the element without an $s$-predecessor is the least one.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Strict total order](../../../../Order/ordered-sets/strict-total-orders/strict-total-order.md)

## Proof depends on

None.

## Sources

- W. Charatonik and P. Witkowski, "Two-variable logic with counting and a linear order", *Logical Methods in Computer Science* 12(2:8), 2016, pp. 1–31, doi:[10.2168/LMCS-12(2:8)2016](https://doi.org/10.2168/LMCS-12(2:8)2016); read in the journal's PDF, which is the file of [arXiv:1604.06038v2](https://arxiv.org/abs/1604.06038v2) and carries the journal's page numbers: Section 2, p. 3 (the logics $\mathrm{C}^2(\#_u, \#_b, I)$ and the strict reading of linear orders), and Lemma 3.1 with its proof, pp. 3–4.
