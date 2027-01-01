# Easy formulas and their monadic translation

Work with formulas built from atoms $P(x_1, \dots, x_k)$, $k \ge 0$, by implication and universal quantification, with object variables as the only terms, as in the [Mints hierarchy](mints-hierarchy-of-implicational-universal.md). Each formula has a **target**, the relation symbol in its final position: $P(\vec x)$ has target $P$, while $\psi \to \vartheta$ has the target of $\vartheta$ and $\forall x\, \psi$ the target of $\psi$.

Call a formula **easy** if it is atomic, or if its target has arity at most one and the formula has one of two shapes: $\forall x\, \psi$ with $\psi$ easy, or $\psi \to \vartheta$ with both $\psi$ and $\vartheta$ easy.

Let the relation symbols have arity at most two. Take two fresh unary relation symbols $\mathbf 1$ and $\mathbf 2$ and, for each binary relation symbol $P$, a fresh nullary relation symbol $p$, with distinct symbols for distinct $P$. The **monadic translation** $\varphi \mapsto \overline\varphi$ is defined by

$$
\overline{P(x, y)} = \mathbf 1(x) \to \mathbf 2(y) \to p
$$

for binary $P$, by $\overline{P(x)} = P(x)$ and $\overline{P} = P$ for unary and nullary $P$, and by $\overline{\forall x\, \psi} = \forall x\, \overline\psi$ and $\overline{\psi \to \vartheta} = \overline\psi \to \overline\vartheta$. For a set $\Gamma$ of formulas, $\overline\Gamma$ is the set of the translations of its members.

## Depends on

- [Mints hierarchy of implicational-universal formulas](mints-hierarchy-of-implicational-universal.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: the target of a formula in Section 2 (p. 5) and the easy formulas and the translation in Section 4.1 (p. 13) of arXiv:1610.02675v3.
