# The two-sorted language $\forall^{\pi}_{0,2}$ of sets and maps with restricted quantifiers

The language $\forall^{\pi}_{0,2}$ has the set variables $\mathit{SVars}$ and map variables $\mathit{MVars}$ of [pair-aware interpretations](pair-aware-interpretation.md), a binary pairing operator $[\cdot, \cdot]$, the predicate symbols $\in$ and $=$, the connectives $\neg$, $\wedge$, $\vee$, $\to$, $\leftrightarrow$, and restricted quantifiers of the forms $(\forall x \in y)$, $(\forall [x, y] \in f)$, $(\exists x \in y)$ and $(\exists [x, y] \in f)$.

The atomic formulas of $\forall^{\pi}_{0,2}$ are

$$
x \in y, \qquad x = y, \qquad [x, y] \in f, \qquad f = g,
$$

with $x, y$ set variables and $f, g$ map variables. Quantifier-free formulas are the propositional combinations of atomic formulas. Prenex formulas are the expressions

$$
(\forall x_1 \in z_1) \cdots (\forall x_h \in z_h)(\forall [x_{h+1}, y_{h+1}] \in f_{h+1}) \cdots (\forall [x_n, y_n] \in f_n)\, \delta \qquad (3)
$$

$$
(\exists x_1 \in z_1) \cdots (\exists x_h \in z_h)(\exists [x_{h+1}, y_{h+1}] \in f_{h+1}) \cdots (\exists [x_n, y_n] \in f_n)\, \delta \qquad (4)
$$

with $0 \le h \le n$, set variables $x_i, y_i, z_i$, map variables $f_j$ and a quantifier-free formula $\delta$; for $n = 0$ the prefix is empty, so quantifier-free formulas are prenex. The variables $z_1, \ldots, z_h$ are the *domain variables* of (3) and (4). A prenex formula is *simple* if no quantified variable, none of $x_1, \ldots, x_n, y_{h+1}, \ldots, y_n$, is also a domain variable. The formulas of $\forall^{\pi}_{0,2}$ are the Boolean combinations of simple prenex formulas.

A pair-aware interpretation $I = (M^I, \pi^I)$ gives each formula $\varphi$ a truth value $I\varphi \in \{\mathbf{true}, \mathbf{false}\}$. Quantifier-free formulas are evaluated by the rules of propositional logic, where $x \in y$ is true if $I x \in I y$, $x = y$ if $I x = I y$, $[x, y] \in f$ if $\pi^I(I x, I y) \in I f$, and $f = g$ if $I f = I g$. A simple prenex formula is evaluated recursively along its prefix, where $\varphi$ below is the rest of the prefix followed by $\delta$:

- $I(\forall x \in z)\varphi = \mathbf{true}$ if and only if $J\varphi = \mathbf{true}$ for every $\{x\}$-variant $J$ of $I$ with $J x \in J z$;
- $I(\forall [x, y] \in f)\varphi = \mathbf{true}$ if and only if $J\varphi = \mathbf{true}$ for every $\{x, y\}$-variant $J$ of $I$ with $J[x, y] \in J f$;
- $I(\exists x \in z)\varphi = \mathbf{true}$ if and only if $I(\forall x \in z)\neg\varphi = \mathbf{false}$;
- $I(\exists [x, y] \in f)\varphi = \mathbf{true}$ if and only if $I(\forall [x, y] \in f)\neg\varphi = \mathbf{false}$.

Boolean combinations of simple prenex formulas are evaluated by the rules of propositional logic. The interpretation $I$ is a *model* of $\varphi$, written $I \models \varphi$, if $I\varphi = \mathbf{true}$. A formula is *satisfiable* if it has a model, and two formulas are *equisatisfiable* if either both or neither are satisfiable.

## Remarks

The source defines: "The language $\forall^{\pi}_{0,2}$ consists of the denumerable infinity of variables $\mathit{Vars} = \mathit{SVars} \cup \mathit{MVars}$, the binary pairing operator $[\cdot, \cdot]$, the predicate symbols $\in, =$, the Boolean connectives of propositional logic $\neg, \wedge, \vee, \to, \leftrightarrow$, parentheses, and restricted quantifiers of the forms $(\forall x \in y)$, $(\forall [x, y] \in f)$, $(\exists x \in y)$, and $(\exists [x, y] \in f)$. [...] where $x_i, y_i, z_i \in \mathit{SVars}$, $f_j \in \mathit{MVars}$, and $\delta$ is a quantifier-free $\forall^{\pi}_{0,2}$-formula. We will refer to the variables $z_1, \ldots, z_h$ as the domain variables of the formulae (3) and (4). Notice that quantifier-free $\forall^{\pi}_{0,2}$-formulae can also be regarded as prenex $\forall^{\pi}_{0,2}$-formulae with an empty quantifier prefix. A prenex $\forall^{\pi}_{0,2}$-formula is said to be simple if nesting among quantified variables is not allowed, i.e., if no quantified variable can occur also as a domain variable. Finally, $\forall^{\pi}_{0,2}$-formulae are Boolean combinations of simple-prenex $\forall^{\pi}_{0,2}$-formulae." (p. 227), and: "If an interpretation $I$ evaluates a $\forall^{\pi}_{0,2}$-formula to $\mathbf{true}$ we say that $I$ is a model for $\varphi$ (and write $I \models \varphi$). A $\forall^{\pi}_{0,2}$-formula $\varphi$ is said to be satisfiable if and only if it admits a model. [...] Two $\forall^{\pi}_{0,2}$-formulae $\varphi$ and $\varphi'$ are said to be equisatisfiable provided that $\varphi$ is satisfiable if and only if so is $\varphi'$." (p. 228). The page writes the source's "propositional combinations" of atomic formulas and the source's evaluation of atomic formulas "according to the standard meaning of the predicates $\in$ and $=$ in set theory" (p. 228) clause by clause, and adds the bounds $0 \le h \le n$, which the source leaves implicit in (3) and (4).

## Depends on

- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

None.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §3, pp. 227–228.
