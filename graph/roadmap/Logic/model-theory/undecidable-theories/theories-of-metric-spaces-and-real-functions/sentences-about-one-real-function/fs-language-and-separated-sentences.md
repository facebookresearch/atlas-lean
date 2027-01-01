# First-order sentences about one real function and separated formulas

For a family $F$ of unary functions from $\mathbb{R}$ to $\mathbb{R}$, or from $I = [0, 1]$ to $I$, the theory $\mathrm{FS}$ considers statements of the form $(\forall f \in F)\,\varphi$, where $\varphi$ is a first-order sentence in a single unary function symbol $f$ and the order and equality comparators, with no arithmetic operations.

**Syntax and semantics of $\mathrm{FS}$.** Let $D$ be either $\mathbb{R}$ or the closed unit interval $I = [0, 1]$, and let $F$ be a family of functions from $D$ to $D$. Formulas of $\mathrm{FS}$ are built from a countably infinite set of variables ranging over $D$, one unary function symbol $f$, the binary comparators $>$, $<$, and $=$, the propositional connectives $\wedge$, $\vee$, and $\neg$, and the quantifiers $\exists$ and $\forall$. A sentence is a formula with no free variables; for a sentence $\varphi$, the statement $(\forall f \in F)\,\varphi$ is true when $\varphi$ holds in $(D, <, >, =, f)$ for every function $f \in F$ (Introduction, p. 316; Section 1.1, p. 317).

**Prenex hierarchy.** A sentence $\varphi$ in prenex normal form is $\Sigma_k$ when its quantifier prefix consists of $k$ alternating blocks of quantifiers starting with $\exists$ followed by a quantifier-free matrix $\varphi_0$, namely

$$
(\exists x_{1,1} \cdots \exists x_{1,m_1})(\forall x_{2,1} \cdots \forall x_{2,m_2}) \cdots (\exists x_{k,1} \cdots \exists x_{k,m_k})\,\varphi_0
$$

for odd $k$, and

$$
(\exists x_{1,1} \cdots \exists x_{1,m_1})(\forall x_{2,1} \cdots \forall x_{2,m_2}) \cdots (\forall x_{k,1} \cdots \forall x_{k,m_k})\,\varphi_0
$$

for even $k$, so that the prefix has $k - 1$ quantifier alternations. A sentence is $\Pi_k$ analogously, with a leading $\forall$ block instead of $\exists$ (Section 1, p. 317).

**Separated formulas.** Let $\varphi_0$ be a quantifier-free formula of $\mathrm{FS}$. Then $\varphi_0$ is *separated* if it satisfies both of the following conditions (Definition 1.8, p. 324):

1. Every term occurring in $\varphi_0$ has either the form $x$ or the form $f(x)$ for a variable $x$ (no composition of $f$ with itself occurs in $\varphi_0$).
2. The variables of $\varphi_0$ admit a partition into two disjoint sets, called the *domain variables* and the *range variables*, such that:
   - every variable of $\varphi_0$ belongs to exactly one of the two sets;
   - whenever a term $f(x)$ occurs in $\varphi_0$, $x$ is a domain variable;
   - whenever an atomic subformula of $\varphi_0$ compares $f(x)$ with a variable $y$ on either side by $>$, $<$ or $=$ (that is, $f(x) > y$, $f(x) < y$, $f(x) = y$, $y > f(x)$, $y < f(x)$, or $y = f(x)$), $y$ is a range variable;
   - whenever $x > y$, $x < y$, or $x = y$ occurs as a subformula of $\varphi_0$, $x$ and $y$ are either both domain variables or both range variables.

A prenex sentence $\varphi$ is *separated* when its quantifier-free matrix is separated (Definition 1.8, p. 324).

**Weak separated sentences.** Call a term of a separated formula a *range term* if it has the form $f(x)$ or is a range variable. A separated sentence of $\mathrm{FS}$ is *weak* if no atomic subformula compares two range terms by $<$ or $>$ in either order (no subformula of the form $u < v$ or $u > v$ where $u$ and $v$ are range terms), so that the ordering relation is not used to compare elements of the range of $f$ (Proposition 1.11, p. 326).

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Introduction, p. 316 ($\mathrm{FS}$ sentences over $\mathbb{R}$ and $I = [0, 1]$); Section 1 and Section 1.1, p. 317 ($\Sigma_k$ and $\Pi_k$ prenex sentences, $\mathrm{FS}$ syntax); Definition 1.8, p. 324 (separated quantifier-free formulas and separated prenex sentences); Proposition 1.11, p. 326 (weak separated sentences). Definition 1.8(b3) (p. 324) prints comparisons with $f(x)$ on the left and Proposition 1.11 (p. 326) prints only $<$ atoms in its list while glossing the condition as not using the ordering relation to compare elements of the range of $f$; this page states both conditions independent of comparator orientation to match the source's glosses.
