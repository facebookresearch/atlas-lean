# Closed branches in TBI

**Definition (Galmiche, Méry and Pym, Definition 3.8, §3.4, p. 17).** A branch of a BI resource tableau closes when its signed formulas conflict, either directly or by way of its resource constraints. The following four tests specify closure.

Write $\mathsf T\phi:x$ and $\mathsf F\phi:x$ for the two signs of a BI formula $\phi$ at label $x$. Labels are built from the unit $1$ and constants by an associative, commutative product, written by juxtaposition, with $1x=x$. The unit and individual constants are the atomic labels. A label $z$ is a sublabel of $y$ if $y=wz$ for some label $w$. A label constraint is an inequality $x\le y$ between labels (§3.1, Definitions 3.1–3.3, pp. 12–13).

Let $A$ collect the branch assertions together with reflexive entries $x\le x$ that record label availability. For an atomic label the entry is implicit (§3.2, p. 13). For a compound label it is introduced when the label first occurs in a signed formula on the branch: Figure 3 (§3.3, p. 15, Step 4) shows the compound label $c_4c_6$ entering the dependency graph as soon as it labels a formula, before the next displayed assertion.

For a set $C$ of constraints, let $D(C)$ be the set of sublabels of either side of its constraints. The assertion closure $\overline A$ is the least set $C$ containing $A$ such that:

- $x\in D(C)$ implies $(x\le x)\in C$;
- $(x\le y)\in C$ and $(y\le z)\in C$ imply $(x\le z)\in C$;
- $(x\le y)\in C$ and $yz\in D(C)$ imply $(xz\le yz)\in C$.

A label $x$ is inconsistent on the branch if $(y\le x)\in\overline A$ for some $y$ with a sublabel $z$ at which the branch contains $\mathsf T\bot:z$. Here $\bot$ is additive falsity. Write $\top$ for additive truth and $I$ for the multiplicative unit formula, distinct from the label $1$.

The branch is closed exactly when at least one of these conditions holds:

1. It contains $\mathsf T\phi:x$ and $\mathsf F\phi:y$ with $(x\le y)\in\overline A$.
2. It contains $\mathsf F I:x$ with $(1\le x)\in\overline A$.
3. It contains $\mathsf F\top:x$.
4. It contains $\mathsf F\phi:x$ with $x$ inconsistent on the branch.

A branch that fails all four tests is open. A tableau is closed when every branch is closed.

## Depends on

- [Formulas and bunches of BI](formulas-and-bunches-of-bi.md)

## Sources

- D. Galmiche, D. Méry and D. Pym, “The semantics of BI and resource tableaux”, *Mathematical Structures in Computer Science* 15(6) (2005), 1033–1088, <https://doi.org/10.1017/S0960129505004858>; [author copy](https://www.cantab.net/users/david.pym/sem-res-tab.pdf), §3.1, Definitions 3.1–3.3 (pp. 12–13); §3.2, Definition 3.4 and implicit reflexive assertions (p. 13); §3.3, Figure 3, Step 4 and the branch domain (p. 15); §3.4, Definitions 3.7–3.8 (p. 17).
