# Lieb–Yngvason axiomatic entropy theorem

An adiabatic-accessibility preorder on a thermodynamic state space and its scaled products, restricted to comparisons of equal total scale, obeys six order axioms plus the comparison hypothesis exactly when an additive, extensive entropy encodes it; that entropy is unique up to $S\mapsto aS+B$ with $a>0$.

Let $\Gamma$ be a nonempty set (the state space of one system). For $t>0$ let $\Gamma^{(t)}$ be a copy of $\Gamma$ whose elements are written $tX$ ($X\in\Gamma$), with $\Gamma^{(1)}=\Gamma$, and let the *multiple scaled copies* of $\Gamma$ be the finite products $\Gamma^{(t_1)}\times\dots\times\Gamma^{(t_N)}$, identified with each other up to reordering of factors and with the conventions $s(tX)=(st)X$ and $\Gamma^{(0)}\times\Gamma^{(t)}=\Gamma^{(t)}$. Let $\prec$ be a relation on the union of all multiple scaled copies, read "is adiabatically accessible to", and write $X\sim Y$ for $X\prec Y\wedge Y\prec X$ and $X\prec\prec Y$ for $X\prec Y\wedge\neg(Y\prec X)$. The axioms are, for all states in the relevant spaces:

- (A1) reflexivity: $X\sim X$;
- (A2) transitivity: $X\prec Y$ and $Y\prec Z$ imply $X\prec Z$;
- (A3) consistency: $X\prec X'$ and $Y\prec Y'$ imply $(X,Y)\prec(X',Y')$;
- (A4) scaling invariance: $X\prec Y$ implies $tX\prec tY$ for every $t>0$;
- (A5) splitting and recombination: $X\sim((1-\lambda)X,\lambda X)$ for $0<\lambda<1$;
- (A6) stability: if $(X,\varepsilon Z_0)\prec(Y,\varepsilon Z_1)$ for some states $Z_0,Z_1$ and a sequence $\varepsilon\to0^+$, then $X\prec Y$.

The *comparison hypothesis* (CH) holds for a space if any two of its states $X,Y$ are comparable ($X\prec Y$ or $Y\prec X$).

*Theorem.* Suppose $\prec$ satisfies (A1)–(A6), CH holds on every multiple scaled copy of $\Gamma$, and there are $X_0,X_1\in\Gamma$ with $X_0\prec\prec X_1$. Then there is a function $S:\Gamma\to\mathbb{R}$ such that, whenever $t_1+\dots+t_N=t'_1+\dots+t'_M$ with all $t_i,t'_j>0$,

$$(t_1X_1,\dots,t_NX_N)\prec(t'_1Y_1,\dots,t'_MY_M)\iff\sum_{i=1}^Nt_iS(X_i)\le\sum_{j=1}^Mt'_jS(Y_j).$$

In particular $S$ is monotone ($X\prec Y\iff S(X)\le S(Y)$ on $\Gamma$), additive and extensive when extended by $S(tX)=tS(X)$ and $S(X,Y)=S(X)+S(Y)$. A function $S'$ has the same property iff $S'=aS+B$ with constants $a>0$, $B\in\mathbb{R}$. One such $S$ is

$$S(X)=\sup\{\lambda\in\mathbb{R}:((1-\lambda)X_0,\lambda X_1)\prec X\},$$

where for $\lambda<0$ or $\lambda>1$ the pair is read with the negative coefficient moved to the other side of $\prec$. Conversely, the existence of such an $S$ implies (A1)–(A6) and CH for comparisons between products of equal total scale. Without a pair $X_0\prec\prec X_1$, all states of the same total scale are equivalent and every constant function represents $\prec$.

## Context

Research-level foundations of thermodynamics. The theorem isolates the order-theoretic content of the second law. For simple systems Lieb and Yngvason derive CH from further axioms: the simple-system axioms (convex combination, irreversibility and regularity of forward sectors) give CH on a single system, and the thermal-equilibrium axioms are used in addition to obtain CH on its scaled products, and calibrate the constants $a,B$ across different systems by additional axioms on mixing and reactions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Normalize $S(X_0)=0$, $S(X_1)=1$. Using (A5) and (A4) one shows the map $\lambda\mapsto((1-\lambda)X_0,\lambda X_1)$ is strictly increasing for $\prec$ (from $X_0\prec\prec X_1$ and (A3), (A6)), CH makes every $X$ comparable with each such reference state, and (A6) shows the supremum is attained, so $X\sim((1-S(X))X_0,S(X)X_1)$. Additivity follows by replacing each $t_iX_i$ by its reference decomposition using (A3)–(A5) and cancelling equal amounts of $X_0,X_1$ with the cancellation law (derived from (A6)); uniqueness follows because any representing $S'$ must satisfy $S'(X)=(1-S(X))S'(X_0)+S(X)S'(X_1)$. A good expansion adds planned pages for a formal model of scaled products and their identifications, the cancellation law, and the reference-state lemma.

## Sources

- E. H. Lieb and J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Physics Reports 310 (1999), no. 1, 1–96, doi:10.1016/s0370-1573(98)00082-9.
