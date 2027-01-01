# Existence and uniqueness of the algebraic localization of a graded module

Let $A_*$ be a $\mathbb Z$-graded ring, $N_*$ a graded left $A_*$-module and $X$ a set of homogeneous elements of $A_*$ that are *graded central*: $xa=(-1)^{|x||a|}ax$ for every $x\in X$ and every homogeneous $a\in A_*$, where $|\cdot|$ is the degree. Define $X$-local graded modules and algebraic localizations of $N_*$ at $X$ as on the page on the [algebraic localization of a graded module](graded-module-localization.md), with $A_*$ in place of $R_*$. Let $y_1,y_2,\ldots$ be finite products of elements of $X$ such that $y_i$ divides $y_{i+1}$ and every finite product of elements of $X$ divides some $y_i$, where $s$ divides $w$ if $w=st$ for a finite product $t$ of elements of $X$, the empty product $1$ allowed. Put $q_0=0$ and $q_i=q_{i-1}+|y_i|$. Here the degree of a nonzero homogeneous element is unique; for a product that is $0$, which lies in every degree, any integer may be taken as $|y_i|$.

1. For a finite product $s$ of elements of $X$, of degree $|s|$, the components $\rho_s(n)=(-1)^{k|s|}sn$ for $n\in N_k$, $k\in\mathbb Z$, form a map $\rho_s\colon N_*\to N_*$ of the whole graded module that raises degrees by $|s|$ and commutes with the action of $A_*$: $\rho_s(an)=a\,\rho_s(n)$ for homogeneous $a\in A_*$ and $n\in N_*$. Equivalently it is a degree-zero module map from $N_*$ to $N_*$ shifted by $|s|$. A single component $N_k\to N_{k+|s|}$ is not a module map by itself, as only the scalars of degree $0$ preserve each degree. Moreover $\rho_s\rho_t=\rho_{ts}$ when $|ts|=|t|+|s|$, which holds whenever $ts\ne0$.
2. Let $L_k$ be the colimit of the abelian groups $N_{k+q_0}\to N_{k+q_1}\to N_{k+q_2}\to\cdots$ with the maps $\rho_{y_1},\rho_{y_2},\ldots$, write $[m,i]$ for the class of $m\in N_{k+q_i}$, and let $a[m,i]=[am,i]$ and $\ell(n)=[n,0]$. Then $L_*$ is a graded $A_*$-module and $\ell\colon N_*\to L_*$ is an algebraic localization of $N_*$ at $X$.
3. Any two algebraic localizations $\ell\colon N_*\to L_*$ and $\ell'\colon N_*\to L'_*$ of $N_*$ at $X$ are related by exactly one graded module map $h\colon L_*\to L'_*$ with $h\ell=\ell'$, and $h$ is an isomorphism.

If some finite product of elements of $X$ is $0$, then every $X$-local graded module is $0$, and so is $L_*$. So, for a set $X$ whose finite products have a countably cofinal system $y_1,y_2,\ldots$ as above, the target $N_*[X^{-1}]$ of the algebraic localization exists and is determined up to a unique isomorphism under $N_*$.

## Depends on

- [Algebraic localization of a graded module](graded-module-localization.md)
- [Scalar multiplication with graded values](../../../../Algebra/graded-structures/scalar-multiplication-with-graded-values/statement.md)

## Proof depends on

- [Stage representatives for filtered colimits of modules](../../../../RingTheory/valuation-rings/henselization-of-a-ring-along-an-ideal/filtered-colimit-of-modules.md), with the ring $\mathbb Z$ and the sequence of stages, for the classes $[m,i]$, their equality at a common stage and the maps out of the colimit

## Expansion

- Source check: compare with the algebraic meaning of $(\pi_*M)[X^{-1}]$ at the places of the source below. The application to $R_*=\pi_*R$ uses that the classes of $X$ are graded central in $R_*$, which holds as the homotopy ring of a commutative $S$-algebra is graded commutative; this fact has no page yet.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, *Rings, Modules, and Algebras in Stable Homotopy Theory*, Mathematical Surveys and Monographs 47, American Mathematical Society, 1997, V, (1.14) and the preceding sentence, p. 94, for the notation $(\pi_*M)[X^{-1}]$, as background. The statement in this form and its proof are derived here.
