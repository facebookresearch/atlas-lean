# Dutch book theorem: coherent betting quotients are probabilities

A system of betting quotients on finitely many events admits no sure-loss combination of bets exactly when it is a finitely additive probability; it admits no weak sure loss exactly when that probability is moreover regular.

**Theorem (de Finetti; Kemeny; Shimony).** Let $\Omega$ be a nonempty set, $\mathcal{A}$ a finite algebra of subsets of $\Omega$, and $q:\mathcal{A}\to\mathbb{R}$ a function of betting quotients. A bet of stake $s\in\mathbb{R}$ on $A\in\mathcal{A}$ pays $s\,(\mathbf{1}_A(\omega)-q(A))$ in state $\omega$. For a finite book $(s_i,A_i)_{i\le m}$ write

$$
G(\omega)=\sum_{i=1}^{m}s_i\bigl(\mathbf{1}_{A_i}(\omega)-q(A_i)\bigr),\qquad \omega\in\Omega .
$$

1. (Coherence) There is no book with $\sup_{\omega}G(\omega)<0$ if and only if $q$ is a finitely additive probability on $\mathcal{A}$: $q\ge0$, $q(\Omega)=1$ and $q(A\cup B)=q(A)+q(B)$ for disjoint $A,B\in\mathcal{A}$.
2. (Strict coherence) There is no book with $G\le0$ everywhere and $G(\omega)<0$ for some $\omega$ if and only if $q$ is a finitely additive probability with $q(A)>0$ for every nonempty $A\in\mathcal{A}$.

Because $\mathcal{A}$ is finite, $\Omega$ splits into finitely many atoms and both parts reduce to a separating-hyperplane (Farkas) argument in the finite-dimensional space of payoff vectors. The bettor may take either side of each bet, so stakes of both signs are allowed.

## Expansion

Define books, their payoff vectors over the atoms of $\mathcal{A}$, and the two notions of sure loss. Prove necessity by exhibiting explicit losing books when $q(A)<0$, $q(\Omega)\ne1$ or additivity fails, and when $q(A)=0$ for a nonempty $A$. Prove sufficiency from Farkas' lemma: coherence says the payoff cone avoids the open negative orthant, which yields a probability vector on the atoms representing $q$; strict coherence forces that vector to be strictly positive. A separate lemma identifies finitely additive probabilities on $\mathcal{A}$ with probability vectors on its atoms.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. de Finetti, *La prévision: ses lois logiques, ses sources subjectives*, Annales de l'Institut Henri Poincaré 7(1) (1937), 1–68, Chapter I, [http://www.numdam.org/item/AIHP_1937__7_1_1_0/](http://www.numdam.org/item/AIHP_1937__7_1_1_0/).
- J. G. Kemeny, *Fair bets and inductive probabilities*, Journal of Symbolic Logic 20(3) (1955), 263–273, <https://doi.org/10.2307/2268222>.
- A. Shimony, *Coherence and the axioms of confirmation*, Journal of Symbolic Logic 20(1) (1955), 1–28, <https://doi.org/10.2307/2268039>.
