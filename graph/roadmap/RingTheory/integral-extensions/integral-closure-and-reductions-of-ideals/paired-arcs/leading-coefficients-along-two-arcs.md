# The relative two-arc condition in terms of leading coefficients

Let $R$ be a discrete valuation ring with uniformizer $z$ and residue field $\kappa$, let $A$ be a commutative ring with an ideal $I$, and let $\rho_1,\rho_2:A\to R$ be ring homomorphisms. In $R^2$ let

$$
M_\rho=\sum_{f\in I}R\,\bigl(\rho_1(f),\rho_2(f)\bigr),\qquad N_\rho=\rho_1(I)R\oplus\rho_2(I)R .
$$

For $h\in A$ consider the condition

$$
\bigl(\rho_1(h),\rho_2(h)\bigr)\in M_\rho+zN_\rho .\tag{1}
$$

**Both arcs nonzero on $I$.** Let $\rho_i(I)R=z^{n_i}R\ne0$ for $i=1,2$. For $a\in A$ with $\rho_i(a)\in z^{n_i}R$ let $\bar a_i\in\kappa$ be the residue class of $\rho_i(a)/z^{n_i}$. The *leading row* of $\rho_i$ is the family $(\bar f_i)_{f\in I}$ of elements of $\kappa$; it is not zero. Let $V\subseteq\kappa^2$ be the $\kappa$-span of the pairs $(\bar f_1,\bar f_2)$ with $f\in I$. Then (1) holds if and only if $\rho_1(h)\in z^{n_1}R$, $\rho_2(h)\in z^{n_2}R$ and $(\bar h_1,\bar h_2)\in V$. Moreover exactly one of the following is true:

- the two leading rows are linearly independent over $\kappa$, and $V=\kappa^2$;
- the two leading rows are proportional: there is $c\in\kappa^\times$ with $\bar f_2=c\bar f_1$ for all $f\in I$, and $V=\kappa(1,c)$.

**An arc that kills $I$.** If $\rho_1(I)=0$, then (1) holds if and only if $\rho_1(h)=0$ and $\rho_2(h)\in\rho_2(I)R$. The same is true with the two arcs exchanged.

So if the leading rows are independent, or if one of the arcs kills $I$, the condition (1) only says that $\rho_i(h)\in\rho_i(I)R$ for $i=1,2$.

## Depends on

- [Discrete valuation rings](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Uniformizers for a discrete valuation](../../../valuation-rings/discrete-valuation-rings/uniformizer.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Ideals of a DVR ordered by their exponents](../../../valuation-rings/discrete-valuation-rings/ideals-as-powers.md), for $\rho_i(I)R=z^{n_i}R$

## Expansion

Compare the two cases with the normalized leading rows in the proof of the cited theorem, and compare proportional leading rows with arcs whose lifts to the blow-up of $I$ have the same center. This geometric meaning is not used here.

## Sources

- Terence Gaffney and Marie A. Vitulli, *Weak subintegral closure of ideals*, *Advances in Mathematics* **226** (2011), no. 3, 2089–2117, <https://doi.org/10.1016/j.aim.2010.09.020>; in arXiv:0708.3105v2, proof of Theorem 5.9, pp. 23–24, for the leading rows of two arcs.
- The form given here, for an arbitrary discrete valuation ring, and its proof are derived here.
