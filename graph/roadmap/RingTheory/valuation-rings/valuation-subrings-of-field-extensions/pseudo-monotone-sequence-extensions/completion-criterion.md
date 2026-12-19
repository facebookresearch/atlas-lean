# When pseudo-monotone sequences represent every valuation extension to $K(X)$ for a nontrivially valued field

Let $v$ be a nontrivial additive valuation on a field $K$, with value group $\Gamma_v$, valuation ring $V\subsetneq K$ and completion $\widehat K$ for the valuation topology. Let $X$ be an indeterminate. An extension ring in this statement is a valuation ring $W$ of $K(X)$ with $W\cap K=V$.

Let $E=(s_\nu)_{\nu\in\Lambda}$ consist of distinct elements of $K$, indexed by a nonempty well-ordered set without a greatest element; the index set need not be countable. Compare $v(s_\rho-s_\nu)$ and $v(s_\sigma-s_\rho)$ whenever $\nu<\rho<\sigma$. The sequence is *pseudo-convergent* if the first value is always smaller, and *pseudo-divergent* if the first is always larger. It is *pseudo-stationary* if all differences between terms with distinct indices have one common valuation. These three kinds are called *pseudo-monotone* (Definition 2.3). To such a sequence associate the ring

$$
V_E=\{f\in K(X):\text{ on some tail of }E,\ f(s_\nu)\text{ is defined and lies in }V\}.
$$

The tail may depend on $f$. In particular, a pole at an earlier term does not prevent membership.

**Theorem 6.2 (Peruginelli–Spirito).** The field $\widehat K$ is algebraically closed if and only if **every** extension ring $W$ as above equals $V_E$ for some pseudo-monotone sequence $E$ in $K$.

Assume these equivalent conditions. A *representing* sequence for $W$ means one with $W=V_E$. Choose an additive valuation $w$ for $W$, identifying $\Gamma_v$ with its image in $\Gamma_w$. Write $k_v\subseteq k_w$ for the residue fields. The extension is *immediate* when neither the value group nor the residue field grows. For $\alpha\in K$, put $d_\alpha=w(X-\alpha)$ and define the sets of Definition 4.1 by

$$
\begin{aligned}
\mathcal L_1(W)&=\{\alpha\in K:d_\alpha\notin\Gamma_v\},\\
\mathcal L_2(W)&=\{\alpha\in K: \text{some }c\in K^\times\text{ has }v(c)=d_\alpha\text{ and }\overline{(X-\alpha)/c}\notin k_v\},\\
\mathcal L(W)&=\mathcal L_1(W)\cup\mathcal L_2(W).
\end{aligned}
$$

The bar denotes the residue in $k_w$. For a pseudo-convergent sequence, *transcendental type* means that each nonzero $h\in K[X]$ has eventually constant $v(h(s_\nu))$; for *algebraic type*, some such polynomial has eventually strictly increasing values.

- **(a) Immediate extension.** Every representing sequence is pseudo-convergent of transcendental type.
- **(b) Non-immediate extension.** The following statements hold:
  1. If $\mathcal L(W)$ is empty, every representing sequence is pseudo-convergent of algebraic type and is Cauchy, with limit in $\widehat K\setminus K$.
  2. If $\mathcal L_1(W)=\alpha+I\ne\varnothing$ with $I$ a divisorial fractional ideal of $V$, a representing sequence may be chosen pseudo-convergent of algebraic type.
  3. If $\mathcal L_1(W)=\alpha+I\ne\varnothing$ with $I$ nonprincipal, a representing sequence may be chosen pseudo-divergent.
  4. If $\mathcal L_2(W)=\alpha+I\ne\varnothing$, every representing sequence is pseudo-stationary.

The conditions in (b2) and (b3) can overlap. They describe possible choices, not a unique sequence or a unique kind of sequence.

## Depends on

- For the additive convention see [Rank of a Krull valuation and correspondence with convex subgroups](../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/krull-valuation-rank-and-convex-subgroups.md): $V$ consists of zero and the elements with nonnegative value. Here $V$ is proper, as in [A proper valuation subring is not a field](../not-is-field-of-ne-top.md); its restriction from $W$ is the [pullback along the inclusion of constants](../restrict-a-valuation-subring.md) (`ValuationSubring.comap`).
- The rational function field $K(X)$ is built from the [polynomial ring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) $K[X]$; transcendental and algebraic type quantify over its nonzero elements.
- The [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) is the quotient by its maximal ideal. In the definition of $\mathcal L_2(W)$ the chosen quotient $(X-\alpha)/c$ has value zero, so its residue is defined and nonzero.
- For the valuation uniformity, $E$ is Cauchy if for every $\gamma\in\Gamma_v$ all differences of terms on some tail have value greater than $\gamma$, with $v(0)=+\infty$. The completion contains $K$ densely and is a [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md); algebraic closedness of this completion means that every nonconstant polynomial over it has a root in it.
- A fractional ideal is a $V$-[Submodule](../../../../Algebra/modules/submodule.md) of $K$ with a common nonzero denominator in $V$. The term *divisorial* in (b2) means that $I$ equals the intersection of the principal fractional ideals containing it (§2.2); *nonprincipal* in (b3) means $I$ cannot be generated over $V$ by one element.

## Proof depends on

- Theorem 3.4 uses eventual control of the values of rational functions to show that $V_E$ is a valuation ring; evaluation of constants gives $V_E\cap K=V$ (v2, p. 11).
- For necessity, fix an algebraic closure of $K$ (see [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)); when $\widehat K$ is not algebraically closed, the authors contract a valuation ring constructed from an algebraic element outside the reach of Cauchy sequences in $K$, and Propositions 4.7 and 5.1 would force that element to be such a limit if the contraction had the form $V_E$ (v2, pp. 18–19, 23).
- In the immediate case, Kaplansky's theorem, as recalled by the authors, provides a pseudo-convergent sequence, and Proposition 3.7 distinguishes its transcendental type from the other possibilities (v2, pp. 12–13, 23).
- In the remaining cases over an algebraically closed completion, the §4 criteria identify a common extension by its pseudo-limit data; the authors approximate a singleton limit in the completion by a Cauchy sequence in $K$, and in the other cases apply Lemma 6.1 to descend a sequence of the required kind before contracting to $K(X)$ (v2, pp. 22–24).

## Expansion

Separate the criterion for representing all extension rings from the conditions that force, or merely permit, each kind of representing sequence.

## Sources

- Giulio Peruginelli and Dario Spirito, *Extending valuations to the field of rational functions using pseudo-monotone sequences*, *Journal of Algebra* **586** (2021), 756–786. DOI: `10.1016/j.jalgebra.2021.07.004`. Locators for [arXiv:1905.02481v2](https://arxiv.org/pdf/1905.02481v2): §2, indexing, completion, divisorial ideals and Definition 2.3, pp. 4–7; Definition 3.3 and Theorem 3.4, p. 11; Definition 4.1, p. 15; Theorem 6.2, p. 22, and its proof, pp. 23–24.
