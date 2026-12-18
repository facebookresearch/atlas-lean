# Compatibility of divided powers with principal symbols of Hasse–Schmidt integrals

Let $k$ be a commutative ring with identity and $A$ a commutative $k$-algebra. Write $I=\operatorname{IDer}_k(A)$ for the $A$-module of integrable $k$-derivations and $\iota:I\hookrightarrow\operatorname{Der}_k(A)$ for inclusion. Integrability here means that $\delta$ admits a single infinite sequence of $k$-linear operators $(D_j)_{j\ge0}$ on $A$ with $D_0=\mathrm{id}_A$, $D_1=\delta$, and $D_j(ab)=\sum_{i=0}^j D_i(a)D_{j-i}(b)$ for all $a,b\in A$. Such a sequence is a Hasse–Schmidt integral of $\delta$.

Filter the ring $\operatorname{Diff}_{A/k}$ of $k$-linear differential operators by order: order zero consists of multiplications $M_a:x\mapsto ax$, and an operator has order at most $n\ge1$ if its commutators with every $M_a$ have order at most $n-1$. Write $\sigma_n(P)$ for the class of an operator of order at most $n$ modulo those of order at most $n-1$, with the order $-1$ part taken to be zero. These classes comprise the associated graded algebra $\operatorname{gr}\operatorname{Diff}_{A/k}$.

Let $d:A\to\Omega$ be the universal differential, with $\Omega=\Omega_{A/k}$. Write $\Gamma_A M$ for the divided-power algebra of an $A$-module $M$, with degree-$n$ generators $\gamma_n(m)$ for $m\in M$. The common target of the two maps is the graded dual

$$
T=\bigoplus_{n\ge0}\operatorname{Hom}_A(\operatorname{Sym}_A^n\Omega,A).
$$

Here $\operatorname{Sym}_A^n\Omega$ is the $n$th symmetric power. The multiplication in $T$ is the shuffle product: to multiply functionals of degrees $r$ and $s$, sum over all choices of $r$ of the $r+s$ arguments for the first functional, giving the complementary arguments to the second.

**Narváez Macarro, Theorem (2.2.5).** The following equality holds between graded $A$-algebra maps from $\Gamma_A I$ to $T$:

$$
\theta_{A/k}\circ\vartheta_{A/k}=\phi\circ\Gamma_A(\iota).
$$

- The first route goes through $\operatorname{gr}\operatorname{Diff}_{A/k}$. For $\delta\in I$ with integral $D$, the map $\vartheta_{A/k}$ sends $\gamma_n(\delta)$ to $\sigma_n(D_n)$. In positive degree $\theta_{A/k}$ evaluates a symbol $\sigma_n(P)$ on $da_1\cdots da_n$ by taking successive commutators of $P$ with $M_{a_n},\ldots,M_{a_1}$ in that order. The resulting multiplication operator is identified with its value at $1$; the commutator convention is $[P,Q]=P\circ Q-Q\circ P$.
- The second route first applies the map $\Gamma_A(\iota)$ induced by inclusion. For $\eta\in\operatorname{Der}_k(A)$, the functional $\phi(\gamma_n(\eta))$ takes $da_1\cdots da_n$ to $\prod_{i=1}^n\eta(a_i)$. Both routes act identically on degree-zero scalars.

## Depends on

- The [Module of Kähler differentials](../../differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md) supplies $da$ and the universal $k$-derivation. Its symmetric powers, not tensor powers with ordered arguments, occur in $T$.
- A [Linear map](../../../../../Algebra/modules/linear-map.md) over $k$ is used for each $D_j:A\to A$, whereas each homogeneous functional in the target is linear over $A$.
- [The map from divided powers to symbols of Hasse–Schmidt integrals](divided-powers-to-integral-symbols.md)
- [The product-functional map from divided powers of derivations](divided-powers-to-graded-dual.md)
- [The principal-symbol map preserves graded multiplication](principal-symbol-to-graded-dual.md)

## Proof depends on

- The divided-power universal property (1.3.2) reduces equality of the two algebra maps to checking their values on the divided powers of each integrable derivation.
- Corollary (2.2.4) and formula (16) make the first route independent of the chosen integral: the [Quotient module](../../../../../Algebra/modules/quotient-module.md) defining the degree-$n$ symbol retains the class of $D_n$, which depends only on $D_1$.
- Proposition (2.1.1) evaluates $\theta_{A/k}$ on a product of exact differentials by the nested commutator with the corresponding multiplication operators.
- Lemma (2.2.6) computes that commutator for $D_n$ as multiplication by $D_1(a_1)\cdots D_1(a_n)$, the value prescribed by the second route.

## Expansion

Define the graded $A$-algebra map $\Gamma_A(\iota):\Gamma_A I\to\Gamma_A\operatorname{Der}_k(A)$ induced by inclusion, giving its action $\gamma_n(\delta)\mapsto\gamma_n(\iota(\delta))$ and its identity action on scalars. Derive the nested-commutator evaluation of $\theta_n$ on $da_1\cdots da_n$ from the principal-parts construction, as in Proposition (2.1.1). Record the separate calculation of Lemma (2.2.6): for a Hasse–Schmidt integral $D$ and $n\ge1$, commuting $D_n$ successively with multiplication by $a_n,\ldots,a_1$ yields multiplication by $\prod_{i=1}^n D_1(a_i)$. Compare the two images of $\gamma_n(\delta)$ on products of exact differentials using this calculation, the integral-symbol map, and the product-functional map. Check that both routes fix degree-zero scalars. Products of exact differentials span each symmetric power, and the divided-power universal property then reduces equality of the algebra maps to the equality on these generators.

## Related results

- [Extending a fixed sequence and integrating a derivation](https://github.com/facebookresearch/atlas-lean/blob/b22c147934a564b9d7f5bd497ceb4980fea9ce2e/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/hasse-schmidt-integrability-and-leaps/integrals-of-sequences.md) distinguishes an integral of a first component from an extension of a specified sequence.
- [Closure under Lie brackets at a fixed Hasse–Schmidt length](https://github.com/facebookresearch/atlas-lean/blob/a809c7f44111430931519e56a607230525e7de9b/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/brackets-of-integrable-derivations/bracket-closure-at-fixed-length.md) concerns the bracket of two first components rather than the principal symbols of the higher components.

## Sources

- Luis Narváez Macarro, [*Hasse–Schmidt derivations, divided powers and differential smoothness*](https://doi.org/10.5802/aif.2513), *Annales de l’Institut Fourier* **59** (2009), no. 7, 2979–3014. Locators for [arXiv:0903.0246v1](https://arxiv.org/pdf/0903.0246v1): introduction (A-3), p. 3; §§1.1–1.2, pp. 4–8; (1.3.2), p. 9; (8)–(9), p. 11; (1.3.9), p. 14; (2.1.1)–(2.1.2), pp. 15–16; (2.2.4), (16) and Theorem (2.2.5), p. 21, with its proof and (2.2.6) on pp. 21–22.
