# Serre finiteness theorem for homotopy groups of spheres

For every $n \ge 1$ and $k \ge 1$, the homotopy group $\pi_k(S^n)$ is finitely generated, and it is finite except in two cases: $\pi_n(S^n) \cong \mathbb{Z}$ for all $n \ge 1$, and $\pi_{4m-1}(S^{2m}) \cong \mathbb{Z} \oplus F_m$ with $F_m$ finite for all $m \ge 1$. Consequently, every positive stable stem $\pi_k^s$ ($k > 0$) is finite.

For every integer $n \ge 1$ and every integer $k \ge 1$, the homotopy group $\pi_k(S^n)$ is a finitely generated abelian group, and its rational rank is

$$
\dim_{\mathbb{Q}}\bigl(\pi_k(S^n) \otimes_{\mathbb{Z}} \mathbb{Q}\bigr) = \begin{cases} 1 & \text{if } k = n, \\ 1 & \text{if } n = 2m \text{ is even and } k = 4m - 1, \\ 0 & \text{otherwise.} \end{cases}
$$

Equivalently:

1. $\pi_k(S^n) = 0$ for $1 \le k < n$, and $\pi_n(S^n) \cong \mathbb{Z}$ for all $n \ge 1$.
2. For odd $n \ge 1$ and every $k > n$, $\pi_k(S^n)$ is finite (and vanishes for $n = 1$).
3. For even $n = 2m \ge 2$, $\pi_{4m-1}(S^{2m}) \cong \mathbb{Z} \oplus F_m$ for a finite abelian group $F_m$, while $\pi_k(S^{2m})$ is finite for every $k > 2m$ with $k \neq 4m - 1$.
4. By the Freudenthal suspension theorem ($\pi_k^s \cong \pi_{n+k}(S^n)$ for $n \ge k + 2$, taking $n$ odd), every positive stable homotopy group of spheres $\pi_k^s$ ($k \ge 1$) is a finite abelian group.

## Expansion

Break Serre's proof into: (1) finite generation of $\pi_k(X)$ for every simply connected CW complex $X$ with finitely generated integral homology in each degree (from the mod-$\mathcal{C}$ Hurewicz theorem for the Serre class of finitely generated abelian groups); (2) the odd-sphere case $S^{2m+1}$ via the map $S^{2m+1} \to K(\mathbb{Z}, 2m+1)$ representing the fundamental class, which induces a rational homology isomorphism because $H^*(K(\mathbb{Z}, 2m+1); \mathbb{Q}) = \Lambda_{\mathbb{Q}}(u_{2m+1})$, and hence a mod-finite $\pi_*$-isomorphism by the mod-$\mathcal{C}$ Whitehead theorem; (3) the even-sphere case $S^{2m}$ via the homotopy fiber $F$ of $S^{2m} \to K(\mathbb{Z}, 2m)$, computing $H^*(F; \mathbb{Q}) \cong H^*(S^{4m-1}; \mathbb{Q})$ from the Serre spectral sequence of $K(\mathbb{Z}, 2m-1) \to F \to S^{2m}$ and applying the odd-sphere case to $F \to K(\mathbb{Z}, 4m-1)$; and (4) deduction of finiteness of $\pi_k^s$ ($k > 0$) from Freudenthal stabilization.

- Prove that $\pi_k(S^n)=0$ for $1\le k<n$ ([Homotopy groups of spheres vanish below the dimension](../../../not-yet-classified/sphere-lower-homotopy/subsingleton-homotopy-group-sphere.md)).
- Prove that $\pi_1(S^1)\cong\mathbb Z$ ([The fundamental group of the circle is infinite cyclic](../../homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)) and that $\pi_n(S^n)\cong H_n(S^n)\cong\mathbb Z$ for $n\ge2$, since $S^n$ is $(n-1)$-connected by the previous step ([the Hurewicz theorem](../../homology-cohomology/hurewicz-theorem/hurewicz-theorem.md) and [the homology of spheres](../../homology-cohomology/singular-homology/homology-of-spheres.md)).
- Prove that $\pi_k(S^1)=0$ for $k\ge2$: the universal covering $\mathbb R\to S^1$ induces isomorphisms on $\pi_k$ for $k\ge2$, and $\mathbb R$ is contractible (Hatcher, 2022, §4.1, Proposition 4.1, p. 342).
- Prove that $\pi_k(S^n)$ is finitely generated for $n\ge2$ and all $k$: $S^n$ is simply connected and [its integral homology](../../homology-cohomology/singular-homology/homology-of-spheres.md) is finitely generated in each degree, so [the mod-class Hurewicz theorem](serre-mod-c-hurewicz-theorem.md) for the class of finitely generated abelian groups applies (Hatcher, 2010, §1.1, Theorem 1.7, the remark after it, p. 14, and its proof, p. 16).
- For odd $n\ge3$, let $F$ be the fibre of a map from $S^n$ to the [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md) $K(\mathbb Z,n)$ that is an isomorphism on $\pi_n$ ([representability](cohomology-representability-eilenberg-maclane.md)), made into a [fibration](../../homotopy-theory/serre-fibration.md) by the [mapping path construction](../../../not-yet-classified/mapping-path-fibration/mapping-path-projection-has-lifting-prop.md). [The long exact sequence of homotopy groups](fibration-homotopy-long-exact-sequence.md) shows that $F$ is [$n$-connected](../../homotopy-theory/higher-homotopy-groups/n-connected-space.md) and that $\pi_i(F)\cong\pi_i(S^n)$ for $i>n$. Making $F\to S^n$ in turn into a fibration $K(\mathbb Z,n-1)\to X\to S^n$ with $X\simeq F$, consider its [Serre spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md) in rational cohomology, where $H^*(K(\mathbb Z,n-1);\mathbb Q)$ is a polynomial algebra on one class of degree $n-1$ ([rational cohomology of Eilenberg–MacLane spaces](rational-cohomology-eilenberg-maclane.md)). Its first differential from the fibre column to the next column is an isomorphism, because $X$ is $(n-1)$-connected, and then, by the [product structure](../../spectral-sequences/multiplicative-serre-spectral-sequence.md), so is each of the others; hence $\widetilde H^*(X;\mathbb Q)=0$, so $\widetilde H_*(X;\mathbb Q)=0$ as well, every $\pi_i(X)$ is finite, and $\pi_i(S^n)$ is finite for $i>n$ (Hatcher, 2010, §1.2, proof of Theorem 1.21, pp. 32–33).
- For even $n\ge2$, the same fibration has a [spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md) with only two nonzero rows, which gives $H^*(X;\mathbb Q)\cong H^*(S^{2n-1};\mathbb Q)$; [the mod-class Hurewicz theorem](serre-mod-c-hurewicz-theorem.md) for finite groups then makes $\pi_i(S^n)$ finite for $n<i<2n-1$ and $\pi_{2n-1}(S^n)$ the sum of $\mathbb Z$ and a finite group (Hatcher, 2010, §1.2, proof of Theorem 1.21, p. 33).
- For even $n\ge2$, attaching cells of dimension at least $2n$ to $X$ gives a space $Y$ with $\pi_i(Y)=0$ for $i\ge2n-1$ and the inclusion inducing isomorphisms on $\pi_i$ for $i<2n-1$ (stated without proof in Hatcher, 2010, §1.2, proof of Theorem 1.21, p. 33).
- For even $n\ge2$ and $i>2n-1$: with $X\to Y$ made into a [fibration](../../homotopy-theory/serre-fibration.md) with fibre $Z$, the space $Z$ is $(2n-2)$-connected and $\pi_i(Z)\cong\pi_i(X)$ for $i\ge2n-1$. All homotopy groups of $Y$ are finite, so $\widetilde H^*(Y;\mathbb Q)=0$, and the [spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md) of this fibration, in the form Hatcher proves for any path-connected base (Hatcher, 2010, §1.2, Theorem 1.14, p. 24), gives $H^*(Z;\mathbb Q)\cong H^*(S^{2n-1};\mathbb Q)$. The odd case, run with a map $Z\to K(\mathbb Z,2n-1)$ that is an isomorphism on $\pi_{2n-1}$ modulo torsion, makes $\pi_i(Z)$, hence $\pi_i(S^n)$, finite for $i>2n-1$ (Hatcher, 2010, §1.2, proof of Theorem 1.21, p. 33).

A good expansion also links a page for the isomorphism on $\pi_k$, $k\ge2$, induced by a covering map (Hatcher, 2022, §4.1, Proposition 4.1, p. 342), which the step on $\pi_k(S^1)$ uses.

## Depends on

- [Serre mod-class Hurewicz and Whitehead theorems](serre-mod-c-hurewicz-theorem.md)
- [Rational cohomology of Eilenberg–MacLane spaces](rational-cohomology-eilenberg-maclane.md)
- [Freudenthal suspension theorem](freudenthal-suspension-theorem.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)

## Proof depends on

- [Serre mod-class Hurewicz and Whitehead theorems](serre-mod-c-hurewicz-theorem.md)
- [Rational cohomology of Eilenberg–MacLane spaces](rational-cohomology-eilenberg-maclane.md)
- [Cohomology representability by Eilenberg–MacLane spaces](cohomology-representability-eilenberg-maclane.md)
- [Long exact sequence of homotopy groups of a Serre fibration](fibration-homotopy-long-exact-sequence.md)
- [Cohomological Serre spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md)
- [Freudenthal suspension theorem](freudenthal-suspension-theorem.md)
- [Homotopy groups of spheres vanish below the dimension](../../../not-yet-classified/sphere-lower-homotopy/subsingleton-homotopy-group-sphere.md)
- [Homology groups of spheres](../../homology-cohomology/singular-homology/homology-of-spheres.md)
- [The fundamental group of the circle is infinite cyclic](../../homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)
- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](../../homology-cohomology/hurewicz-theorem/hurewicz-theorem.md)
- [Multiplicative Serre spectral sequence](../../spectral-sequences/multiplicative-serre-spectral-sequence.md)
- [The mapping path projection is a fibration](../../../not-yet-classified/mapping-path-fibration/mapping-path-projection-has-lifting-prop.md)
- [Serre fibrations](../../homotopy-theory/serre-fibration.md)
- [n-connected space: a nonempty space X with π_i(X, x_0) = 0 for 0 ≤ i ≤ n and every basepoint x_0](../../homotopy-theory/higher-homotopy-groups/n-connected-space.md)
- [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md)

## Sources

- J.-P. Serre, [“Groupes d'homotopie et classes de groupes abéliens”](https://doi.org/10.2307/1969789), *Annals of Mathematics* **58** (1953), 258–294, Chapter V, Propositions 1–3.
- J. McCleary, [*A User's Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289), 2nd ed., Cambridge University Press, 2001, Chapter 10, Theorem 10.15.
- Allen Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, “The Serre Spectral Sequence” (unfinished online book), version of 7 March 2010, read in the Internet Archive capture of 11 January 2025 of <https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf> (SHA-256 d34a09b4559eade18dac2c01f6718d4689c5f565d9dc252c3a67de0167520eca): §1.1, Theorem 1.7, p. 14, and its proof, p. 16; §1.2, Theorem 1.14, p. 24, and Theorem 1.21 and its proof, pp. 32–33.
- Allen Hatcher, *Algebraic Topology*, author's online edition <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (PDF of 26 October 2022, which carries the note on the 2015 reprinting, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618): §4.1, Proposition 4.1, p. 342.
