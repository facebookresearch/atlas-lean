# The integral representation of the dual of $L^p$ for $1<p<\infty$

Let $(X,\mathcal A,\mu)$ be any measure space, let $\mathbb K=\mathbb R$ or $\mathbb C$, and let $1<p<\infty$, $q=p/(p-1)$. Both Lebesgue spaces below use the **same** measure $\mu$ and identify functions equal $\mu$-almost everywhere. Then

$$T:L^q(\mu;\mathbb K)\longrightarrow (L^p(\mu;\mathbb K))^*,\qquad (Th)(f)=\int_X f h\,d\mu,$$

is a surjective $\mathbb K$-linear isometry onto the continuous linear dual with its operator norm. In particular every bounded linear functional is integration against a unique $L^q$ class. There is no $\sigma$-finiteness assumption. Over $\mathbb C$ the displayed pairing is bilinear; writing $\int f\overline g\,d\mu$ instead makes the identification conjugate-linear in $g$.

## Proof

Write $s(z)=\overline z/|z|$ for $z\ne0$ and $s(0)=0$. Hölder gives $\|Th\|\le\|h\|_q$. If $h\ne0$, the test function $s(h)|h|^{q-1}/\|h\|_q^{q-1}$ has $p$-norm one, since $(q-1)p=q$, and pairs with $h$ to give $\|h\|_q$. Thus $T$ preserves norms and is injective.

**Recovering a density on a $\sigma$-finite space.** Let $F\in(L^p)^*$ and partition $X$ into countably many measurable pieces $D_j$ of finite measure. On a piece $D_j$, set $\nu_j(A)=F(\mathbf1_A)$ for measurable $A\subseteq D_j$, using extension by zero. For disjoint $A_k\subseteq D_j$, the sum of the first $n$ indicators converges in $L^p$ to the indicator of their union: the $p$-th power of the error norm is the measure of the tail, which tends to zero. Thus $\nu_j$ is countably additive and vanishes on $\mu$-null sets. It has finite variation: for any finite disjoint family $A_k\subseteq D_j$,

$$\sum_k|\nu_j(A_k)|=\left|F\!\left(\sum_k s(\nu_j(A_k))\mathbf1_{A_k}\right)\right|\le \|F\|\,\mu(D_j)^{1/p}.$$

Apply Radon–Nikodym on **the finite measure space $D_j$** (to real and imaginary parts in the complex case). Assemble the resulting integrable densities into a measurable $h$. On $Y_n=D_1\cup\cdots\cup D_n$, $h$ is integrable and $F(v)=\int vh\,d\mu$ for simple $v$ supported there. The identity also holds for bounded measurable $v$ supported there: uniform simple approximation gives convergence in $L^p$ and convergence of the integrals against $h$.

This does not yet say $h\in L^q$. Take $E_n=Y_n\cap\{|h|\le n\}$ and use the preceding identity with $v=\mathbf1_{E_n}s(h)|h|^{q-1}$. If $a_n=\int_{E_n}|h|^q\,d\mu$, then $a_n=F(v)\le\|F\|a_n^{1/p}$. Thus $a_n\le\|F\|^q$, including when $a_n=0$. Monotone convergence gives $\|h\|_q\le\|F\|$. Now $Th$ is continuous and agrees with $F$ on a dense subspace: finite-measure simple functions are dense in $L^p$, and cutting any such function down to $Y_n$ approximates it in $L^p$. Hence $F=Th$.

**Removing $\sigma$-finiteness.** It is the functional, not necessarily the space, that can be confined to a countable union of finite-measure sets. For $C=\|F\|>0$, choose unit-ball functions $u_n$ with $F(u_n)\to C$, multiplying by scalar phases as needed. For measurable representatives, the union $S$ of their nonzero sets is $\sigma$-finite: each $\{|u_n|>1/k\}$ has finite measure. If $v\in L^p$ vanishes on $S$, change its phase so that $F(v)=|F(v)|$. Disjoint supports give, for $t>0$,

$$C+t|F(v)|\le C\,(1+t^p\|v\|_p^p)^{1/p}$$

by applying the norm bound to $u_n+t v$ and passing to the limit. Subtract $C$, divide by $t$, and let $t\downarrow0$: since $p>1$, $F(v)=0$. Thus $F(f)=F(\mathbf1_S f)$ for all $f$. Apply the preceding case to $F$ on $L^p(S,\mu|_S)$ by extension by zero, and extend its density by zero off $S$. This represents $F$ on all of $X$. The zero functional is represented by zero.

For example, on an open $\Omega\subseteq\mathbb R^d$ take $\mu$ to be Lebesgue measure restricted to $\Omega$. Integration over a measurable $B\subseteq\Omega$ of finite measure has density $\mathbf1_B$ and norm $\mu(B)^{1/q}$. More generally, testing against all $h\in L^q$ is exactly testing weak convergence in $L^p$. Applying the representation also with $p$ and $q$ interchanged shows reflexivity: for $G\in(L^p)^{**}$, the functional $h\mapsto G(Th)$ on $L^q$ has a density $f\in L^p$, so $G(Th)=(Th)(f)$ for every $h$. Since $T$ is onto, $G$ is evaluation at $f$. These conclusions use surjectivity, not just Hölder's bound.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The continuous dual with its operator norm](../../../Topology/topological-modules/dual-space.md)
- [The integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Hölder's inequality for conjugate exponents](../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Norm bound for the integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Continuity of measure](../../measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [Radon–Nikodym for finite signed measures](../../signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md) and [integrability of the derivative](../../signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/integrable-rn-deriv.md)
- [Monotone convergence](../../integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Density of simple functions with finite-measure support](../density-of-simple-functions-in-lp/lp-simple-functions-dense.md)

## Sources

- D. H. Fremlin, [*Measure Theory*, vol. 2, *Broad Foundations*, 2nd ed. (2010)](https://wiki.math.ntnu.no/_media/tma4225/2011/fremlin-vol2.pdf), 244J–K (real pairing, isometry, localisation and representation), 244P(b)–(c) (complex pairing and representation).
- F. Paulin, [*Topologie, analyse et calcul différentiel* (2008–09), §6.1, Théorème 6.3](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=181), pp. 181–182: statement and the restricted Lebesgue measure example, not the proof.
- Tau Ceti, [*Banach space theory*, B5, “Function spaces and weak compactness”](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/BanachSpaceTheory/README.md#L1052-L1065): roadmap statement. For a stronger formal result, see [the integral representation for uniformly convex Banach spaces](https://github.com/TauCetiProject/TauCeti/blob/dabf8fad2b7626ba60489344f5fe4f469e46cafd/TauCeti/MeasureTheory/Function/Lp/Dual.lean#L101-L153). For scalar values, a linear functional on the scalar field is multiplication by its value at one.
