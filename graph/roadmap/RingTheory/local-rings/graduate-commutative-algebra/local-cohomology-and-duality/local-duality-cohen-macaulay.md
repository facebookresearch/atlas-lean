# Local duality for a Cohen–Macaulay local ring

Let $(A, \mathfrak m, \kappa)$ be a [Cohen–Macaulay local ring](../../depth-and-regular-sequences/cohen-macaulay-local-ring.md)
of dimension $d$ with a [canonical module](canonical-module.md) $\omega_A$, a finitely generated
$A$-module with $\operatorname{Hom}_A(\omega_A, E) \cong H^d_{\mathfrak m}(A)$, where $E$ is an
[injective hull](injective-hull.md) of $\kappa$. For every finitely generated $A$-module $M$ and
every $i$ there is an isomorphism, functorial in $M$,

$$
H^i_{\mathfrak m}(M) \cong \operatorname{Hom}_A\big(\operatorname{Ext}^{d-i}_A(M, \omega_A), E\big),
$$

where $H^i_{\mathfrak m}$ is [local cohomology](local-cohomology.md). If $A$ is complete, then
for every $A$-module $M$ and every $i$ there is an isomorphism, functorial in $M$,

$$
\operatorname{Hom}_A\big(H^i_{\mathfrak m}(M), E\big) \cong \operatorname{Ext}^{d-i}_A(M, \omega_A).
$$

When $A$ has a normalized [dualizing complex](dualizing-complex.md) $\omega_A^\bullet$, its
dualizing module $H^{-d}(\omega_A^\bullet)$ is a canonical module, $\omega_A^\bullet$ is
isomorphic to $H^{-d}(\omega_A^\bullet)[d]$, and $H^{-d}(\omega_A^\bullet)$ is
[maximal Cohen–Macaulay](../../depth-and-regular-sequences/cohen-macaulay-module.md).

## Proof sketch

Since $A$ is Cohen–Macaulay of dimension $d$, its local cohomology $H^j_{\mathfrak m}(A)$
vanishes for $j \ne d$, and the Čech complex on a system of parameters then gives
$H^i_{\mathfrak m}(M) \cong \operatorname{Tor}^A_{d-i}(M, H^d_{\mathfrak m}(A))$. With
$H^d_{\mathfrak m}(A) \cong \operatorname{Hom}_A(\omega_A, E)$ and $E$ injective, a resolution of
$M$ by finitely generated free modules turns this into $\operatorname{Hom}_A(\operatorname{Ext}^{d-i}_A(M, \omega_A), E)$.
For complete $A$, Matlis duality gives $\operatorname{Hom}_A(H^d_{\mathfrak m}(A), E) \cong \omega_A$,
and applying $\operatorname{Hom}_A(-, E)$ to the Tor description gives the second isomorphism.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: Ext and Tor of modules; complete local rings. It also links, under Proof depends on, the results its proof uses that have no page of their own: the description of $H^i_{\mathfrak m}(M)$ by the Čech complex on a system of parameters, which gives $H^i_{\mathfrak m}(M) \cong \operatorname{Tor}^A_{d-i}(M, H^d_{\mathfrak m}(A))$ over a Cohen–Macaulay local ring (Jeffries, Proposition 4.3); Ext–Tor duality $\operatorname{Tor}^A_i(M, N^\vee) \cong \operatorname{Ext}^i_A(M, N)^\vee$ for a finitely generated module $M$, where $(-)^\vee = \operatorname{Hom}_A(-, E)$ with $E$ the injective hull of $\kappa$ (Jeffries, Proposition 4.4); for a Noetherian local ring with normalized dualizing complex, Cohen–Macaulay is equivalent to the dualizing complex being its dualizing module placed in degree $-d$, which is then maximal Cohen–Macaulay (Stacks Lemma 47.20.2).

- Prove that over a Cohen–Macaulay local ring $(A, \mathfrak{m})$ of dimension $d$, the augmented Čech complex on a system of parameters is a flat resolution of $H^d_{\mathfrak{m}}(A)$ (Jeffries, 2018, Chapter 4, proof of Proposition 4.3, p. 58).
- Prove that over a Cohen–Macaulay local ring $(A, \mathfrak{m})$ of dimension $d$, there is a functorial isomorphism $H^i_{\mathfrak{m}}(M) \cong \operatorname{Tor}^A_{d-i}(M, H^d_{\mathfrak{m}}(A))$ for every $A$-module $M$ and every $i$ (Jeffries, 2018, Chapter 4, Proposition 4.3, p. 58).
- Prove that over a local ring $(A, \mathfrak{m}, \kappa)$ with Matlis duality $(-)^\vee = \operatorname{Hom}_A(-, E)$, there is a functorial isomorphism $\operatorname{Tor}^A_i(M, N)^\vee \cong \operatorname{Ext}^i_A(M, N^\vee)$ for all $A$-modules $M$ and $N$ (Jeffries, 2018, Chapter 4, Proposition 4.4(1), p. 58).
- Prove that if $M$ is a finitely generated $A$-module and $P_\bullet \to M$ is a resolution by finitely generated free $A$-modules, then $P_\bullet \otimes_A \operatorname{Hom}_A(N, E) \cong \operatorname{Hom}_A(\operatorname{Hom}_A(P_\bullet, N), E)$ naturally (stated without proof in Jeffries, 2018, Chapter 4, proof of Proposition 4.4(2), p. 59).
- Prove that if $M$ is a finitely generated $A$-module and $N$ is any $A$-module, then there is a functorial isomorphism $\operatorname{Tor}^A_i(M, N^\vee) \cong \operatorname{Ext}^i_A(M, N)^\vee$ (Jeffries, 2018, Chapter 4, Proposition 4.4(2), pp. 58–59).
- Prove that for a complete Noetherian local ring $A$ and a finitely generated $A$-module $\omega_A$, $(\omega_A^\vee)^\vee \cong \omega_A$ ([Matlis duality](matlis-duality.md)).

## Depends on

- [Cohen–Macaulay local ring](../../depth-and-regular-sequences/cohen-macaulay-local-ring.md)
- [Canonical module of a Noetherian local ring](canonical-module.md)
- [Cohen–Macaulay module over a Noetherian local ring](../../depth-and-regular-sequences/cohen-macaulay-module.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- [Local cohomology of a module](local-cohomology.md)
- [Injective hull of a module](injective-hull.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- [Depth is the first nonvanishing local cohomology](depth-via-local-cohomology.md)
- [Grothendieck's vanishing theorem](grothendieck-vanishing.md)
- [Matlis duality](matlis-duality.md)
- [Local duality theorem](matlis-and-local-duality.md)

## Sources

- J. Jeffries, *Math 615: Local Cohomology*, lecture notes, University of Michigan, Winter 2018, Chapter 4, Definition 4.23 and Theorem 4.27, with Proposition 4.4, the proof of Theorem 4.5 and Remark 4.6, <https://jack-jeffries.github.io/UM/LCnotes.pdf>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.19 (Dualizing modules), <https://stacks.math.columbia.edu/tag/0DW3>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.20 (Cohen-Macaulay rings), Lemma 47.20.2, <https://stacks.math.columbia.edu/tag/0AWS>.
