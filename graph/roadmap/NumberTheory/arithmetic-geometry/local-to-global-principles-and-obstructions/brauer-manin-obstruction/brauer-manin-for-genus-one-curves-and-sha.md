# Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing

For an everywhere locally soluble torsor $C$ under an elliptic curve $E$ over a number field $K$, the Brauer–Manin pairing on locally constant algebraic Brauer classes identifies with the Cassels–Tate pairing on $\text{Ш}(E/K)$, so when $\text{Ш}(E/K)$ is finite the Brauer–Manin obstruction is the only obstruction to the Hasse principle for $C$.

**Theorem (Manin, 1971; Skorobogatov, §6.2).** Let $K$ be a number field, let $E/K$ be an elliptic curve (or more generally an abelian variety $A/K$), and let $C$ be a torsor under $E$ over $K$ with $C(\mathbb{A}_K) \ne \emptyset$, representing a class $[C] \in \text{Ш}(E/K) \subseteq H^1(K, E)$. Let

$$
\text{Б}(C) := \ker\!\left(\frac{\operatorname{Br}_1(C)}{\operatorname{Br}_0(C)} \longrightarrow \prod_{v \in \Omega_K} \frac{\operatorname{Br}_1(C_{K_v})}{\operatorname{Br}_0(C_{K_v})}\right)
$$

denote the subgroup of locally constant algebraic Brauer classes. Then:

1. via the Hochschild–Serre isomorphism $\operatorname{Br}_1(C)/\operatorname{Br}_0(C) \cong H^1(K, \operatorname{Pic}(\overline{C}))$ and the exact sequence $0 \to E(\overline{K}) \to \operatorname{Pic}(\overline{C}) \xrightarrow{\deg} \mathbb{Z} \to 0$, there is a canonical surjection $\text{Ш}(E/K) \twoheadrightarrow \text{Б}(C)$ with kernel $\langle [C] \rangle$ (identifying $\text{Б}(C) \cong \text{Ш}(E/K)/\langle [C] \rangle$, and for an abelian variety $A/K$, $\text{Б}(C)$ with a quotient of $\text{Ш}(A^\vee/K)$);
2. for every $\eta \in \text{Ш}(E/K)$ with image $\mathcal{A}_\eta \in \text{Б}(C)$ and every adelic point $(P_v)_v \in C(\mathbb{A}_K)$, the Brauer–Manin pairing is constant on $C(\mathbb{A}_K)$ and coincides with the Cassels–Tate pairing:

$$
\bigl\langle (P_v)_v,\, \mathcal{A}_\eta \bigr\rangle_{\mathrm{BM}} = \bigl\langle [C],\, \eta \bigr\rangle_{\mathrm{CT}} \in \mathbb{Q}/\mathbb{Z};
$$

3. in particular, $C(\mathbb{A}_K)^{\text{Б}(C)} \ne \emptyset$ if and only if $[C]$ lies in the maximal divisible subgroup $\text{Ш}(E/K)_{\mathrm{div}}$. Hence if $\text{Ш}(E/K)$ is finite (or merely has no nonzero infinitely divisible elements), then $C(\mathbb{A}_K)^{\operatorname{Br}_1} \ne \emptyset$ if and only if $C(K) \ne \emptyset$.

## Depends on

- [Global reciprocity and the Brauer–Manin inclusion](manin-reciprocity-inclusion.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)
- [The Brauer group of a local field embeds in the second cohomology of the functions on a torsor with a point](../../cassels-tate-pairing/proof-of-the-homogeneous-space-description/brauer-group-into-functions-on-a-torsor-with-a-point.md)
- [The constant and algebraic Brauer subgroups](../hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md)
- [The Brauer–Manin pairing and orthogonal adelic loci](brauer-manin-pairing.md)
- [The Shafarevich–Tate group of an abelian variety and localization at all places](../../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md)
- [The principal polarization of an elliptic curve](../../../../AlgebraicGeometry/elliptic-curves/principal-polarization-of-an-elliptic-curve.md)
- [The Cassels–Tate pairing on the Shafarevich–Tate groups of an abelian variety and its dual](../../cassels-tate-pairing/construction-of-the-cassels-tate-pairing/cassels-tate-pairing-of-an-abelian-variety.md)

## Proof depends on

- [Global reciprocity and the Brauer–Manin inclusion](manin-reciprocity-inclusion.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)
- [The Brauer group of a local field embeds in the second cohomology of the functions on a torsor with a point](../../cassels-tate-pairing/proof-of-the-homogeneous-space-description/brauer-group-into-functions-on-a-torsor-with-a-point.md)
- [The localization kernel in Picard cohomology and the evaluation of locally constant Brauer classes](../descent-and-etale-brauer-manin/locally-constant-brauer-evaluation.md)
- [The Brauer–Hasse–Noether exact sequence](../hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)
- [The long exact cohomology sequence of discrete modules over a profinite group](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md)
- [Naturality of restriction in the coefficient module](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/functoriality-and-connecting-homomorphisms.md)
- [The homogeneous-space description of the Cassels–Tate pairing](../../cassels-tate-pairing/proof-of-the-homogeneous-space-description/homogeneous-space-description-of-the-cassels-tate-pairing.md)
- [Nondegeneracy of the Cassels–Tate pairing modulo the maximal divisible subgroups](../../cassels-tate-pairing/proof-of-the-nondegeneracy-of-the-cassels-tate-pairing/nondegeneracy-of-the-cassels-tate-pairing.md)

## Expansion

- The image of the connecting map $\mathbb{Z} \to H^1(K,E)$ of the degree sequence for a genus-one torsor: the cyclic subgroup generated by $[C]$.
- For $\dim A>1$, the image of $\text{Ш}(A^\vee/K)$ in the localization kernel of $H^1(K,\operatorname{Pic}(\overline C))$ under $\operatorname{Pic}^0(\overline C) \hookrightarrow \operatorname{Pic}(\overline C)$, in particular whether it is the whole kernel as asserted in (1).
- Compatibility of the homogeneous-space and Weil–Châtelet descriptions of the Cassels–Tate pairing with Manin's local Hasse invariant sum (Manin 1971, Skorobogatov §6.2): agreement of the evaluations of a representative of $\mathcal A_\eta$ at the $P_v$ with the local Brauer classes of the homogeneous-space lift, modulo the restrictions of a single class in $\operatorname{Br}(K)$ and with the sign in (2).

## Sources

- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §6.2, <https://doi.org/10.1017/CBO9780511549588>.
- Yuri I. Manin, *Le groupe de Brauer–Grothendieck en géométrie diophantienne*, Actes ICM Nice 1970, Vol. 1, Gauthier-Villars, 1971, 401–411, <https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.1/ICM1970.1.ocr.pdf>.
