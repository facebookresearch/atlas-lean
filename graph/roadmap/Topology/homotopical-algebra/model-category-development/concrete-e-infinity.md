# A concrete E-infinity operad and algebra model

The Barratt–Eccles operad supplies a specific operad with contractible unbased arities and free symmetric-group actions. Its simplicial, pointed topological and spectrum versions have different tensor units. The construction below retains arity zero, the operadic unit, symmetric actions, substitution and the augmentation to the commutative operad.

## Depends on

- [Transfer to operadic algebras and modules](algebra-module-transfer.md)
- [Quillen equivalences](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)
- [Simplicial set](../../simplicial-homotopy-theory/simplicial-set.md)
- [Nerve of a category](../../simplicial-homotopy-theory/nerve-of-category.md)
- [Codiscrete categories: definition](../../../CategoryTheory/examples-of-categories/codiscrete-categories/statement.md)
- [Pullback from a smaller ordinal](../../simplicial-homotopy-theory/simplicial-sets/degenerate-simplices/pullback-from-a-smaller-ordinal.md)
- [The cosimplicial family of standard simplices](../../simplicial-homotopy-theory/simplicial-sets/the-standard-simplices-as-representables/the-cosimplicial-family-of-standard-simplices.md)
- [A boundary simplex omits a vertex](../../simplicial-homotopy-theory/simplicial-sets/boundaries-of-standard-simplices/a-boundary-simplex-omits-a-vertex.md)
- [Generating a subcomplex below a degree cutoff](../../simplicial-homotopy-theory/simplicial-sets/the-skeletal-filtration-of-a-simplicial-set/generating-a-subcomplex-below-a-degree-cutoff.md)

## Proof depends on

- [Degenerate simplices as images of degeneracy maps](../../simplicial-homotopy-theory/simplicial-sets/degenerate-simplices/degenerate-simplices-as-images-of-degeneracy-maps.md)

## Expansion

- **8.1** The Barratt–Eccles operad with contractible arities and free symmetric actions, and its algebra model under the selected admissibility hypotheses.
- **8.2** The chaotic-groupoid nerve, its nondegenerate tuples and the free cells of its skeletal filtration.
- **8.3** Substitution, symmetric actions, units and algebra operations in every arity, including zero.
- **8.4** Free cells, nonequivariant contraction, ordinary projective profile cofibrancy, strong monoidal transport and the aritywise augmentation.
- **8.5** The change-of-operad adjunction and rectification criterion for the transported operad in the specified $R$-module category.

## Source-specific criteria

### The simplicial operad, including arity zero

Let \(\mathrm{Assoc}(n)=\Sigma_n\) be the permutation operad in sets. For a nonempty set \(X\), let \(W(X)\) be the nerve of the category having object set \(X\) and exactly one morphism between each ordered pair of objects. Its \(q\)-simplices are \(X^{q+1}\); faces delete a coordinate and degeneracies repeat one. The functor \(W\) preserves Cartesian products, so

\[
\mathrm{BE}=W(\mathrm{Assoc}),\qquad
\mathrm{BE}(n)_q=(\Sigma_n)^{q+1}
\]

is a simplicial operad. The symmetric action is diagonal and substitution is permutation substitution in each coordinate. The augmentation \(\mathrm{BE}(n)\to *\) is a morphism of operads \(\mathrm{BE}\to\mathrm{Comm}\). These are the construction and formulas of Berger–Fresse, §1.1.5. In particular, \(\Sigma_0\) and \(\Sigma_1\) are trivial, so \(\mathrm{BE}(0)=\mathrm{BE}(1)=*\); nullary substitutions and the unary unit remain part of this operad.

### Free cells and projective cofibrancy

Fix \(n\geq0\), and equip simplicial \(\Sigma_n\)-objects with the projective Kan–Quillen model structure: weak equivalences and fibrations are detected after forgetting the action. Its generating cofibrations are

\[
\Sigma_n\times\partial\Delta[q]\longrightarrow
\Sigma_n\times\Delta[q]\quad(q\geq0).
\]

The diagonal action on \(\mathrm{BE}(n)_q\) is free: an element fixing a tuple fixes its first permutation. A tuple is nondegenerate precisely when consecutive permutations differ. Let \(N_q\) be this set of nondegenerate tuples. Each orbit has a unique representative whose first coordinate is the identity, obtained by left multiplication by \(w_0^{-1}\). The skeletal filtration has pushout squares

\[
\begin{array}{ccc}
\displaystyle\coprod_{N_q/\Sigma_n}\Sigma_n\times\partial\Delta[q]
&\longrightarrow&\operatorname{sk}_{q-1}\mathrm{BE}(n)\\
\downarrow&&\downarrow\\
\displaystyle\coprod_{N_q/\Sigma_n}\Sigma_n\times\Delta[q]
&\longrightarrow&\operatorname{sk}_q\mathrm{BE}(n).
\end{array}
\]

Here \(\operatorname{sk}_{-1}=\varnothing\). The attaching maps are the faces of the original tuples, including their degenerate faces. Thus the initial map into \(\mathrm{BE}(n)\) is a relative cell complex of the displayed free boundary maps, proving projective cofibrancy. This argument applies at \(n=0\): the group is trivial, and only the unique nondegenerate vertex occurs. It gives collectionwise \(\Sigma\)-cofibrancy; it does not assert cofibrancy of the operad itself in a transferred model on operads.

After forgetting the action, inserting the identity permutation gives an extra degeneracy
\((w_0,\ldots,w_q)\mapsto(1,w_0,\ldots,w_q)\), contracting the augmented simplicial set. Hence \(\mathrm{BE}(n)\to *\) is a Kan–Quillen weak equivalence for every \(n\). This contraction is nonequivariant when \(\Sigma_n\) is nontrivial; the augmentation itself is equivariant. The free-cell and contraction arguments spell out the cofibrancy and weak-contractibility consequences of Berger–Fresse's explicit construction.

### Realization, a disjoint basepoint and ordinary free-at-zero transport

Define
\[
H(K)=|K_+|\cong |K|_+.
\]
Adjoining a disjoint basepoint satisfies \((K\times L)_+\cong K_+\wedge L_+\) and sends the Cartesian unit to \(S^0\). Pointed geometric realization is strong symmetric monoidal for the smash product, as stated in Mandell–May–Schwede–Shipley, §19, first paragraph. Thus \(H\) is strong symmetric monoidal from Cartesian simplicial sets to based compactly generated spaces with smash product. The same section records the realization–singular unit and counit as weak equivalences and the detection of Serre fibrations and weak equivalences by singular complexes.

The realized free boundary cells are free equivariant CW cells. They prove projective cofibrancy of \(H(\mathrm{BE}(n))\). The augmentation is the weak equivalence
\[
|\mathrm{BE}(n)|_+\longrightarrow S^0;
\]
it is a weak equivalence to the tensor unit, with two components before taking based homotopy groups, rather than a contraction to the one-point based space. At arities zero and one it is an isomorphism of tensor units.

For ordinary symmetric sphere spectra, compose \(H\) with the ordinary free-at-zero functor \(F_0\). The free-spectrum tensor formula and unit identify
\[
F_0(A)\wedge F_0(B)\cong F_0(A\wedge B),\qquad F_0(S^0)\cong\mathbb S.
\]
See Mandell–May–Schwede–Shipley, Lemma 1.8, the free-spectrum tensor formula in the proof of Proposition 8.8, and the free/evaluation adjunctions with the level and stable models of Theorems 6.5 and 9.2. This gives the internal spectrum operad \(F_0H(\mathrm{BE})\) and its augmentation to the operad having \(\mathbb S\) in every arity. The equivariant free cells give projective cofibrancy in the ordinary action models. Forgetting the symmetric action, the two ends of each topological augmentation are cofibrant, so the ordinary level left Quillen functor \(F_0\) preserves its weak equivalence. The resulting augmentation is aritywise an ordinary level, hence stable, weak equivalence, including arity zero.

No positive cofibrancy follows from this \(F_0\) argument. In the positive model, the sphere unit and these degree-zero free objects have noninitial level zero. A positive cofibrant object has initial level zero. In particular, \(F_0\) is not being used as a left Quillen functor into the positive model.

### Algebra models and rectification

Let \((\Sigma\mathcal C,R)\) satisfy one of the two Pavlov–Scholbach source hypotheses in [Positive models and rectification](positive-models-rectification.md#source-specific-criteria). The target is the stable-positive **R-module** category \(\mathrm{Mod}_R^{s,+}\). Their Theorem 4.1, with §9 for the cellular variant, gives a full transferred model on algebras over every colored operad in this target. Proposition 3.5.1 supplies symmetric h-monoidality and symmetric flatness; these are the transfer and rectification hypotheses.

For a compatible strong symmetric monoidal left Quillen transport H into the base \(\mathcal C\), use the ordinary degree-zero free R-module functor \(F_0^R\) to form \(O_R(n)=F_0^R H(\mathrm{BE}(n))\). Its unit and augmentation have target R in every arity. The preceding sphere-spectrum construction is the special case with the sphere monoid. The same ordinary free-cell and underlying augmentation argument applies in this R-module target; no positive cofibrancy is inferred.

For the concrete augmented operad above, use its full tensor operations, including constants. Where its ordinary and positive stable models are the compared models of Proposition 3.3.1, their stable weak equivalences agree, so the same aritywise augmentation is weak in the positive stable model. Theorem 4.6 and Example 4.7 then identify extension/restriction along \(\mathrm{BE}\to\mathrm{Comm}\) as a Quillen equivalence of algebra models. For an external simplicial or topological operad action, use the external-action formulation of Pavlov–Scholbach, *Admissibility*, Remark 5.13 and §9.1, with its stated ambient hypotheses. Aritywise contractibility alone is not the admissibility or symmetric-flatness condition.

## References

- C. Berger and B. Fresse, *Combinatorial operad actions on cochains*, Mathematical Proceedings of the Cambridge Philosophical Society **137** (2004), 135–174, §1.1.5. [Published article](https://doi.org/10.1017/S0305004103007138); [author manuscript](https://arxiv.org/pdf/math/0109158).
- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, *Model categories of diagram spectra*, Proceedings of the London Mathematical Society **82** (2001), 441–512, Lemma 1.8, Theorems 6.5 and 9.2, proof of Proposition 8.8, and §19. [Published article](https://doi.org/10.1112/S0024611501012692); [author PDF](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf).
- D. Pavlov and J. Scholbach, *Symmetric operads in abstract symmetric spectra*, Journal of the Institute of Mathematics of Jussieu **18** (2019), 707–758, Propositions 3.3.1 and 3.5.1, Theorems 4.1 and 4.6, Example 4.7, and §9. [Published article](https://doi.org/10.1017/S1474748017000202); [published author reprint](https://jakobscholbach.github.io/reprints/Symmetric%20operads%20in%20abstract%20symmetric%20spectra.pdf).
- D. Pavlov and J. Scholbach, *Admissibility and rectification of colored symmetric operads*, Journal of Topology **11** (2018), 559–601, Remark 5.13, Theorem 7.5 and §9.1. [Published article](https://doi.org/10.1112/topo.12008).
