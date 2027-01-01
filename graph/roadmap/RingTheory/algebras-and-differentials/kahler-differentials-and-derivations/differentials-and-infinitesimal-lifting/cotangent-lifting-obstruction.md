# The obstruction to lifting a map across a square-zero surjection

Let $f:A\to C$ and $q:C'\to C$ be maps of commutative $R$-algebras,
where $R$ is a commutative ring, $q$ is surjective and $J=\ker q$
satisfies $J^2=0$. How can one detect the existence of an $R$-algebra
lift $g:A\to C'$ with $qg=f$ and describe the set of such lifts?

## Expansion

1. Let $f^*J$ denote the restricted module, with $a\in A$ acting on
   $x\in J$ by $c'x$ for any $c'$ lifting $f(a)$. How do the framing
   $(0,x)\mapsto x$ and the sections of $A\times_C C'\to A$ encode
   this action and the lifts of $f$? What are the two inverse maps
   between lifts and sections?
2. Under a comparison with $\operatorname{Ext}^1_A(L_{A/R},f^*J)$, does
   the pullback class vanish exactly when such a lift exists?
3. Given one lift, how do adding a derivation and subtracting lifts give
   a simply transitive action of $\operatorname{Der}_R(A,f^*J)$? What
   does the case $f=1_C$ say about splittings, and how does reduction
   $\mathbb Z/4\to\mathbb Z/2$ test the obstruction criterion?

## Depends on

- [Framed square-zero extensions and cotangent Ext](cotangent-extension-classes.md)
- [Pullback with restricted coefficients](../../conormal-modules-and-cotangent-complexes/framed-extensions-coefficients-and-algebra-pullb/base-pullback-2.md)
- [Relative derivations](derivations-and-square-zero-lifts/relative-derivation.md)

## Proof depends on

- [Pullback of framed extension classes](../../conormal-modules-and-cotangent-complexes/framed-extension-derivations-and-algebra-pullbac/exalcomm-pullback.md)
- [The split class and sections](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/class-eq-split-iff-exists-section.md)
- [Adding a derivation to a lift](derivations-and-square-zero-lifts/adding-a-derivation.md)
- [Lifts relative to a chosen algebra map](lifts-relative-to-a-chosen-map.md)
- [The compatible-pair lift](../../conormal-modules-and-cotangent-complexes/framed-extensions-coefficients-and-algebra-pullb/base-pullback-lift-val.md)
- [The universal property of the pullback algebra](../../conormal-modules-and-cotangent-complexes/framed-extensions-coefficients-and-algebra-pullb/base-pullback-is-limit.md)

## Sources

- ATLAS, `CommAlgCat.FramedSquareZeroExtension.basePullback` and `class_eq_split_iff_exists_section`, for the pullback and the criterion in the framed extension group.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `derivationToSquareZeroEquivLift`, for lifts with a chosen base map.
- ATLAS, `MathlibExtTest.SquareZeroZModFour.no_algebra_section`, for the nonsplit example.
