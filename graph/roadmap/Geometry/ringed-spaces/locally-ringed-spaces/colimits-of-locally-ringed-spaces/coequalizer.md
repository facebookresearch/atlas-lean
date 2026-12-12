# The coequalizer of a parallel pair

Let $f,g:X\to Y$ be morphisms of locally ringed spaces. Take the coequalizer $q:Y\to Q$ of their underlying ringed-space morphisms, with its induced locally ringed structure. This is a coequalizer in locally ringed spaces: $q\circ f=q\circ g$, and for every morphism $a:Y\to T$ of locally ringed spaces such that $a\circ f=a\circ g$ there is a unique morphism $h:Q\to T$ with $h\circ q=a$.

Source: Mathlib, [`AlgebraicGeometry.LocallyRingedSpace.coequalizerCoforkIsColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/HasColimits.lean#L276 "AlgebraicGeometry.LocallyRingedSpace.coequalizerCoforkIsColimit").
