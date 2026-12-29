/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.Lemmas

/-!
# Maximal compact subgroups under finite covering homomorphisms

Let $f : G \to G_0$ be a surjective group homomorphism that is a covering map with finite
fibres. For a maximal compact subgroup $K_0$ of $G_0$, the subgroup of interest is the full
inverse image $f^{-1}(K_0)$. It contains the entire kernel of $f$. Maximality means maximality
under inclusion among all compact subgroups, including disconnected ones.

Varadarajan considers connected real semisimple Lie groups $G$ and $G_0$ with $G_0$ of finite
centre. In this setting the full inverse image is again maximal compact. This is the step
that lifts the block rotation subgroup through the spin covering once maximal compactness
of the block rotation subgroup is known.

## References

* [V. S. Varadarajan, *Spinors*, Chapter 5 (author PDF dated 30 July 2003), §5.3,
  proof of Theorem 5.3.7, p. 34, paragraph on finite covering groups][varadarajan2003spinors].
-/
