/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VectorBundle.ComplexKZeroSmash
public import MathlibExt.Topology.VectorBundle.ComplexKZeroTensor
import Batteries.Util.ProofWanted

/-! # Tensor multiplication and the reduced external product in complex K-theory -/

public section

open scoped TopCat

namespace ComplexTopologicalKTheory

open MathlibExt.Topology.SmashProductWanted

universe u

/-- **Tensor multiplication and the reduced external product in complex K-theory.** The
Grothendieck group of finite-rank complex vector bundles over each space carries a commutative
ring multiplication induced by geometric tensor product, with the trivial line as identity, and
pullback along continuous maps preserves it. For based compact Hausdorff spaces $(X,x_0)$ and
$(Y,y_0)$, there is a biadditive reduced external product from $\widetilde K^0(X)$ and
$\widetilde K^0(Y)$ to $\widetilde K^0(X\wedge Y)$. Its value at $a,b$ is the unique reduced
class whose pullback along $X\times Y\to X\wedge Y$ is $p_1^*(a) p_2^*(b)$. This includes based
finite CW complexes.

Source: [A. Hatcher, *Vector Bundles and K-Theory* (v2.2, §2.1, pp. 40–41)][hatcher2017vbkt].
Hatcher assumes compact Hausdorff base spaces throughout §2.1 (p. 39); the source does not prove
the multiplication and pullback clauses for other spaces.

Source: [A. Hatcher, *Vector Bundles and K-Theory* (v2.2, §2.2, pp. 53–54)][hatcher2017vbkt]. -/
theorem_wanted exists_geometric_multiplication_and_reduced_external_product :
    ∃ K : GeometricMultiplication.{u},
      ∀ (X Y : BasedSpace.{u}) [CompactSpace X.val.right] [CompactSpace Y.val.right]
        [T2Space X.val.right] [T2Space Y.val.right],
        ∃ ext : ReducedKZero (basepoint X.val) →+ ReducedKZero (basepoint Y.val) →+
          ReducedKZero (basepoint (smashProduct.obj X Y)),
          ∀ (a : ReducedKZero (basepoint X.val)) (b : ReducedKZero (basepoint Y.val)),
            let q := pullbackKZero (smashProjection X Y)
            let p := K.mul (X.val.right × Y.val.right)
              (pullbackKZero ContinuousMap.fst a.val) (pullbackKZero ContinuousMap.snd b.val)
            q (ext a b).val = p ∧
              ∀ c : ReducedKZero (basepoint (smashProduct.obj X Y)),
                q c.val = p → c = ext a b

end ComplexTopologicalKTheory
