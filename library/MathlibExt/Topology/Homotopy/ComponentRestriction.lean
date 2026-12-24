/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Subpath

/-!
# Restricting homotopy equivalences to components

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, Exercise 12, printed p. 19.
-/

public noncomputable section

open Set

namespace ContinuousMap.HomotopyEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma joinedLeft (e : X ≃ₕ Y) (x : X) : Joined (e.symm (e x)) x :=
  ⟨e.left_inv.some.evalAt x⟩

private lemma joined_iff (e : X ≃ₕ Y) (x x' : X) : Joined (e x) (e x') ↔ Joined x x' :=
  ⟨fun h => ((joinedLeft e x).symm.trans (h.map e.symm.continuous)).trans (joinedLeft e x'),
    fun h => h.map e.continuous⟩

/-- **Pulling back the corresponding path component.**
For a homotopy equivalence $e:X\to Y$ and $x\in X$, the preimage under $e$ of the path
component of $e(x)$ is exactly the path component of $x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the component bijections and
restrictions. The inverse-image equality is derived here. -/
lemma preimage_pathComponent (e : X ≃ₕ Y) (x : X) :
    e ⁻¹' pathComponent (e x) = pathComponent x := by
  ext y; exact e.joined_iff x y

/-- **Pulling back the corresponding connected component.**
For a homotopy equivalence $e:X\to Y$ and $x\in X$, the preimage under $e$ of the connected
component of $e(x)$ is exactly the connected component of $x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the component bijections and
restrictions. The inverse-image equality is derived here. -/
lemma preimage_connectedComponent (e : X ≃ₕ Y) (x : X) :
    e ⁻¹' connectedComponent (e x) = connectedComponent x := by
  ext z; refine ⟨fun hz => ?_, fun hz => e.continuous.mapsTo_connectedComponent x hz⟩
  have h := e.symm.continuous.mapsTo_connectedComponent (e x) hz
  have eq (u : X) : connectedComponent (e.symm (e u)) = connectedComponent u :=
    connectedComponent_eq (pathComponent_subset_component _ (joinedLeft e u))
  exact connectedComponent_eq_iff_mem.mp
    ((eq z).symm.trans ((connectedComponent_eq h).symm.trans (eq x)))

-- A homotopy ending at the identity can be restricted whenever the subset contains
-- the entire path component of each of its points.
private def restrictTrack {f : C(X, X)} (H : f.Homotopy (.id X)) (s : Set X)
    (hs : ∀ ⦃x y⦄, x ∈ s → Joined x y → y ∈ s) (F : C(s, s)) (hF : ∀ x, (F x).val = f x) :
    F.Homotopy (.id s) where
  toFun q := ⟨H (q.1, q.2.val), hs q.2.property ⟨((H.evalAt q.2.val).subpath 1 q.1).cast
    (H.apply_one q.2.val).symm rfl⟩⟩
  continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext ((H.apply_zero x.val).trans (hF x).symm)
  map_one_left x := Subtype.ext (H.apply_one x.val)

/-- **Restricting a homotopy equivalence over a union of path components.**
If $e:X\to Y$ is a homotopy equivalence and $B$ contains the path component of each of its
points, the restriction $e^{-1}(B)\to B$ is a homotopy equivalence. Its inverse is the
restriction of the given homotopy inverse. The subset need not be open or closed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the componentwise restriction
problem. The statement for arbitrary unions of path components is derived here. -/
def restrictUnion (e : X ≃ₕ Y) (B : Set Y) (hB : ∀ ⦃y z⦄, y ∈ B → Joined y z → z ∈ B) :
    (e ⁻¹' B) ≃ₕ B := by
  let f := e.toFun.restrictPreimage B
  let g : C(B, e ⁻¹' B) := ⟨fun y => ⟨e.symm y, hB y.property (joinedLeft e.symm y).symm⟩,
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨f, g, ⟨restrictTrack e.left_inv.some _ (fun {_ _} hx h => hB hx (h.map e.continuous))
    (g.comp f) (fun _ => rfl)⟩, ⟨restrictTrack e.right_inv.some _ hB (f.comp g) (fun _ => rfl)⟩⟩

lemma restrictUnion_apply (e : X ≃ₕ Y) (B : Set Y) (hB) (x : e ⁻¹' B) :
    ((e.restrictUnion B hB) x).val = e x := by rfl

lemma restrictUnion_symm_apply (e : X ≃ₕ Y) (B : Set Y) (hB) (y : B) :
    ((e.restrictUnion B hB).symm y).val = e.symm y := by rfl

/-- **Homotopy equivalence of corresponding path components.**
For a homotopy equivalence $e:X\to Y$ and $x\in X$, restricting the forward and inverse
maps gives a homotopy equivalence between the path components of $x$ and $e(x)$, each
with its subspace topology.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 12, p. 19. -/
def onPathComponent (e : X ≃ₕ Y) (x : X) : pathComponent x ≃ₕ pathComponent (e x) :=
  (Homeomorph.setCongr (e.preimage_pathComponent x).symm).toHomotopyEquiv.trans
    (e.restrictUnion _ (fun {_ _} (hu : Joined (e x) _) h => hu.trans h))

lemma onPathComponent_apply (e : X ≃ₕ Y) (x : X) (z : pathComponent x) :
    (e.onPathComponent x z).val = e z := by rfl

lemma onPathComponent_symm_apply (e : X ≃ₕ Y) (x : X) (z : pathComponent (e x)) :
    ((e.onPathComponent x).symm z).val = e.symm z := by rfl

/-- **Homotopy equivalence of corresponding connected components.**
For a homotopy equivalence $e:X\to Y$ and $x\in X$, the map on the connected component
of $x$ obtained by restricting $e$ is a homotopy equivalence to the connected
component of $e(x)$ with its subspace topology.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 12, p. 19. -/
def onConnectedComponent (e : X ≃ₕ Y) (x : X) : connectedComponent x ≃ₕ connectedComponent (e x) :=
  (Homeomorph.setCongr (e.preimage_connectedComponent x).symm).toHomotopyEquiv.trans
    (e.restrictUnion _ (fun {u _} hu h => (connectedComponent_eq hu).symm ▸
      pathComponent_subset_component u h))

lemma onConnectedComponent_apply (e : X ≃ₕ Y) (x : X) (z : connectedComponent x) :
    (e.onConnectedComponent x z).val = e z := by rfl

lemma onConnectedComponent_symm_apply (e : X ≃ₕ Y) (x : X) (z : connectedComponent (e x)) :
    ((e.onConnectedComponent x).symm z).val = e.symm z := by rfl

/-- **Coincidence of the two components at a point is invariant under homotopy equivalence.**
For a homotopy equivalence $e:X\to Y$ and $x\in X$, the path component of $x$ is its
connected component if and only if the corresponding components coincide at $e(x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 12, p. 19, poses the everywhere-coincidence
conclusion. The pointwise equivalence is derived here. -/
theorem components_coincide_at_iff (e : X ≃ₕ Y) (x : X) :
    pathComponent (e x) = connectedComponent (e x) ↔ pathComponent x = connectedComponent x := by
  constructor
  · intro h; rw [← e.preimage_pathComponent x, ← e.preimage_connectedComponent x, h]
  · intro h; apply Subset.antisymm (pathComponent_subset_component _)
    intro y hy
    have he : e.symm y ∈ connectedComponent x := by
      have hs := e.symm.continuous.mapsTo_connectedComponent (e x) hy
      exact connectedComponent_eq (pathComponent_subset_component _ (joinedLeft e x)) ▸ hs
    have hj : e.symm y ∈ pathComponent x := h.symm ▸ he
    exact (hj.map e.continuous).trans (joinedLeft e.symm y)

/-- **Coincidence of connected and path components is a homotopy-type invariant.**
All connected components of one space are path components if and only if the same is true
of a homotopy equivalent space.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 12, p. 19. -/
theorem components_coincide_iff (e : X ≃ₕ Y) :
    (∀ x : X, pathComponent x = connectedComponent x) ↔
      ∀ y : Y, pathComponent y = connectedComponent y :=
  ⟨fun h y => (e.symm.components_coincide_at_iff y).mp (h _),
    fun h x => (e.components_coincide_at_iff x).mp (h _)⟩

end ContinuousMap.HomotopyEquiv
