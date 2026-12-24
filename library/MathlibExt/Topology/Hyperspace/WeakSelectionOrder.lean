/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! # Orders from continuous choices between two points -/

public noncomputable section

open Set TopologicalSpace Topology Function

namespace VietorisSelection

variable {X : Type*} [t : TopologicalSpace X]

/-- **Continuous weak selection in binary form.**

A continuous map on the square of a space is a weak selection if it is symmetric and its
value on each pair is one of the two arguments. Repeating a point selects that point.

Source: E. Michael's weak-selection relation as described in V. Gutev, [*Extension of
Hyperspace Selections*](https://arxiv.org/pdf/2310.19085v2),
arXiv:2310.19085v2 (2024), §2, p. 3. Here an unordered
pair is presented by its two entries, with repetitions allowed. -/
@[expose]
def Weak (s : C(X × X, X)) : Prop :=
  (∀ x y, s (x, y) = s (y, x)) ∧ ∀ x y, s (x, y) = x ∨ s (x, y) = y

variable {s : C(X × X, X)}

private lemma transitive [T2Space X] [PreconnectedSpace X] (h : Weak s) (a b c : X)
    (hab : s (a, b) = a) (hbc : s (b, c) = b) : s (a, c) = a := by
  by_contra neg
  have hca : s (c, a) = c := (h.1 c a).trans ((h.2 a c).resolve_left neg)
  have ne : b ≠ c := by rintro rfl; exact neg hab
  let U := {z : X | s (c, z) = c ∧ s (z, b) = z}
  have closed : IsClosed U := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_id)
  have eq : U = {z : X | s (c, z) ≠ z ∧ s (z, b) ≠ b} := by
    ext z; change (_ ∧ _) ↔ (_ ∧ _); constructor
    · rintro ⟨hc,hb⟩; constructor
      · intro e; have ez := hc.symm.trans e; subst z
        exact ne (hbc.symm.trans ((h.1 b c).trans hb))
      · intro e; have ez := hb.symm.trans e; subst z; exact ne (hbc.symm.trans ((h.1 b c).trans hc))
    · rintro ⟨p,q⟩; exact ⟨(h.2 c z).resolve_right p,(h.2 z b).resolve_right q⟩
  have op : IsOpen U := eq ▸ (isOpen_ne_fun (by fun_prop) continuous_id).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have all := (show IsClopen U from ⟨closed,op⟩).eq_univ ⟨a,hca,hab⟩
  have hb : b ∈ U := all ▸ mem_univ b
  exact ne (hbc.symm.trans ((h.1 b c).trans hb.1))

/-- **A weak selection orders a connected Hausdorff space.**

For a continuous weak selection $s$ on a connected Hausdorff space the rule
$x\le y$ if $s(x, y)=x$ defines a linear order. Its strict upper and lower rays are open in
the original space. In the compact case the resulting order topology is the given topology.

Source: Classical Michael–Eilenberg theorem, as reported by V. Gutev, [*Extension of
Hyperspace Selections*](https://arxiv.org/pdf/2310.19085v2),
arXiv:2310.19085v2 (2024), §2, Theorem 2.2, p. 4:
Gutev cites Michael, Lemma 7.2, and attributes uniqueness up to reversal to Eilenberg.
The compatibility conclusion here is the compact connected specialization. -/
theorem induced_order [T2Space X] [PreconnectedSpace X] (h : Weak s) :
    ∃ _o : LinearOrder X, (∀ x y, x ≤ y ↔ s (x, y) = x) ∧
      t ≤ Preorder.topology X ∧ (CompactSpace X → OrderTopology X) := by
  classical
  let o : LinearOrder X := {
    le := fun x y ↦ s (x, y) = x
    le_refl := fun x ↦ (h.2 x x).elim id id
    le_trans := transitive h
    le_antisymm := fun x y p q ↦ p.symm.trans ((h.1 x y).trans q)
    le_total := fun x y ↦ (h.2 x y).imp_right fun e ↦ (h.1 y x).trans e
    toDecidableLE := fun _ _ ↦ Classical.propDecidable _ }
  have rays (x : X) : IsOpen (Ioi x) ∧ IsOpen (Iio x) := by
    have hi : Ioi x = {y | s (y, x) ≠ y} := by ext y; exact lt_iff_not_ge (a := x) (b := y)
    have hl : Iio x = {y | s (x, y) ≠ x} := by ext y; exact lt_iff_not_ge (a := y) (b := x)
    rw [hi,hl]; exact ⟨isOpen_ne_fun (by fun_prop) continuous_id,
      isOpen_ne_fun (by fun_prop) continuous_const⟩
  have le : t ≤ Preorder.topology X := by
    apply le_generateFrom; rintro _ ⟨x,rfl | rfl⟩; exacts [(rays x).1,(rays x).2]
  refine ⟨o,fun _ _ ↦ Iff.rfl,le,fun hc ↦ ⟨le.antisymm ?_⟩⟩
  let t' := Preorder.topology X
  have ht : @T2Space X t' := by
    let : TopologicalSpace X := t'; have : OrderTopology X := ⟨rfl⟩; infer_instance
  apply continuous_id_iff_le.mp
  exact @Continuous.continuous_symm_of_equiv_compact_to_t2 X X t t' hc ht (Equiv.refl X)
    (continuous_id_iff_le.mpr le)

/-- **A fixed-point-free involution obstructs continuous pair selection.**

If a nonempty connected Hausdorff space admits a continuous weak selection, every continuous
involution on the space has a fixed point. Neither compactness nor metrizability is assumed.

Source: Obstruction derived here in the setting of weak selections defined in V. Gutev,
[*Extension of Hyperspace Selections*](https://arxiv.org/pdf/2310.19085v2),
arXiv:2310.19085v2 (2024), §2, p. 3. -/
theorem involution_fixed [T2Space X] [ConnectedSpace X] (h : Weak s) (f : C(X, X))
    (hf : Involutive f) : ∃ x, f x = x := by
  by_contra! hn
  let A := {x : X | s (x, f x) = x}
  have eq : A = {x : X | s (x, f x) ≠ f x} := by
    ext x; exact ⟨fun he e ↦ hn x (e.symm.trans he),fun he ↦ (h.2 x _).resolve_right he⟩
  have cl : IsClopen A := ⟨isClosed_eq (by fun_prop) continuous_id,
    eq ▸ isOpen_ne_fun (by fun_prop) f.continuous⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have flip (y : X) : f y ∈ A ↔ y ∉ A := by
    change s (f y, f (f y)) = f y ↔ _; rw [hf y,h.1 (f y) y]
    change _ ↔ s (y, f y) ≠ y
    exact ⟨fun he e ↦ hn y (he.symm.trans e),fun e ↦ (h.2 y _).resolve_left e⟩
  rcases isClopen_iff.mp cl with e | e <;> simpa [e] using flip x

end VietorisSelection
