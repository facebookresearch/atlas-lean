/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.OrderCutCode
public import MathlibExt.GroupTheory.FreeGroup.Diagonal
public import MathlibExt.GroupTheory.FreeGroup.OrderCarrier

/-!
# Restriction of cut codes to a subgroup

A partial map pulls back along an injection wherever its value belongs to the image. If a
subgroup image contains an order-dense sequence, each increasing bijection of the image has a
cut code whose pullback preserves the subgroup. With a finite-prefix neighborhood basis, each
defined output coordinate of a dense-image code is locally constant on its domain.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (§2, pp. 389–390)][hollandMeklerShelah1985].
-/

open Set
namespace MathlibExt.GroupTheory.FreeGroupOrderCarrier

open PiNat (cylinder)

/-- **Restriction of a partial map to an embedding.** At $x$ the restriction returns a point
whose image is the value at the image of $x$, or no point when that value is absent from the
image. -/
public noncomputable def pull {X Y : Type*} (e : X → Y) (f : Y → Option Y) (x : X) : Option X :=
  open Classical in if h : ∃ z, f (e x) = some (e z) then some h.choose else none

/-- **Value of a pullback along an injection.** For an injective map $e$, the pullback of $f$
has value $z$ at $x$ exactly when $f$ has value $e(z)$ at $e(x)$. -/
public theorem pull_spec {X Y : Type*} {e : X → Y} (he : Function.Injective e)
    {f : Y → Option Y} {x z : X} : pull e f x = some z ↔ f (e x) = some (e z) := by
  classical
  by_cases h : ∃ y, f (e x) = some (e y)
  · rw [pull,dite_eq_left h,Option.some_inj]
    exact ⟨fun eq ↦ eq ▸ h.choose_spec, fun eq ↦ he (Option.some_injective _
      (h.choose_spec.symm.trans eq))⟩
  · rw [pull,dite_eq_right h]
    constructor
    · intro eq
      cases eq
    · exact fun hz ↦ (h ⟨z,hz⟩).elim

/-- **Coding a subgroup order automorphism.** If a subgroup image contains a dense sequence,
every increasing bijection on the image has a countable cut code. Pulling that code back through
the embedding preserves the original subgroup, including the inverse-image condition. -/
public theorem represents_automorphism {X Y : Type*} [Group X] [Group Y] [LinearOrder Y]
    (e : X →* Y) (he : Function.Injective e) (G : Subgroup X) (d : ℕ → Y)
    (hd : ∀ a b : Y, a < b → ∃ n, d n ∈ Ioo a b) (hs : ∀ n, d n ∈ G.map e)
    (t : G.map e ≃o G.map e) : ∃ f : ℕ → Y, (∀ a b, a < b → ∃ n, f n ∈ Ioo a b) ∧
      (∀ x : G.map e, OrderCutCode.value d f x.val = some (t x).val) ∧
      FreeGroupDiagonal.Preserves (pull e (OrderCutCode.value d f)) G := by
  obtain ⟨f,hf,ht⟩ := OrderCutCode.exists_code hd (G.map e : Set Y) hs t
  refine ⟨f,hf,ht,?_,?_⟩
  · intro x hx
    let z : G.map e := ⟨e x,x,hx,rfl⟩
    obtain ⟨y,hy,hey⟩ := (t z).property
    exact ⟨y,hy,(pull_spec he).mpr ((ht z).trans (congrArg some hey.symm))⟩
  · intro x y hxy hy
    let z : G.map e := ⟨e y,y,hy,rfl⟩
    obtain ⟨w,hw,hew⟩ := (t.symm z).property
    have him : OrderCutCode.value d f (e w) = some (e y) := by
      simpa only [hew,OrderIso.apply_symm_apply] using ht (t.symm z)
    have heq := OrderCutCode.value_inj_of_eq_some hd hf ((pull_spec he).mp hxy) him
    exact he heq ▸ hw

/-- **Local coordinate control.** On a linear order with the finite-prefix neighborhood basis,
a dense-image cut code has each of its defined output coordinates locally constant on its domain. -/
public theorem code_coordinate_control (o : LinearOrder Carrier) {d f : ℕ → Carrier}
    (hf : ∀ a b : Carrier, a < b → ∃ n, f n ∈ Ioo a b)
    (outer : ∀ m p, ∃ a b : Carrier, a < p ∧ p < b ∧ ∀ q, a < q → q < b → q ∈ cylinder p m)
    (inner : ∀ a p b : Carrier, a < p → p < b → ∃ m, ∀ q, q ∈ cylinder p m → a < q ∧ q < b)
    (x y : Carrier) (h : OrderCutCode.value d f x = some y) (n : ℕ) :
    ∃ k, ∀ z w, z ∈ cylinder x k → OrderCutCode.value d f z = some w → y n = w n := by
  obtain ⟨u,v,hu,hv,huv⟩ := outer (n+1) y
  obtain ⟨a,b,hx,ht⟩ := OrderCutCode.trap hf ((OrderCutCode.value_eq_some_iff hf).mp h) hu hv
  obtain ⟨k,hk⟩ := inner a x b hx.1 hx.2
  refine ⟨k,fun z w hz hw ↦ ?_⟩
  have h' := ht z (hk z hz) w ((OrderCutCode.value_eq_some_iff hf).mp hw)
  exact (huv w h'.1 h'.2 n (Nat.lt_succ_self _)).symm

end MathlibExt.GroupTheory.FreeGroupOrderCarrier
