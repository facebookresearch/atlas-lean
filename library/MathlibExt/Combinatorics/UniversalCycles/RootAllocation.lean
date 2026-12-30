/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Packing
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators

/-!
# Distributing vertex degree demand over cycle columns
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **One root per array cell.** Let $H$ be a finite family of $k$-sets, where $k>0$, $|H|=2km$,
and every vertex degree is divisible by $k$. Each of the $2km$ cells of an $m$ by $2k$ array can
be assigned one vertex from the union of $H$. Across all cells, each vertex $x$ occurs exactly
$\deg_H(x)/k$ times. When $m=0$ the array and $H$ are empty.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: degree balancing; incidence allocation for tight cycles)][glockKuhnLoOsthus2023]. -/
public theorem allocate_cycle_roots {V : Type*} [DecidableEq V] {k m : ℕ} (hk : 0 < k)
    (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = k) (hc : H.card = m * (2 * k))
    (hd : ∀ x, k ∣ (H.filter (x ∈ ·)).card) :
    ∃ root : (Fin m × Fin (2 * k)) → V, (∀ j, root j ∈ H.biUnion id) ∧
      ∀ x, k * (Finset.univ.filter fun j ↦ root j = x).card = (H.filter (x ∈ ·)).card := by
  classical
  let D := H.biUnion id
  let deg := fun x : V ↦ (H.filter (x ∈ ·)).card
  let slots := (v : ↥D) × Fin (deg v / k)
  have counts := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := H) (t := D) (fun e x ↦ x ∈ e)
  have above (e : Finset V) (he : e ∈ H) : D.bipartiteAbove (fun e x ↦ x ∈ e) e = e := by
    ext x
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e, he, hx⟩, hx⟩⟩
  have sumdeg : (∑ x ∈ D, deg x) = H.card * k := by
    calc
      _ = ∑ e ∈ H, (D.bipartiteAbove (fun e x ↦ x ∈ e) e).card := counts.symm
      _ = ∑ _e ∈ H, k := Finset.sum_congr rfl fun e he ↦
        (congrArg Finset.card (above e he)).trans (hH e he)
      _ = _ := by simp
  have size : Fintype.card slots = H.card := by
    apply Nat.eq_of_mul_eq_mul_right hk
    change Fintype.card ((v : ↥D) × Fin (deg v / k)) * k = _
    have cancel (v : ↥D) : deg v / k * k = deg v := Nat.div_mul_cancel (hd v)
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Finset.sum_mul, cancel]
    simpa only [← Finset.sum_attach D deg, Finset.attach_eq_univ] using sumdeg
  let E : (Fin m × Fin (2 * k)) ≃ slots := Fintype.equivOfCardEq (by simp [size, hc])
  let root (i : Fin m × Fin (2 * k)) : V := (E i).1.val
  refine ⟨root, fun i ↦ (E i).1.property, ?_⟩
  intro x
  by_cases hx : x ∈ D
  · let S := Finset.univ.filter fun j ↦ root j = x
    let f (j : ↥S) : Fin (deg x / k) := Fin.cast (congrArg (fun a ↦ deg a / k)
      ((Finset.mem_filter.mp j.property).2)) (E j.val).2
    let g (z : Fin (deg x / k)) := E.symm ⟨⟨x, hx⟩, z⟩
    have mem (z : Fin (deg x / k)) : g z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp [g, root]⟩
    have onto : Function.Surjective f := fun j ↦ ⟨⟨g j, mem j⟩,
      Fin.ext (congrArg (fun z : slots ↦ z.2.val) (E.apply_symm_apply ⟨⟨x, hx⟩, j⟩))⟩
    have inj : Function.Injective f := by
      intro i j he
      apply Subtype.ext
      apply E.injective
      have hi : (E i.val).1.val = x := (Finset.mem_filter.mp i.property).2
      have hj : (E j.val).1.val = x := (Finset.mem_filter.mp j.property).2
      apply Sigma.ext (Subtype.ext (hi.trans hj.symm))
      have eq : (E i.val).2.val = (E j.val).2.val := congrArg Fin.val he
      exact (Fin.heq_ext_iff (congrArg (fun a ↦ deg a / k) (hi.trans hj.symm))).mpr eq
    have hh := Fintype.card_of_bijective ⟨inj, onto⟩
    change k * S.card = deg x
    rw [show S.card = deg x / k by simpa only [Fintype.card_coe, Fintype.card_fin] using hh,
      Nat.mul_div_cancel' (hd x)]
  · have h1 : (Finset.univ.filter fun i ↦ root i = x) = ∅ := Finset.filter_eq_empty_iff.mpr
      fun i _ eq ↦ hx (eq ▸ (E i).1.property)
    have h2 : H.filter (x ∈ ·) = ∅ := Finset.filter_eq_empty_iff.mpr
      fun e he hx' ↦ hx (Finset.mem_biUnion.mpr ⟨e, he, hx'⟩)
    simp [h1, h2]

end MathlibExt.Combinatorics.UniversalCycles
