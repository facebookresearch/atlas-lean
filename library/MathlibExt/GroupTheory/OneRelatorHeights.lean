/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OneRelatorVoltageCover
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-!
# Heights for translates in a one-relator quotient
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
namespace FiniteCovers.Staggered.Orbit

variable {I : Type} {w : Word (Fin 2)}

abbrev charHom (a : I → ℚ) : FreeGroup I →* Multiplicative ℚ :=
  FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (a i))

noncomputable def evaluate (x : FreeGroup I) : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun a := (charHom a x).toAdd
  map_add' a b := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of i => simp [charHom]
    | inv_of i _ => simp [add_comm]
    | mul x y hx hy => simp [hx, hy]; ring
  map_smul' c a := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of i => simp [charHom]
    | inv_of i _ => simp
    | mul x y hx hy => simp [hx, hy, mul_add]

/-- For finitely many variables, killing a finite list of relations suffices for a
rational character to kill a whole subgroup of the free group. -/
theorem finite_relations [Finite I] (K : Subgroup (FreeGroup I)) :
    ∃ R : Finset (FreeGroup I), (∀ x ∈ R, x ∈ K) ∧ ∀ a : I → ℚ,
      (∀ x ∈ R, charHom a x = 1) → ∀ x ∈ K, charHom a x = 1 := by
  classical
  let L (R : Finset (FreeGroup I)) : Submodule ℚ (I → ℚ) := ⨅ x ∈ R, (evaluate x).ker
  let s := {M : Submodule ℚ (I → ℚ) | ∃ R, (∀ x ∈ R, x ∈ K) ∧ M = L R}
  have ne : s.Nonempty := ⟨L ∅, ∅, by simp, rfl⟩
  obtain ⟨M, ⟨R, hR, rfl⟩, hm⟩ := IsArtinian.set_has_minimal s ne
  have mem (S : Finset (FreeGroup I)) (a : I → ℚ) :
      a ∈ L S ↔ ∀ x ∈ S, charHom a x = 1 := by
    simp only [L, Submodule.mem_iInf, LinearMap.mem_ker]
    exact forall_congr' fun x ↦ forall_congr' fun _ ↦ Multiplicative.toAdd.injective.eq_iff
  refine ⟨R, hR, fun a ha x hx ↦ ?_⟩
  let S := insert x R
  have sub : L S ≤ L R := fun b hb ↦ (mem R b).mpr fun y hy ↦
    (mem S b).mp hb y (Finset.mem_insert_of_mem hy)
  have rev : L R ≤ L S := by
    by_contra hn
    exact hm _ ⟨S, by simpa [S, hx] using hR, rfl⟩ ⟨sub, hn⟩
  exact (mem S a).mp (rev ((mem R a).mpr ha)) x (Finset.mem_insert_self _ _)

abbrev letters (T : Finset Fr) := FreeGroup.lift (fun t : T ↦ (t.val : Fr))

theorem cost_letters {T : Finset Fr} {V : Type} (v : Orbit V) (hc : v.Closed T)
    (a : Edge V → ℚ) (x : FreeGroup T) :
    v.pt (letters T x)⁻¹ = v.pt 1 ∧
    (charHom (fun t : T ↦ v.cost a t.val 1) x).toAdd = v.cost a (letters T x) 1 := by
  induction x using FreeGroup.induction_on with
  | one => simp [cost_one]
  | of t => simp [charHom, letters, hc _ t.property]
  | inv_of i ih =>
    rw [map_inv, map_inv, toAdd_inv, ih.2]
    refine ⟨v.closed_inv ih.1, ?_⟩
    have key := v.cost_mul a (letters T (FreeGroup.of i)) (letters T (FreeGroup.of i))⁻¹ 1
    rw [mul_inv_cancel, cost_one, mul_one, v.cost_congr a ih.1] at key
    exact neg_eq_of_add_eq_zero_right key.symm
  | mul u z hu hz =>
    rw [map_mul, map_mul, toAdd_mul, hu.2, hz.2, cost_mul, mul_one,
      v.cost_congr a hu.1]
    exact ⟨v.closed_mul hu.1 hz.1, rfl⟩

theorem character (hw : w ≠ []) (hr : FreeGroup.IsCyclicallyReduced w) (hp : Rootless w)
    (T : Finset Fr) (hne : ∃ t ∈ T, quot w t ≠ 1) :
    ∃ a : T → ℚ, (∃ i, a i ≠ 0) ∧
      ∀ x : FreeGroup T, quot w (letters T x) = 1 → charHom a x = 1 := by
  classical
  by_contra H
  let K := ((quot w).comp (letters T)).ker
  obtain ⟨R, hR, fin⟩ := finite_relations K
  have kill (a : T → ℚ) (ha : ∀ x ∈ R, charHom a x = 1) (i : T) : a i = 0 := by
    by_contra hn
    exact H ⟨a, ⟨i, hn⟩, fin a ha⟩
  obtain ⟨U, _, hU⟩ := finite_witnesses (w := w) (T := R.image (letters T)) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hR x hx)
  have keep : Preserved w U T := by
    intro V v hc hf a ha t ht
    have hn := hU (v.next a) (next_faces hf ha)
    apply kill (fun i : T ↦ v.cost a i.val 1) _ ⟨t, ht⟩
    intro x hx
    apply Multiplicative.toAdd.injective
    rw [(cost_letters v hc a x).2, cost_of_closed (hn _ (Finset.mem_image_of_mem _ hx))]
    rfl
  obtain ⟨t, ht, hn⟩ := hne
  exact hn ((detect hw hr hp keep).1 t ht)

theorem integral_scale [Finite I] (a : I → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ z : ℤ, (n : ℚ) * a i = z := by
  let _ := Fintype.ofFinite I
  let n := ∏ i, (a i).den
  refine ⟨n, Finset.prod_pos fun i _ ↦ (a i).den_pos, ?_⟩
  intro i
  have h : (a i).den ∣ n := Finset.dvd_prod_of_mem (fun j ↦ (a j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := h
  refine ⟨(a i).num * k, ?_⟩
  have he : a i * (a i).den = (a i).num :=
    (eq_div_iff (by exact_mod_cast (a i).den_ne_zero)).mp (a i).num_div_den.symm
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← he]
  ring

/-- A character of a subgroup, specified on generators and annihilating the relations,
induces integral heights on each right coset after clearing denominators. -/
theorem coset_heights {G : Type} [Group G] [Finite I] (ρ : FreeGroup I →* G)
    (a : I → ℚ) (ha : ∃ i, a i ≠ 0) (hk : ∀ x, ρ x = 1 → charHom a x = 1) :
    ∃ c : G → ℤ, ∃ d : I → ℤ, (∃ i, d i ≠ 0) ∧
      ∀ i x, c (ρ (FreeGroup.of i) * x) = d i + c x := by
  classical
  let p : G → Quotient (QuotientGroup.rightRel ρ.range) := Quotient.mk _
  have lift (x : G) : ∃ u, ρ u = x * (p x).out⁻¹ := by
    have eq : p (p x).out = p x := Quotient.out_eq _
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact eq)
  choose s hs using lift
  have value (i : I) (x : G) :
      (charHom a (s (ρ (FreeGroup.of i) * x))).toAdd = a i + (charHom a (s x)).toAdd := by
    let u := FreeGroup.of i
    have eq : p x = p (ρ u * x) := Quotient.sound (QuotientGroup.rightRel_apply.mpr
      ⟨u, by simp⟩)
    have e : ρ (s (ρ u * x)) = ρ (u * s x) := by
      rw [hs, map_mul, hs, eq, mul_assoc]
    have hh := hk (s (ρ u * x) * (u * s x)⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel])
    rw [map_mul, map_inv, mul_inv_eq_one] at hh
    change (charHom a (s (ρ u * x))).toAdd = _
    rw [hh, map_mul, toAdd_mul]
    simp [u, charHom]
  obtain ⟨n, hn, h⟩ := integral_scale a
  choose d hd using h
  refine ⟨fun x ↦ ⌊(n : ℚ) * (charHom a (s x)).toAdd⌋, d, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := ha
    refine ⟨i, fun e ↦ ?_⟩
    have nonzero := mul_ne_zero (show (n : ℚ) ≠ 0 by exact_mod_cast hn.ne') hi
    exact nonzero ((hd i).trans (by simp [e]))
  · intro i x
    simp only [value, mul_add, hd, Int.floor_intCast_add]

theorem heights (hw : w ≠ []) (hr : FreeGroup.IsCyclicallyReduced w) (hp : Rootless w) :
    HasHeights (PresentedGroup ({FreeGroup.mk w} : Set Fr)) := by
  classical
  intro S hS
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hS
  let G := PresentedGroup ({FreeGroup.mk w} : Set Fr)
  choose rep hrep using PresentedGroup.mk_surjective ({FreeGroup.mk w} : Set Fr)
  let f (s : G) := rep (s * x⁻¹)
  let T := S.image f
  have hf (s : G) : quot w (f s) = s * x⁻¹ := hrep _
  have hn : ∃ t ∈ T, quot w t ≠ 1 := by
    refine ⟨f y, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [hf, Ne, mul_inv_eq_one]
    exact hxy.symm
  obtain ⟨a, ha, hk⟩ := character hw hr hp T hn
  let ρ := (quot w).comp (letters T)
  obtain ⟨c, d, ⟨i, hi⟩, hc⟩ := coset_heights ρ a ha hk
  let D (s : G) := c s - c x
  have delta (s : G) (hs : s ∈ S) (z : G) :
      c (s * z) = d ⟨f s, Finset.mem_image_of_mem f hs⟩ + c (x * z) := by
    have e : ρ (FreeGroup.of ⟨f s, Finset.mem_image_of_mem f hs⟩) = s * x⁻¹ := by
      rw [MonoidHom.comp_apply, letters, FreeGroup.lift_apply_of]
      exact hf s
    rw [← hc, e, mul_assoc, inv_mul_cancel_left]
  have val (s : G) (hs : s ∈ S) : D s = d ⟨f s, Finset.mem_image_of_mem f hs⟩ := by
    simpa [D, sub_eq_iff_eq_add] using delta s hs 1
  refine ⟨c, D, fun z ↦ c (x * z), fun s hs z ↦ by rw [val s hs, delta s hs], ?_⟩
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp i.property
  have hne : D s ≠ D x := by
    have eq : (⟨f s, Finset.mem_image_of_mem f hs⟩ : T) = i := Subtype.ext he
    rw [val s hs, eq, show D x = 0 by simp [D]]
    exact hi
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨s, hs, x, hx, h⟩
  · exact ⟨x, hx, s, hs, h⟩

end FiniteCovers.Staggered.Orbit
end MathlibExt.GroupTheory.OneRelatorPowerResiduallyFiniteKourovka8Problem68Wanted
