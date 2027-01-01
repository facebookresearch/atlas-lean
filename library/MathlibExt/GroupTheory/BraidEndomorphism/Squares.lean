/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidEndomorphism.Permutation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Group

/-!
# Pure squares and characters

Conjugates of one adjacent square generate the pure subgroup. A character of order
two on this subgroup takes the same value on all such conjugates with the same
unordered pair of endpoints. The linking matrices therefore detect every character.
-/

public section

noncomputable section

namespace CoxeterMatrix.ArtinGroup.Braid

open Equiv Subgroup Matrix

variable {n : ℕ}

/-- The pure braid subgroup on `n + 1` strands, for `n > 0`, is normally generated
by the square of the first Artin generator. -/
theorem pure_normal (hn : 0 < n) : (strand n).ker =
    normalClosure {(ArtinGroup.of (CoxeterMatrix.A n) ⟨0, hn⟩) ^ 2} := by
  let a := ArtinGroup.of (CoxeterMatrix.A n)
  let N := normalClosure {a ⟨0, hn⟩ ^ 2}
  let q := QuotientGroup.mk' N
  have hs (i) : q (a i) ^ 2 = 1 := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    obtain ⟨g, hg⟩ := isConj_iff.mp (((generators n).conj hn i).pow 2)
    unfold a
    rw [← hg]
    exact Normal.conj_mem _ (subset_normalClosure (Set.mem_singleton _)) _
  obtain ⟨f, hf⟩ := ((generators n).map q).descend hs
  have gen : closure (Set.range a) = ⊤ := PresentedGroup.closure_range_of _
  have hq : f.comp (strand n) = q := by
    apply MonoidHom.eq_of_eqOn_dense gen
    rintro _ ⟨i, rfl⟩
    rw [MonoidHom.comp_apply, show strand n (a i) = _ from strand_of i, hf]
  apply le_antisymm
  · intro x hx
    apply (QuotientGroup.eq_one_iff (N := N) _).mp
    change q x = 1
    rw [← hq, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · apply normalClosure_le_normal
    rw [Set.singleton_subset_iff]
    simp [MonoidHom.mem_ker, sq]

local notation "B" => ArtinGroup (CoxeterMatrix.A (n + 1))
local notation "S" => Fin (n + 2)
local notation "s" => ArtinGroup.of (CoxeterMatrix.A (n + 1)) (0 : Fin (n + 1))
local notation "π" => strand (n + 1)
local notation "F" => ZMod 2

private theorem pure_induction {motive : B → Prop}
    (gen : ∀ g : B, motive (g * s ^ 2 * g⁻¹)) (one : motive 1)
    (mul : ∀ x y, π x = 1 → π y = 1 → motive x → motive y → motive (x * y))
    (inv : ∀ x, π x = 1 → motive x → motive x⁻¹) {p : B} (hp : π p = 1) : motive p := by
  have he : (π).ker = closure (Group.conjugatesOfSet {s ^ 2}) := pure_normal (Nat.succ_pos n)
  have h : p ∈ (π).ker := hp
  rw [he] at h
  clear hp
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    rw [Set.mem_singleton_iff] at hy
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    rw [hy]
    exact gen g
  | one => exact one
  | mul x y hx hy h₁ h₂ =>
    rw [← he] at hx hy
    exact mul x y hx hy h₁ h₂
  | inv x hx ih => rw [← he] at hx; exact inv x hx ih

private theorem first : π s = swap (0 : S) 1 := by
  rw [strand_of]; rfl

private theorem first_pure : π (s ^ 2) = 1 := by rw [map_pow, first, sq, swap_mul_self]

private theorem first_link (g : B) : link (g * s ^ 2 * g⁻¹) = edge (π g 0) (π g 1) := by
  ext i j
  obtain ⟨i, rfl⟩ := (π g).surjective i
  obtain ⟨j, rfl⟩ := (π g).surjective j
  rw [link_conj g first_pure, link_sq]
  simp only [edge, Matrix.of_apply, pair, (π g).injective.eq_iff]
  rfl

private theorem link_zero : link (1 : B) = 0 := by
  simpa using (link_mul (map_one π) (map_one π)).symm

private theorem link_inverse {p : B} (hp : π p = 1) : link p⁻¹ = link p := by
  apply add_left_cancel (a := link p)
  rw [← link_mul hp (by rw [map_inv, hp, inv_one]), mul_inv_cancel, link_zero]
  ext i j
  simp [CharTwo.add_self_eq_zero]

private theorem shape {p : B} (hp : π p = 1) :
    (∀ i j, link p i j = link p j i) ∧ ∀ i, ∑ j, link p i j = 0 := by
  refine pure_induction (motive := fun x => (∀ i j, link x i j = link x j i) ∧
    ∀ i, ∑ j, link x i j = 0) ?_ ?_ ?_ ?_ hp
  · intro g
    rw [first_link]
    refine ⟨fun i j => mul_comm _ _, fun i => ?_⟩
    have h := (π g).injective.ne Fin.zero_ne_one
    have pe (j : S) : pair (π g 0) (π g 1) j =
        (if j = π g 0 then 1 else 0) + (if j = π g 1 then 1 else 0) := by
      unfold pair
      split_ifs <;> first | simp; done | grind
    simp only [edge, Matrix.of_apply, ← Finset.mul_sum]
    simp_rw [pe]
    simp [Finset.sum_add_distrib, CharTwo.add_self_eq_zero]
  · simp [link_zero]
  · intro x y hx hy h₁ h₂
    rw [link_mul hx hy]
    exact ⟨fun i j => by rw [Matrix.add_apply, Matrix.add_apply, h₁.1 i j, h₂.1 i j], fun i => by
      simp [Finset.sum_add_distrib, h₁.2, h₂.2]⟩
  · intro x hx ih
    rwa [link_inverse hx]

private def shift (g : Perm (Fin n)) : Perm (Fin (n + 1)) := Perm.decomposeFin.symm (0, g)

private theorem shift_swap (a b : Fin n) : shift (swap a b) = swap a.succ b.succ := by
  ext i
  cases i using Fin.cases with
  | zero => simp [shift, swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  | succ j => simp [shift, swap_apply_def, apply_ite Fin.succ]

private theorem shift_mul (a b : Perm (Fin n)) : shift (a * b) = shift a * shift b := by
  ext i
  cases i using Fin.cases <;> simp [shift]

private theorem lift_tail (g : Perm (Fin n)) :
    ∃ x : B, π x = shift (shift g) ∧ Commute x s := by
  cases n with
  | zero =>
    rw [Subsingleton.elim g 1]
    exact ⟨1, by simp [shift]; rfl, Commute.one_left _⟩
  | succ n =>
    have hg := Submonoid.mem_top g
    rw [← Perm.mclosure_swap_castSucc_succ] at hg
    induction hg using Submonoid.closure_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      refine ⟨ArtinGroup.of _ i.succ.succ, ?_, ?_⟩
      · rw [strand_of, shift_swap, shift_swap, Fin.castSucc_succ, Fin.castSucc_succ]
      · exact ((generators _).far _ _ (by simp)).symm
    | one => exact ⟨1, by simp [shift]; rfl, Commute.one_left _⟩
    | mul u v _ _ hu hv =>
      obtain ⟨x, hx, hc⟩ := hu
      obtain ⟨y, hy, hd⟩ := hv
      exact ⟨x * y, by rw [map_mul, hx, hy, shift_mul, shift_mul], hc.mul_left hd⟩

private theorem lift_fixed (g : Perm S) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∃ x : B, π x = g ∧ Commute x s := by
  obtain ⟨⟨a, f⟩, rfl⟩ := Perm.decomposeFin.symm.surjective g
  rw [Perm.decomposeFin_symm_apply_zero] at h0
  subst a
  obtain ⟨⟨b, u⟩, rfl⟩ := Perm.decomposeFin.symm.surjective f
  rw [← Fin.succ_zero_eq_one, Perm.decomposeFin_symm_apply_succ, swap_self,
    Equiv.refl_apply, Perm.decomposeFin_symm_apply_zero, Fin.succ_inj] at h1
  subst b
  exact lift_tail u

private theorem same_label (f : B → F) (hm : ∀ x y, π x = 1 → π y = 1 → f (x * y) = f x + f y)
    (g h : B) (h0 : π g 0 = π h 0) (h1 : π g 1 = π h 1) :
    f (g * s ^ 2 * g⁻¹) = f (h * s ^ 2 * h⁻¹) := by
  obtain ⟨x, hx, hc⟩ := lift_fixed ((π h)⁻¹ * π g) (by simp [h0]) (by simp [h1])
  let y := g * x⁻¹ * h⁻¹
  have hy : π y = 1 := by simp [y, hx, mul_assoc]
  have e : g * s ^ 2 * g⁻¹ * y = y * (h * s ^ 2 * h⁻¹) := by
    unfold y
    rw [show g * s ^ 2 * g⁻¹ * (g * x⁻¹ * h⁻¹) = g * (s ^ 2 * x⁻¹) * h⁻¹ by group,
      (hc.inv_left.pow_right 2).symm.eq]
    group
  have hp (k : B) : π (k * s ^ 2 * k⁻¹) = 1 := by rw [map_mul, map_mul, first_pure]; simp
  apply add_right_cancel (b := f y)
  rw [← hm _ _ (hp _) hy, e, hm _ _ hy (hp _), add_comm]

private def weight (w : S → S → F) (M : Matrix S S F) : F :=
  ∑ i, ∑ j, if i < j then M i j * w i j else 0

private theorem weight_edge (w : S → S → F) {i j : S} (h : i < j) :
    weight w (edge i j) = w i j := by
  have e (a b : S) : (if a < b then edge i j a b * w a b else 0) =
      if a = i then (if b = j then w i j else 0) else 0 := by
    simp only [edge, of_apply, pair]
    split_ifs <;> first | simp; done | grind
  simp [weight, e, Finset.sum_ite_irrel]

private theorem factor (f : B → F) (hm : ∀ x y, π x = 1 → π y = 1 → f (x * y) = f x + f y) :
    ∃ w : S → S → F, ∀ x, π x = 1 → f x = weight w (link x) := by
  classical
  have hw (i j : S) : ∃ z : F, ∀ g : B, π g 0 = i → π g 1 = j → f (g * s ^ 2 * g⁻¹) = z := by
    by_cases he : ∃ g : B, π g 0 = i ∧ π g 1 = j
    · obtain ⟨g, rfl, rfl⟩ := he
      exact ⟨_, fun x h₁ h₂ => same_label f hm x g h₁ h₂⟩
    · exact ⟨0, fun g h₁ h₂ => (he ⟨g, h₁, h₂⟩).elim⟩
  choose w hw using hw
  have h1 : f 1 = 0 := by simpa using (hm _ _ (map_one _) (map_one _)).symm
  refine ⟨w, fun x hx => ?_⟩
  refine pure_induction (motive := fun x => f x = weight w (link x)) ?_ ?_ ?_ ?_ hx
  · intro g
    rw [first_link]
    rcases lt_or_gt_of_ne ((π g).injective.ne Fin.zero_ne_one) with h | h
    · rw [weight_edge w h]; exact hw _ _ _ rfl rfl
    · have he : edge (π g 0) (π g 1) = edge (π g 1) (π g 0) := by
        ext; simp [edge, pair, or_comm]
      rw [he, weight_edge w h]
      have eq := hw (π g 1) (π g 0) (g * s) (by rw [map_mul, first]; simp)
        (by rw [map_mul, first]; simp)
      rwa [show g * s * s ^ 2 * (g * s)⁻¹ = g * s ^ 2 * g⁻¹ by group] at eq
  · simp [h1, link_zero, weight]
  · intro x y hx hy h₁ h₂
    rw [hm _ _ hx hy, h₁, h₂, link_mul hx hy]
    simp [weight, add_mul, ite_add_zero, Finset.sum_add_distrib]
  · intro x hx ih
    have e := hm _ _ hx (show π x⁻¹ = 1 by simp [hx])
    rw [mul_inv_cancel, h1, eq_comm, ← neg_eq_iff_add_eq_zero, CharTwo.neg_eq] at e
    rwa [link_inverse hx, ← e]

private theorem determine (M : Matrix S S F) (b : F)
    (symm : ∀ i j, M i j = M j i) (row : ∑ j, M 0 j = 0)
    (flip : ∀ i j, M (swap 0 1 i) (swap 0 1 j) = M i j) (hit : M 0 1 = 1)
    (cross : ∀ i : Fin n, M 0 i.succ.succ = b)
    (far : ∀ i j : Fin n, M i.succ.succ j.succ.succ = 0) : M = shear b (edge 0 1) := by
  have hdiag : M 0 0 = 1 + b * (n : F) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at row
    simp only [Fin.succ_zero_eq_one, hit, cross, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (n : F)] at row
    rwa [← neg_eq_iff_add_eq_zero, CharTwo.neg_eq] at row
  have hdiag' : M 1 1 = M 0 0 := by simpa using flip 0 0
  have cross' (i : Fin n) : M 1 i.succ.succ = b := by
    rw [← flip, swap_apply_right,
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one i), cross]
  have rev (i : Fin n) : M i.succ.succ 0 = b := (symm _ _).trans (cross i)
  have rev' (i : Fin n) : M i.succ.succ 1 = b := (symm _ _).trans (cross' i)
  ext i j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) j <;>
    simp [shear, edge, pair, Fin.succ_succ_ne_one, (Fin.succ_succ_ne_one _).symm,
      (Fin.succ_ne_zero _).symm, hdiag', hdiag, hit, symm 1 0, cross, cross', rev, rev', far,
      CharTwo.add_self_eq_zero, CharTwo.two_eq_zero]

private theorem first_image (hn : 3 ≤ n) (ψ : B →* B) (hψ : ∀ p, π (ψ p) = π p) :
    ∃ b, link (ψ (s ^ 2)) = shear b (edge 0 1) := by
  let M := link (ψ (s ^ 2))
  have hp : π (ψ (s ^ 2)) = 1 := (hψ _).trans first_pure
  obtain ⟨hs, hr⟩ := shape hp
  have inv (x : B) (hc : Commute x s) (i j) : M (π x i) (π x j) = M i j := by
    have he := link_conj (ψ x) hp i j
    rw [← map_mul, ← map_inv, ← map_mul, (hc.pow_right 2).mul_inv_cancel, hψ] at he
    exact he
  let k : Fin n := ⟨0, by omega⟩
  refine ⟨M 0 k.succ.succ, ?_⟩
  let y := ψ s * s⁻¹
  have hy : π y = 1 := by simp [y, hψ]
  have ht : π (s * y * s⁻¹) = 1 := by simp [hy]
  have eq : M = link y + link (s * y * s⁻¹) + edge 0 1 := by
    have he : ψ (s ^ 2) = y * (s * y * s⁻¹) * s ^ 2 := by rw [map_pow, sq, sq]; unfold y; group
    unfold M
    rw [he, link_mul (by rw [map_mul, hy, ht, one_mul]) first_pure, link_mul hy ht, link_sq]
    rfl
  apply determine M _ hs (hr 0) (by simpa only [first] using inv s (Commute.refl _))
  · have h := link_conj s hy 1 0
    rw [first, swap_apply_right, swap_apply_left] at h
    rw [eq, Matrix.add_apply, Matrix.add_apply, h, (shape hy).1 1 0, CharTwo.add_self_eq_zero]
    simp [edge, pair]
  · intro i
    obtain ⟨x, hx, hc⟩ := lift_tail (swap k i)
    have e := inv x hc 0 k.succ.succ
    rw [hx] at e
    simpa [shift] using e
  · intro i j
    have h := link_conj s hy i.succ.succ j.succ.succ
    rw [first, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one i),
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one j)] at h
    rw [eq, Matrix.add_apply, Matrix.add_apply, h, CharTwo.add_self_eq_zero]
    simp [edge, pair, Fin.succ_succ_ne_one]

private theorem image_formula (hn : 3 ≤ n) (ψ : B →* B) (hψ : ∀ p, π (ψ p) = π p) :
    ∃ b, ∀ x, π x = 1 → link (ψ x) = shear b (link x) := by
  obtain ⟨b, hb⟩ := first_image hn ψ hψ
  refine ⟨b, fun x hx => ?_⟩
  refine pure_induction (motive := fun x => link (ψ x) = shear b (link x)) ?_ ?_ ?_ ?_ hx
  · intro g
    rw [map_mul, map_mul, map_inv, first_link]
    ext i j
    obtain ⟨i, rfl⟩ := (π (ψ g)).surjective i
    obtain ⟨j, rfl⟩ := (π (ψ g)).surjective j
    rw [link_conj _ ((hψ _).trans first_pure), hb, hψ]
    simp [shear, edge, pair]
  · ext i j; simp [link_zero, shear]
  · intro x y hx hy h₁ h₂
    rw [map_mul, link_mul ((hψ _).trans hx) ((hψ _).trans hy), link_mul hx hy,
      shear_add, h₁, h₂]
  · intro x hx ih
    rwa [map_inv, link_inverse ((hψ _).trans hx), link_inverse hx]

private theorem twice (hn : 3 ≤ n) (ψ : B →* B) (hψ : ∀ p, π (ψ p) = π p)
    (x : B) (hx : π x = 1) : link (ψ (ψ x)) = link x := by
  obtain ⟨b, hb⟩ := image_formula hn ψ hψ
  rw [hb _ ((hψ _).trans hx), hb _ hx]
  rcases Nat.even_or_odd (n + 2) with he | ho
  · exact shear_twice (by simpa using he) _ _
  let k : Fin (n + 1) := ⟨2, by omega⟩
  let t := ArtinGroup.of (CoxeterMatrix.A (n + 1)) k
  have ht : π (t ^ 2) = 1 := by simp [t, sq]
  have hc : Commute s t := (generators _).far _ _ (by simp [k])
  have hz : b = 0 := by
    apply disjoint_obstruction ((hψ _).trans first_pure) ((hψ _).trans ht)
      ((hc.pow_left 2 |>.pow_right 2).map ψ) (a := (0 : S)) (c := 1)
      (d := k.castSucc) (e := k.succ) _ _ _ _ ho b
    · rw [hb _ first_pure, link_sq]; rfl
    · rw [hb _ ht, link_sq]
    all_goals simp [k, Fin.ext_iff]
  simp [hz, shear]

/-- On at least five strands, a character of the pure subgroup with target of order two
is trivial if it vanishes on the image of a strand-permutation-preserving endomorphism
restricted to pure braids. -/
theorem characters (hn : 3 ≤ n) (ψ : B →* B) (hψ : ∀ x, π (ψ x) = π x)
    (u : (π).ker →* (π).ker) (hu : ∀ x : (π).ker, (u x : B) = ψ x)
    (Q : Type) [Group Q] (hQ : Nat.card Q = 2) (f : (π).ker →* Q)
    (hf : ∀ x, f (u x) = 1) : ∀ x, f x = 1 := by
  classical
  let e : Q ≃* Multiplicative F := by
    have h := (zmodCyclicMulEquiv (isCyclic_of_prime_card hQ)).symm
    rwa [hQ] at h
  let l : B → F := fun x => if h : π x = 1 then (e (f ⟨x, h⟩)).toAdd else 0
  have hl (x : (π).ker) : l x = (e (f x)).toAdd := dite_eq_left x.property
  have hm (x y) (hx : π x = 1) (hy : π y = 1) : l (x * y) = l x + l y := by
    let a : (π).ker := ⟨x, hx⟩
    let b : (π).ker := ⟨y, hy⟩
    change l ↑(a * b) = l ↑a + l ↑b
    rw [hl, hl, hl, map_mul, map_mul]
    rfl
  obtain ⟨w, hw⟩ := factor l hm
  intro x
  have he : l (u (u x)) = l x := by
    rw [hw _ (u (u x)).property, hw _ x.property, hu, hu, twice hn ψ hψ _ x.property]
  rw [hl, hl, hf] at he
  exact e.injective (Multiplicative.toAdd.injective he.symm)

end CoxeterMatrix.ArtinGroup.Braid
