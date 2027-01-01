/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ArtinGroup.LawrenceKrammer.Faithfulness
public import MathlibExt.GroupTheory.BraidRoots.Internal.Cancellation
public import MathlibExt.GroupTheory.BraidGroupShared
import MathlibExt.GroupTheory.FreeGroup.BoundedCancellation
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# The action of the braid group on a free group

The action `act` of the braid group on the free group by Artin's formulas. Braids act by increasing
automorphisms with bounded cancellation, and they fix the product `bd` of all generators.
-/

public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup.Internal (standardGenerator braid_adjacent braid_far)

/-- The left strand of a braid generator. -/
abbrev lo {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩

/-- The right strand of a braid generator. -/
abbrev up {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩

/-- The two strands of a braid generator are different. -/
private theorem lo_ne_up {n : ℕ} (i : Fin (n - 1)) : lo i ≠ up i := by
  intro h; have := congrArg Fin.val h; simp at this

private theorem aut_ext {n : ℕ} {f g : MulAut (Fr n)} (h : ∀ k, f (of k) = g (of k)) : f = g := by
  have : f.toMonoidHom = g.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MulEquiv.ext (fun x => DFunLike.congr_fun this x)

/-- For distinct `i, j, k`, the twists at `i, j` and `j, k` satisfy the braid relation. -/
private theorem tw_braid {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (tw hij : MulAut (Fr n)) * tw hjk * tw hij = tw hjk * tw hij * tw hjk := by
  apply aut_ext
  intro l
  simp only [MulAut.mul_apply]
  by_cases h₁ : l = i
  · subst h₁
    simp [tw_of, hij, hik, hij.symm, hjk.symm, hik.symm, mul_assoc]
  by_cases h₂ : l = j
  · subst h₂
    simp [tw_of, hij, hik, hij.symm, hjk.symm, hik.symm]
  by_cases h₃ : l = k
  · subst h₃
    simp [tw_of, hij, hik, hij.symm, hjk.symm, hik.symm]
  simp [tw_of, h₁, h₂, h₃]

/-- The automorphisms of generators on disjoint strands commute. -/
private theorem tw_far {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (h₁ : i ≠ k)
    (h₂ : i ≠ l)
    (h₃ : j ≠ k) (h₄ : j ≠ l) :
    (tw hij : MulAut (Fr n)) * tw hkl = tw hkl * tw hij := by
  apply aut_ext
  intro m
  simp only [MulAut.mul_apply]
  by_cases p₁ : m = i
  · subst p₁
    simp [tw_of, h₁, h₂, h₃, h₄]
  by_cases p₂ : m = j
  · subst p₂
    simp [tw_of, h₁, h₂, h₃, h₄, hij.symm]
  by_cases p₃ : m = k
  · subst p₃
    simp [tw_of, h₁.symm, h₂.symm, h₃.symm, h₄.symm]
  by_cases p₄ : m = l
  · subst p₄
    simp [tw_of, h₁.symm, h₂.symm, h₃.symm, h₄.symm, p₃]
  simp [tw_of, p₁, p₂, p₃, p₄]

/-- If `s` satisfies the braid relations, it sends every Artin relator to `1`. -/
private theorem braid_relations {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (h₁ : ∀ i j : Fin (n - 1), i.val + 1 = j.val → s i * s j * s i = s j * s i * s j)
    (h₂ : ∀ i j : Fin (n - 1), i.val + 1 < j.val → s i * s j = s j * s i) :
    ∀ r ∈ (CoxeterMatrix.A (n - 1)).artinRelationsSet, FreeGroup.lift s r = 1 := by
  rintro r ⟨i, j, hij, _, rfl⟩
  simp only [CoxeterMatrix.artinRelation, _root_.map_mul, _root_.map_inv,
    CoxeterMatrix.map_alternatingWord, FreeGroup.lift_apply_of, mul_inv_eq_one]
  change CoxeterMatrix.alternatingWord (s i) (s j)
      (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) =
    CoxeterMatrix.alternatingWord (s j) (s i)
      (if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2)
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  simp only [hij, ite_false]
  by_cases hji : j.val + 1 = i.val
  · simp only [hji, true_or, ite_true, CoxeterMatrix.alternatingWord, mul_one]
    simpa only [mul_assoc] using (h₁ j i hji).symm
  · by_cases hij' : i.val + 1 = j.val
    · simp only [hij', or_true, ite_true, CoxeterMatrix.alternatingWord, mul_one]
      simpa only [mul_assoc] using h₁ i j hij'
    · simp only [hji, hij', or_self, ite_false, CoxeterMatrix.alternatingWord, mul_one]
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact h₂ i j (by omega)
      · exact (h₂ j i (by omega)).symm

/-- The homomorphism with values `s` on the generators, if `s` satisfies the braid relations. -/
def braidLift {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (h₁ : ∀ i j : Fin (n - 1), i.val + 1 = j.val → s i * s j * s i = s j * s i * s j)
    (h₂ : ∀ i j : Fin (n - 1), i.val + 1 < j.val → s i * s j = s j * s i) : BraidGroup n →* G :=
  PresentedGroup.toGroup (braid_relations s h₁ h₂)

/-- The braid generator crossing the strands `k` and `k + 1`, or `1` when there is none. -/
abbrev sg (n k : ℕ) : BraidGroup n := standardGenerator n k

private theorem sg_of {n k : ℕ} (hk : k < n - 1) :
    sg n k = CoxeterMatrix.ArtinGroup.of _ ⟨k, hk⟩ := dite_eq_left hk

/-- For `s` satisfying the braid relations and `k < n - 1`, `braidLift s` sends `sg n k` to `s` at
`k`. -/
theorem braidLift_sg {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G) (h₁) (h₂) {k : ℕ}
    (hk : k < n - 1) : braidLift s h₁ h₂ (sg n k) = s ⟨k, hk⟩ := by
  rw [sg_of hk]
  exact PresentedGroup.toGroup.of _

private theorem sg_eq_one {n k : ℕ} (hk : ¬ k < n - 1) : sg n k = 1 :=
  dite_eq_right hk

/-- A property true of `1` and preserved by left multiplication by `sg n k` and by its inverse for
each `k < n - 1` holds for every braid on `n` strands. -/
theorem braid_induction {n : ℕ} {P : BraidGroup n → Prop} (h1 : P 1)
    (hg : ∀ k (_ : k < n - 1) b, P b → P (sg n k * b))
    (hi : ∀ k (_ : k < n - 1) b, P b → P ((sg n k)⁻¹ * b)) : ∀ b, P b := by
  intro b
  have hb : b ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin (n - 1) → BraidGroup n)) := by
    rw [PresentedGroup.closure_range_of]; exact Subgroup.mem_top _
  have gen (i : Fin (n - 1)) : sg n i.val = (PresentedGroup.of i : BraidGroup n) := sg_of i.isLt
  refine Subgroup.closure_induction_left (p := fun x _ => P x) h1 ?_ ?_ hb
  · rintro _ ⟨i, rfl⟩ y _ ih
    rw [← gen]; exact hg i.val i.isLt y ih
  · rintro _ ⟨i, rfl⟩ y _ ih
    rw [← gen]; exact hi i.val i.isLt y ih

/-- For `k + 1 < n - 1`, the generators at `k` and `k + 1` satisfy the braid relation. -/
theorem sg_braid (n k : ℕ) (hk : k + 1 < n - 1) :
    sg n k * sg n (k + 1) * sg n k = sg n (k + 1) * sg n k * sg n (k + 1) := by
  rw [sg_of (show k < n - 1 by omega), sg_of hk]
  exact braid_adjacent (⟨k, by omega⟩ : Fin (n - 1)) ⟨k + 1, hk⟩ rfl

/-- The generators at `k` and `l` commute if `k + 1 < l`. -/
theorem sg_far (n k l : ℕ) (h : k + 1 < l) : sg n k * sg n l = sg n l * sg n k := by
  by_cases hl : l < n - 1
  · rw [sg_of (show k < n - 1 by omega), sg_of hl]
    exact braid_far (⟨k, by omega⟩ : Fin (n - 1)) ⟨l, hl⟩ h
  · rw [sg_eq_one hl, one_mul, mul_one]

/-- The action of the braid group on the free group. -/
def act (n : ℕ) : BraidGroup n →* MulAut (Fr n) :=
  braidLift (fun i => tw (lo_ne_up i))
    (by
      intro i j h
      have h' : up i = lo j := Fin.ext h
      have hik : lo i ≠ up j := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      have key : ∀ (b c : Fin n) (h₁ : lo i ≠ b) (h₂ : c ≠ up j) (hbc : b = c),
          (tw h₁ : MulAut (Fr n)) * tw h₂ * tw h₁ = tw h₂ * tw h₁ * tw h₂ := by
        intro b c h₁ h₂ hbc
        subst hbc
        exact tw_braid h₁ h₂ hik
      exact key _ _ (lo_ne_up i) (lo_ne_up j) h')
    (by
      intro i j h
      apply tw_far <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega)

/-- The generator `x_k` of the free group, or `1` when there is none. -/
@[expose] def gx (n k : ℕ) : Fr n := if h : k < n then of ⟨k, h⟩ else 1

/-- In range, `gx n k` is a free generator. -/
theorem gx_of {n k : ℕ} (h : k < n) : gx n k = of ⟨k, h⟩ := by rw [gx, dite_eq_left h]

/-- Every free generator is some `gx n k`. -/
theorem of_eq_gx {n : ℕ} (k : Fin n) : (of k : Fr n) = gx n k.val := (gx_of k.isLt).symm

private theorem act_sg {n k : ℕ} (hk : k < n - 1) :
    act n (sg n k) = tw (lo_ne_up (⟨k, hk⟩ : Fin (n - 1))) := braidLift_sg _ _ _ hk

/-- For `k < n - 1`, the generator sends `x_k` to `x_k x_{k+1} x_k⁻¹` and `x_{k+1}` to `x_k` and
fixes all other free generators. -/
theorem act_sg_gx {n k : ℕ} (hk : k < n - 1) (j : ℕ) : act n (sg n k) (gx n j) =
    if j = k then gx n k * gx n (k + 1) * (gx n k)⁻¹ else if j = k + 1 then gx n k else gx n j := by
  rw [act_sg hk]
  by_cases hj : j < n
  · rw [gx_of hj, tw_of, gx_of (show k < n by omega), gx_of (show k + 1 < n by omega)]
    simp only [lo, up, Fin.mk.injEq]
  · rw [gx, dite_eq_right hj, _root_.map_one, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Automorphisms that agree on the generators are equal. -/
theorem aut_ext_gx {n : ℕ} {f g : MulAut (Fr n)} (h : ∀ k < n, f (gx n k) = g (gx n k)) : f = g :=
  aut_ext fun k => by rw [of_eq_gx]; exact h _ k.isLt

/-- Braids act by increasing automorphisms. -/
theorem act_mono {n : ℕ} (b : BraidGroup n) : StrictMono (act n b) := by
  induction b using braid_induction with
  | h1 => rw [_root_.map_one]; exact fun ⦃_ _⦄ h => h
  | hg k hk b ih =>
    rw [_root_.map_mul, act_sg hk]
    exact (tw_mono (lo_ne_up (n := n) ⟨k, hk⟩) rfl).comp ih
  | hi k hk b ih =>
    rw [_root_.map_mul, _root_.map_inv, act_sg hk]
    exact (strictMono_symm (tw_mono (lo_ne_up (n := n) ⟨k, hk⟩) rfl)).comp ih

/-- Braids act with bounded cancellation. -/
theorem act_bc {n : ℕ} (b : BraidGroup n) : ∃ C, BC C (act n b) := by
  let f := (act n b).toMonoidHom
  refine ⟨∑ i : Fin n, (f (of i)).norm, fun u v h => ?_⟩
  have e : (u⁻¹ * v).norm = (u⁻¹).norm + v.norm := by rw [norm_inv_eq, norm_of_hc_ne h]
  have bound := FreeGroup.norm_add_norm_le_of_injective f (act n b).injective e
  rw [map_inv, norm_inv_eq] at bound
  exact bound

/-- The product `x_0 ⋯ x_{j-1}`. -/
@[expose] def pp (n : ℕ) : ℕ → Fr n
  | 0 => 1
  | j + 1 => pp n j * gx n j

/-- The boundary product. -/
abbrev bd (n : ℕ) : Fr n := pp n n

/-- For `k < n - 1`, `sg n k` fixes `pp n j` whenever `j ≠ k + 1`. -/
theorem act_sg_pp {n k : ℕ} (hk : k < n - 1) {j : ℕ} (hj : j ≠ k + 1) :
    act n (sg n k) (pp n j) = pp n j := by
  have h₁ : ∀ j ≤ k, act n (sg n k) (pp n j) = pp n j := by
    intro j hj
    induction j with
    | zero => exact _root_.map_one _
    | succ j ih =>
      rw [pp, _root_.map_mul, ih (by omega), act_sg_gx hk, ite_eq_right (by omega),
        ite_eq_right (by omega)]
  rcases Nat.lt_or_ge j (k + 1) with h | h
  · exact h₁ j (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, j = k + 2 + m := ⟨j - (k + 2), by omega⟩
    clear hj h
    induction m with
    | zero =>
      rw [Nat.add_zero, pp, pp, _root_.map_mul, _root_.map_mul, h₁ k le_rfl, act_sg_gx hk,
        act_sg_gx hk,
        ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
      group
    | succ m ih =>
      rw [← Nat.add_assoc, pp, _root_.map_mul, ih, act_sg_gx hk, ite_eq_right (by omega),
        ite_eq_right (by omega)]

/-- Every braid fixes the boundary product. -/
theorem act_bd {n : ℕ} (b : BraidGroup n) : act n b (bd n) = bd n := by
  induction b using braid_induction with
  | h1 => rw [_root_.map_one]; rfl
  | hg k hk b ih => rw [_root_.map_mul, MulAut.mul_apply, ih, act_sg_pp hk (by omega)]
  | hi k hk b ih =>
    rw [_root_.map_mul, MulAut.mul_apply, ih, _root_.map_inv, MulAut.inv_apply,
      MulEquiv.symm_apply_eq, act_sg_pp hk (by omega)]

end MathlibExt.GroupTheory.BraidRoots.Internal
