/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.FamilyAttractor
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! # Reciprocal cylinder widths on the unit interval -/

public noncomputable section

open Set Metric TopologicalSpace Topology unitInterval

namespace CompactCylinders

private def left : C(I, I) where
  toFun x := ⟨x / (1 + (x : ℝ)), div_nonneg x.prop.1 (by linarith [x.prop.1]),
    (div_le_one (by linarith [x.prop.1])).mpr (by linarith)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop (disch := intro x; linarith [x.prop.1])) _

private def right : C(I, I) :=
  ⟨fun x ↦ σ (left (σ x)), continuous_symm.comp (left.continuous.comp continuous_symm)⟩

private def letters : NonemptyCompacts C(I, I) :=
  ⟨⟨{left,right}, ((finite_singleton right).insert left).isCompact⟩, ⟨left,.inl rfl⟩⟩

private lemma left_mod (x y : I) : dist (left x) (left y) ≤ dist x y / (1 + dist x y) := by
  have hx : 0 ≤ (x : ℝ) := x.prop.1; have hy : 0 ≤ (y : ℝ) := y.prop.1
  change |(x : ℝ)/(1+x) - (y : ℝ)/(1+y)| ≤ |(x : ℝ)-y| / (1+|(x : ℝ)-y|)
  have hd : (x : ℝ)/(1+x) - (y : ℝ)/(1+y) = ((x : ℝ)-y)/((1+x)*(1+y)) := by
    field_simp; ring
  rw [hd,abs_div,abs_of_pos (show 0 < (1+(x : ℝ))*(1+y) by positivity)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  rw [add_mul, one_mul, mul_add, mul_one]
  rcases le_total (x : ℝ) y with he | he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]; nlinarith [mul_nonneg hx hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]; nlinarith [mul_nonneg hx hy]

private lemma sym_dist (x y : I) : dist (σ x) (σ y) = dist x y := by
  change |(1 - (x : ℝ)) - (1 - y)| = |(x : ℝ)-y|
  rw [show (1 - (x : ℝ)) - (1-y) = y-x by ring, abs_sub_comm]

private lemma modulus (f : letters) (x y : I) :
    dist (f.val x) (f.val y) ≤ dist x y / (1+dist x y) := by
  rcases f with ⟨f,hf⟩; rcases (show f = left ∨ f = right from hf) with rfl | rfl
  · exact left_mod x y
  · change dist (σ (left (σ x))) (σ (left (σ y))) ≤ _
    rw [sym_dist]; simpa only [sym_dist] using left_mod (σ x) (σ y)

private lemma left_pre {x : I} (hx : (x : ℝ) ≤ 1 / 2) : ∃ y, left y = x := by
  have hd : 0 < 1 - (x : ℝ) := by linarith
  let y : I := ⟨x/(1-(x : ℝ)),div_nonneg x.prop.1 hd.le,(div_le_one hd).mpr (by linarith)⟩
  refine ⟨y,Subtype.ext ?_⟩; change ((x : ℝ)/(1-x))/(1+(x : ℝ)/(1-x)) = x
  have hz : 1+(x : ℝ)/(1-x) ≠ 0 := by have := div_nonneg x.prop.1 hd.le; linarith
  field_simp; ring

private lemma full : step letters ⊤ = ⊤ := by
  apply NonemptyCompacts.ext; apply eq_univ_of_forall; intro x
  by_cases hx : (x : ℝ) ≤ 1/2
  · obtain ⟨y,hy⟩ := left_pre hx; exact ⟨(left,y),⟨Or.inl rfl,trivial⟩,hy⟩
  · obtain ⟨y,hy⟩ := left_pre (x := σ x) (by rw [coe_symm_eq]; linarith)
    refine ⟨(right,σ y),⟨Or.inr rfl,trivial⟩,?_⟩
    change σ (left (σ (σ y))) = x; rw [symm_symm,hy,symm_symm]

private lemma rate (k : ℕ) : width letters k = 1/(k+1 : ℝ) := by
  have upper (n : ℕ) : ∀ (w : ℕ → letters) (x y : I),
      dist (word (fun i ↦ (w i).val.toFun) n x) (word (fun i ↦ (w i).val.toFun) n y) ≤
        1/(n+1 : ℝ) := by
    induction n with
    | zero =>
      intro w x y; simp only [Nat.cast_zero, zero_add, div_one]
      change |(x : ℝ)-y| ≤ 1; rw [abs_le]
      constructor <;> linarith [x.prop.1,x.prop.2,y.prop.1,y.prop.2]
    | succ n ih =>
      intro w x y; let v := fun i ↦ w (i+1)
      let a := word (fun i ↦ (v i).val.toFun) n x; let b := word (fun i ↦ (v i).val.toFun) n y
      have hh : dist a b * (n+1 : ℝ) ≤ 1 := (le_div_iff₀ (by positivity)).mp (ih v x y)
      apply (modulus (w 0) a b).trans; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
  let w : ℕ → letters := fun _ ↦ ⟨left,.inl rfl⟩
  have zero (n : ℕ) : word (fun i ↦ (w i).val.toFun) n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => change left (word (fun i ↦ (w i).val.toFun) n 0) = 0; rw [ih]; ext; simp [left]
  have tip (n : ℕ) : ((word (fun i ↦ (w i).val.toFun) n 1 : I) : ℝ) = 1/(n+1 : ℝ) := by
    induction n with
    | zero => norm_num [word]
    | succ n ih =>
      let z := word (fun i ↦ (w i).val.toFun) n 1
      change (z : ℝ)/(1+z) = 1 / _; rw [show (z : ℝ) = _ from ih]; push_cast; field_simp
  obtain ⟨v,x,y,eq⟩ := (prefix_bound letters k).2
  apply le_antisymm (eq ▸ upper k v x y)
  have h := (prefix_bound letters k).1 w 1 0; rw [zero] at h
  change |((word (fun i ↦ (w i).val.toFun) k 1 : I) : ℝ) - 0| ≤ _ at h
  simpa only [tip,sub_zero,abs_of_nonneg (show 0 ≤ 1/(k+1 : ℝ) by positivity)] using h

/-- **Two interval maps with exact reciprocal word diameter.**

On the unit interval take $L(x)=x/(1+x)$ and $R(x)=1-L(1-x)$. Both strictly decrease distances
between distinct points. The union of their images is the whole interval, and the largest
diameter among their length-$k$ word images is exactly $1/(k+1)$ for every $k\ge0$.

Source: Sharp example calculated here in the compact-family setting of A. Arbieto and
A. Trilles, [*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, pp. 2–3. The interval maps and reciprocal width are not attributed to
that paper. -/
theorem reciprocal_pair : ∃ (L R : C(I, I)) (F : NonemptyCompacts C(I, I)),
    (∀ x : I, (L x : ℝ) = x / (1+x) ∧ (R x : ℝ) = 1 - (1-x)/(2-x)) ∧
    (F : Set C(I, I)) = {L,R} ∧ (∀ f ∈ F, ∀ x y : I, x ≠ y → dist (f x) (f y) < dist x y) ∧
    step F ⊤ = ⊤ ∧ ∀ k, width F k = 1/(k+1 : ℝ) := by
  refine ⟨left,right,letters,fun x ↦ ⟨rfl,?_⟩,rfl,?_,full,rate⟩
  · change 1 - (1-(x : ℝ))/(1+(1-x)) = _; ring_nf
  · intro f hf x y hxy; apply (modulus ⟨f,hf⟩ x y).trans_lt
    rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos (dist_pos.mpr hxy)]

end CompactCylinders
