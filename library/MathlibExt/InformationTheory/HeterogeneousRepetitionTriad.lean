/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

private lemma triad_sharp_gain (a b c : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (hc : c ≤ 1 / 2) :
    let G := fun x y z : ℝ => x-min x (x*y+x*z+y*z-2*x*y*z)
    let α := (3-Real.sqrt 3)/6
    G a b c ≤ Real.sqrt 3/18 ∧ G α α α = Real.sqrt 3/18 := by
  intro G α
  have ss := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have sp := Real.sqrt_nonneg (3:ℝ)
  have apos : 0 < α := by dsimp only [α]; nlinarith only [ss,sp]
  have amax : α < 1/2 := by dsimp only [α]; nlinarith only [ss,sp]
  have val : α-(3*α^2-2*α^3) = Real.sqrt 3/18 := by
    dsimp only [α]; linear_combination ((Real.sqrt 3)/108) * ss.symm
  have order : 3*a^2-2*a^3 ≤ a*b+a*c+b*c-2*a*b*c := by
    have e₁ : 0 ≤ (b-a)*(a+c-2*a*c) := mul_nonneg (sub_nonneg.mpr ab)
      (by nlinarith only [ha,mul_nonneg (ha.trans (ab.trans bc)) (show 0 ≤ 1-2*a by linarith)])
    have e₂ : 0 ≤ (c-a)*(2*a*(1-a)) := mul_nonneg (sub_nonneg.mpr (ab.trans bc))
      (mul_nonneg (by linarith) (by linarith))
    nlinarith only [e₁,e₂]
  have ch : 1-6*α+6*α^2=0 := by dsimp only [α]; linear_combination ss/6
  have gain : a-(3*a^2-2*a^3) ≤ α-(3*α^2-2*α^3) := by
    have z := mul_nonneg (sq_nonneg (a-α)) (show 0 ≤ 3-4*α-2*a by linarith)
    nlinarith only [z,congrArg (fun r : ℝ => (a-α)*r) ch]
  constructor
  · dsimp only [G]; rw [min_def]; split <;> linarith only [order,gain,val,sp]
  · dsimp only [G]; rw [min_eq_right (by nlinarith only [val,sp])]; linarith only [val]

/-- **When three independent noisy copies should be decoded by majority or by one copy.**
Repeat a fair bit on three binary symmetric channels with crossover probabilities
$0\le a\le b\le c\le1/2$. Among all randomized decoders the smallest error is the lesser
of $a$ and $ab+ac+bc-2abc$. These are the errors of following the first copy and taking a
majority. Only when the last two copies agree against the first is there a choice between
the two rules: majority is optimal exactly when $(1-a)bc\le a(1-b)(1-c)$. The formula
includes ties and degenerate observations. Over all ordered crossover triples, the sharp
absolute reduction in error versus the strongest copy is $\sqrt{3}/18$, attained by three
identical crossover probabilities $(3-\sqrt{3})/6$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.2, pp. 280–282, describes likelihood-ratio decisions. The comparison
of majority with a single most reliable copy for heterogeneous channels is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem heterogeneous_repetition_triad (a b c : ℝ) (ha : 0 ≤ a) (ab : a ≤ b)
    (bc : b ≤ c) (hc : c ≤ 1 / 2) :
    let bit := fun (p : ℝ) (x : Bool) => if x then p else 1-p
    let W := fun (i j k : Bool) => bit a i * bit b j * bit c k
    let L := fun g : Bool → Bool → Bool → ℝ => (∑ i, ∑ j, ∑ k,
      (W i j k*g i j k + W (!i) (!j) (!k)*(1-g i j k))) / 2
    let maj := fun (i j k : Bool) => if (i && j) || (i && k) || (j && k) then (1:ℝ) else 0
    let first := fun (i _ _ : Bool) => if i then (1:ℝ) else 0
    IsLeast {z | ∃ g, (∀ i j k, g i j k ∈ Set.Icc 0 1) ∧ L g = z}
      (min a (a*b+a*c+b*c-2*a*b*c)) ∧ L first = a ∧ L maj = a*b+a*c+b*c-2*a*b*c ∧
      (L maj ≤ L first ↔ (1-a)*b*c ≤ a*(1-b)*(1-c)) ∧
      (let G := fun x y z : ℝ => x-min x (x*y+x*z+y*z-2*x*y*z)
       let α := (3-Real.sqrt 3)/6
       G a b c ≤ Real.sqrt 3/18 ∧ G α α α = Real.sqrt 3/18) := by
  classical
  intro bit W L maj first
  have hb := ha.trans ab; have cp := hb.trans bc
  have d₀ : a*b*c ≤ (1-a)*(1-b)*(1-c) := by
    apply mul_le_mul _ (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul (by linarith) (by linarith) hb (by linarith)
  have d₁ : a*b*(1-c) ≤ (1-a)*(1-b)*c := by
    have e : a*(1-c) ≤ (1-a)*c := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left e hb,
      mul_le_mul_of_nonneg_right (show b ≤ 1-b by linarith) (mul_nonneg (by linarith : 0 ≤ 1-a) cp)]
  have d₂ : a*(1-b)*c ≤ (1-a)*b*(1-c) := by
    have e : a*(1-b) ≤ (1-a)*b := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right e cp,
      mul_le_mul_of_nonneg_left (show c ≤ 1-c by linarith) (mul_nonneg (by linarith : 0 ≤ 1-a) hb)]
  have best : ∀ g : Bool → Bool → Bool → ℝ, (∀ i j k, g i j k ∈ Set.Icc 0 1) →
      (∑ i, ∑ j, ∑ k, min (W i j k) (W (!i) (!j) (!k)))/2 ≤ L g := by
    intro g h; apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; apply sum_le_sum; intro k _
    have x := min_le_left (W i j k) (W (!i) (!j) (!k))
    have y := min_le_right (W i j k) (W (!i) (!j) (!k))
    linarith only [mul_le_mul_of_nonneg_right x (h i j k).1,
      mul_le_mul_of_nonneg_right y (sub_nonneg.mpr (h i j k).2)]
  have fval : L first = a := by norm_num [L,first,W,bit,Fintype.sum_bool]; ring
  have mval : L maj = a*b+a*c+b*c-2*a*b*c := by norm_num [L,maj,W,bit,Fintype.sum_bool]; ring
  refine ⟨?_,fval,mval,by rw [fval,mval]; constructor <;> intro h <;> linarith only [h],
    triad_sharp_gain a b c ha ab bc hc⟩
  let S := {z | ∃ g, (∀ i j k, g i j k ∈ Set.Icc 0 1) ∧ L g=z}
  have memf : a ∈ S := ⟨first,by intros; dsimp only [first]; split <;> norm_num [Set.mem_Icc],fval⟩
  have memm : a*b+a*c+b*c-2*a*b*c ∈ S :=
    ⟨maj,by intros; dsimp only [maj]; split <;> norm_num [Set.mem_Icc],mval⟩
  refine ⟨by rcases le_total a (a*b+a*c+b*c-2*a*b*c) with h|h <;>
               first | (rw [min_eq_left h];exact memf) | (rw [min_eq_right h];exact memm),?_⟩
  rintro _ ⟨g,h,rfl⟩; apply le_trans _ (best g h)
  simp only [Fintype.sum_bool,W,bit,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false]
  rw [min_eq_left d₀,min_eq_right d₀,min_eq_left d₁,min_eq_right d₁,min_eq_left d₂,min_eq_right d₂]
  by_cases e : (1-a)*b*c ≤ a*(1-b)*(1-c)
  · rw [min_eq_left e,min_eq_right e]; exact (min_le_right _ _).trans_eq (by ring)
  · rw [min_eq_right (le_of_not_ge e),min_eq_left (le_of_not_ge e)]
    exact (min_le_left _ _).trans_eq (by ring)

end InformationTheory
