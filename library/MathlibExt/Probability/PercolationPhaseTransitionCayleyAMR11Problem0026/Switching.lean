/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import MathlibExt.Probability.ProductBondPercolation
public import Mathlib.Combinatorics.SimpleGraph.Cayley
import MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026.Quotient
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Distributions.GaussianDensity
import Mathlib

/-!
# Finite-volume estimates for large word balls

Use the inverse of the killed lazy Laplacian. Its dyadic blocks give a sum of Gaussian fields
whose large values can be replaced one at a time by independent bond trials. The final block
starts beyond the diameter of the domain, so all comparisons are finite.
-/

noncomputable section

open Filter Finset SimpleGraph MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ProductBondPercolation
open scoped RealInnerProductSpace ENNReal

namespace MathlibExt.Probability.CayleyPhaseTransition

variable {G ι : Type} [Group G] [DecidableEq G] [Finite ι]
  (P : Group.Generators G ι) (D : Finset G)

private def moves : Finset G :=
  (show {g | P.wordLength g ≤ 1}.Finite from
    Set.finite_coe_iff.mp (P.finite_wordLength_le 1)).toFinset

private def jumps : Finset G := (moves P).erase 1

omit [DecidableEq G] in
private lemma memMoves {g : G} : g ∈ moves P ↔ P.wordLength g ≤ 1 := by simp [moves]

omit [DecidableEq G] in
private lemma moveCount : 0 < ((moves P).card : ℝ) := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨1, by simp [memMoves]⟩)

private lemma mulEdge {x y : G} : (mulCayley (Set.range P.val)).Adj x y ↔
    x⁻¹ * y ∈ jumps P := by
  rw [mulCayley_adj, jumps, mem_erase, memMoves, P.wordLength_le_iff]
  simp only [ne_eq, inv_mul_eq_one]
  refine and_congr_right fun hxy => ?_
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨[(i,true)], le_rfl, by simp [P.wordProd_cons, P.wordProd_nil, hi]⟩
    · exact ⟨[(i,false)], le_rfl, by simp [P.wordProd_cons, P.wordProd_nil, hi]⟩
  · rintro ⟨l,hl,he⟩
    match l with
    | [] => exact (hxy ((inv_mul_eq_one.mp (by simpa [P.wordProd_nil] using he.symm)))).elim
    | (i,b)::l =>
      have : l = [] := by simpa using hl
      subst l
      cases b
      · right
        refine ⟨i, ?_⟩
        simpa [P.wordProd_cons, P.wordProd_nil] using congrArg Inv.inv he
      · exact Or.inl ⟨i, by simpa [P.wordProd_cons, P.wordProd_nil] using he⟩

private def frontier := D.biUnion fun x => (jumps P).image fun g => s(x, x*g)

private lemma touches {x y : G} : s(x, y) ∈ frontier P D ↔
    (mulCayley (Set.range P.val)).Adj x y ∧ (x ∈ D ∨ y ∈ D) := by
  constructor
  · intro he
    obtain ⟨a, ha, h⟩ := mem_biUnion.mp he
    obtain ⟨s, hs, he'⟩ := mem_image.mp h
    have hw : (mulCayley (Set.range P.val)).Adj a (a*s) :=
      (mulEdge P).mpr (by simpa using hs)
    rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hw, Or.inl ha⟩
    · exact ⟨hw.symm, Or.inr ha⟩
  rintro ⟨h,hx | hy⟩
  · exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨_, (mulEdge P).mp h, by simp⟩⟩
  · exact mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨_, (mulEdge P).mp h.symm,
      by rw [mul_inv_cancel_left, Sym2.eq_swap]⟩⟩

private def leaves (F : Finset (Sym2 G)) : Prop :=
  ∃ y ∉ D, (fromEdgeSet (F : Set (Sym2 G))).Reachable 1 y

section FiniteTrials

variable {E : Type} [DecidableEq E] {W : Finset E} {p q : E → ℝ} {H J : Finset E → ℝ}

private def valid (W : Finset E) (p : E → ℝ) := ∀ e ∈ W, p e ∈ Set.Icc (0 : ℝ) 1

private def mass (W : Finset E) (p : E → ℝ) (F : Finset E) :=
  ∏ e ∈ W, if e ∈ F then p e else 1 - p e

private def trial (W : Finset E) (p : E → ℝ) (H : Finset E → ℝ) :=
  ∑ F ∈ W.powerset, mass W p F * H F

private lemma massPositive (hp : valid W p) (F : Finset E) : 0 ≤ mass W p F := by
  exact prod_nonneg fun e he => by
    split
    · exact (hp e he).1
    · exact sub_nonneg.mpr (hp e he).2

private lemma draw {e : E} (he : e ∉ W) (p : E → ℝ) (H : Finset E → ℝ) :
    trial (insert e W) p H = (1-p e) * trial W p H + p e * trial W p (fun F => H (insert e F)) := by
  rw [trial, sum_powerset_insert he]
  unfold trial mass
  rw [mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun F hf => ?_
    have hn : e ∉ F := fun h => he (mem_powerset.mp hf h)
    rw [prod_insert he, ite_eq_right hn, mul_assoc]
  · refine sum_congr rfl fun F _ => ?_
    rw [prod_insert he, ite_eq_left (mem_insert_self _ _), mul_assoc]
    congr 2
    refine prod_congr rfl fun a ha => ?_
    simp only [mem_insert, show a ≠ e from fun h => he (h ▸ ha), false_or]

private lemma trialConst (W : Finset E) (p : E → ℝ) (c : ℝ) : trial W p (fun _ => c) = c := by
  induction W using Finset.induction_on with
  | empty => simp [trial, mass]
  | @insert e W he ih => rw [draw he, ih]; ring

private lemma compare (hp : valid W p) (h : ∀ F ⊆ W, H F ≤ J F) : trial W p H ≤ trial W p J :=
  sum_le_sum fun F hF => mul_le_mul_of_nonneg_left (h F (mem_powerset.mp hF)) (massPositive hp F)

private lemma drawBounds (hp : valid W p) (hh : ∀ F, H F ∈ Set.Icc (0 : ℝ) 1) :
    trial W p H ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨(trialConst W p 0).symm.le.trans (compare hp (fun F _ => (hh F).1)),
    (compare hp (fun F _ => (hh F).2)).trans (trialConst W p 1).le⟩

private lemma higher (hp : valid W p) (hq : valid W q) (hle : ∀ e ∈ W, p e ≤ q e)
    (hh : Monotone H) : trial W p H ≤ trial W q H := by
  induction W using Finset.induction_on generalizing H with
  | empty => simp [trial, mass]
  | @insert e W he ih =>
    have hp' : valid W p := fun x hx => hp x (mem_insert_of_mem hx)
    have hq' : valid W q := fun x hx => hq x (mem_insert_of_mem hx)
    have hl : ∀ x ∈ W, p x ≤ q x := fun x hx => hle x (mem_insert_of_mem hx)
    have hn : trial W q H ≤ trial W q (fun F => H (insert e F)) :=
      compare hq' (fun F _ => hh (subset_insert _ _))
    rw [draw he, draw he]
    have hb := hp e (mem_insert_self _ _)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hp' hq' hl hh) (sub_nonneg.mpr hb.2))
      (mul_le_mul_of_nonneg_left (ih hp' hq' hl (H := fun F => H (insert e F))
        (fun _ _ h => hh (insert_subset_insert e h))) hb.1)).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (hle e (mem_insert_self _ _))) (sub_nonneg.mpr hn)]

private lemma trialMix (W : Finset E) (p : E → ℝ) (H J : Finset E → ℝ) (a b : ℝ) :
    trial W p (fun F => a * H F + b * J F) = a * trial W p H + b * trial W p J := by
  unfold trial
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma superpose (W : Finset E) (p q : E → ℝ) (H : Finset E → ℝ) :
    trial W (fun e => p e + (1-p e)*q e) H = trial W p (fun F =>
      trial W q (fun A => H (F ∪ A))) := by
  induction W using Finset.induction_on generalizing H with
  | empty => simp [trial,mass]
  | @insert e W he ih =>
    rw [draw he, draw he, ih, ih]
    simp only [draw he, insert_union, union_insert, insert_idem]
    rw [trialMix, trialMix]
    ring

private lemma setTrial (p : E → ℝ) (S W : Finset E) (hs : S ⊆ W) (H : Finset E → ℝ) :
    trial W (fun e => if e ∈ S then 1 else p e) H = trial W p (fun F => H (F ∪ S)) := by
  induction W using Finset.induction_on generalizing S H with
  | empty => simp [trial,mass,show S = ∅ from subset_empty.mp hs]
  | @insert e W he ih =>
    rw [draw he, draw he]
    by_cases h : e ∈ S
    · have h' : S.erase e ⊆ W := subset_insert_iff.mp hs
      have hh : ∀ F : Finset E, insert e F ∪ S = F ∪ S := fun F => by
        rw [insert_union, insert_eq_of_mem (mem_union_right _ h)]
      have ho (A : Finset E → ℝ) : trial W (fun x => if x ∈ S then 1 else p x) A =
          trial W p (fun F => A (F ∪ S.erase e)) := by
        rw [← ih (S.erase e) h' A]
        unfold trial mass
        refine sum_congr rfl fun F _ => congrArg (· * A F) (prod_congr rfl fun x hx => ?_)
        simp [show x ≠ e from fun h => he (h ▸ hx)]
      have heq (F : Finset E) : insert e (F ∪ S.erase e) = F ∪ S := by
        rw [← union_insert, insert_erase h]
      simp only [ite_eq_left h, sub_self, zero_mul, zero_add, one_mul, hh, ho, heq]
      ring
    · have h' : S ⊆ W := (subset_insert_iff_of_notMem h).mp hs
      rw [ite_eq_right h, ih S h', ih S h']
      simp only [insert_union]

private lemma skipTrial (p : E → ℝ) (keep : E → Prop) [DecidablePred keep]
    (W : Finset E) (H : Finset E → ℝ) :
    trial W (fun e => if keep e then p e else 0) H =
      trial W p (fun F => H (F.filter keep)) := by
  induction W using Finset.induction_on generalizing H with
  | empty => simp [trial,mass]
  | @insert e W he ih =>
    rw [draw he, draw he, ih, ih]
    by_cases h : keep e
    · simp [h, filter_insert]
    · simp only [h, ite_false, filter_insert, sub_zero, one_mul, zero_mul, add_zero]
      ring

private lemma allRequired (p : E → ℝ) (W S : Finset E) (hs : S ⊆ W) :
    trial W p (fun F => if S ⊆ F then 1 else 0) = ∏ e ∈ S, p e := by
  induction W using Finset.induction_on generalizing S with
  | empty => simp [trial, mass, show S = ∅ from subset_empty.mp hs]
  | @insert e W he ih =>
    rw [draw he]
    by_cases h : e ∈ S
    · have hw : S.erase e ⊆ W := subset_insert_iff.mp hs
      have hz : trial W p (fun F => if S ⊆ F then 1 else 0) = 0 := by
        refine sum_eq_zero fun F hf => ?_
        have hn : ¬ S ⊆ F := fun h' => he (mem_powerset.mp hf (h' h))
        simp [hn]
      rw [hz, mul_zero, zero_add, ← prod_erase_mul _ p h, mul_comm (p e)]
      simp_rw [subset_insert_iff]
      rw [ih _ hw]
    · have hw : S ⊆ W := (subset_insert_iff_of_notMem h).mp hs
      simp_rw [subset_insert_iff, erase_eq_of_notMem h, ih S hw]
      ring

private lemma observable {X : Type} [MeasurableSpace X] (W : Finset E) (H : Finset E → ℝ)
    {p : X → E → ℝ} (hp : ∀ e, Measurable fun x => p x e) :
    Measurable fun x => trial W (p x) H := by
  unfold trial mass
  apply Finset.measurable_fun_sum
  intro F _
  apply Measurable.mul _ measurable_const
  apply Finset.measurable_fun_prod
  intro e _
  by_cases he : e ∈ F
  · simpa only [he, ite_true] using hp e
  · simp only [he, ite_false]; exact measurable_const.sub (hp e)

end FiniteTrials

open Classical in
private def payoff (F : Finset (Sym2 G)) : ℝ := if leaves D F then 1 else 0

private def prob (p : Sym2 G → ℝ) := trial (frontier P D) p (payoff D)

omit [DecidableEq G] in
private lemma upward : Monotone (payoff D) := by
  have hm {A B : Finset (Sym2 G)} (h : A ⊆ B) : leaves D A → leaves D B := by
    rintro ⟨y, hy, hr⟩
    exact ⟨y, hy, hr.mono (fromEdgeSet_mono (by exact h))⟩
  intro A B hab
  unfold payoff
  split_ifs with h h' <;> norm_num
  exact (h' (hm hab h)).elim

omit [DecidableEq G] in
private lemma payoffBounds (F : Finset (Sym2 G)) : payoff D F ∈ Set.Icc (0 : ℝ) 1 := by
  unfold payoff; split <;> simp

private def lazyMatrix : Matrix D D ℝ := fun x y =>
  (if x = y then 1 / 2 else 0) +
  (if (x.val⁻¹ * y.val) ∈ moves P then 1 / (2 * ((moves P).card : ℝ)) else 0)

private def rapidlyGrowing := ∀ᶠ n in atTop, (n+1)^12 ≤ P.growth n

private def radius (j : ℕ) := 2 ^ (j-1)

open Matrix

private def cut (f : D → ℝ) (x : G) := if hx : x ∈ D then f ⟨x, hx⟩ else 0

omit [Group G] in
private lemma cutOn (f : D → ℝ) (x : D) : cut D f x = f x := by simp [cut]

omit [Group G] in
private lemma cutSq (f : D → ℝ) : ∑ x ∈ D, (cut D f x)^2 = f ⬝ᵥ f := by
  rw [← Finset.sum_attach]
  exact sum_congr rfl fun x _ => by rw [cutOn, sq]

private lemma cutShift (f : D → ℝ) (g : G) :
    ∑ x : D, (cut D f (x.val * g))^2 ≤ f ⬝ᵥ f := by
  rw [← cutSq]
  let T := univ.image (fun x : D => x.val * g)
  calc
    _ = ∑ y ∈ T, cut D f y ^ 2 := (sum_image (f := fun y => cut D f y ^ 2)
      ((mul_left_injective g).comp Subtype.val_injective).injOn).symm
    _ ≤ ∑ y ∈ T ∪ D, cut D f y ^ 2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
    _ = _ := (sum_subset subset_union_right fun y _ hy => by simp [cut,hy]).symm

private lemma matrixAction (f : D → ℝ) (x : D) :
    (lazyMatrix P D *ᵥ f) x = f x / 2 +
      (∑ s ∈ moves P, cut D f (x.val*s)) / (2 * (moves P).card) := by
  have hsum : (∑ y : D, if x.val⁻¹ * y.val ∈ moves P then f y else 0) =
      ∑ s ∈ moves P, cut D f (x.val*s) := by
    rw [← sum_filter, ← sum_filter_of_ne (s := moves P) (p := fun s => x.val*s ∈ D)
      (by intro s _ h; by_contra h'; exact h (by simp [cut,h']))]
    apply sum_bij (fun y _ => x.val⁻¹ * y.val)
    · intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2, by simp⟩
    · intro a _ b _ he; exact Subtype.ext (mul_left_cancel he)
    · intro s hs
      obtain ⟨hm,hd⟩ := mem_filter.mp hs
      exact ⟨⟨_,hd⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hm⟩, inv_mul_cancel_left _ _⟩
    · intro y _; simp [cutOn]
  rw [← hsum, mulVec, dotProduct, sum_div]
  simp only [lazyMatrix, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ,
    ite_true, ite_div, zero_div]
  congr 1
  · ring
  · refine sum_congr rfl fun y _ => ?_
    split <;> ring

private lemma symmetricWalk : (lazyMatrix P D).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  have he : y.val⁻¹ * x.val ∈ moves P ↔ x.val⁻¹ * y.val ∈ moves P := by
    rw [memMoves, memMoves, ← P.wordLength_inv (y.val⁻¹ * x.val), _root_.mul_inv_rev, inv_inv]
  simp only [star_trivial, lazyMatrix, he, eq_comm]

private lemma oneStep (f : D → ℝ) :
    (lazyMatrix P D *ᵥ f) ⬝ᵥ (lazyMatrix P D *ᵥ f) ≤ f ⬝ᵥ (lazyMatrix P D *ᵥ f) := by
  let k : ℝ := (moves P).card
  have hk : 0 < k := moveCount P
  let w := lazyMatrix P D *ᵥ f
  have hh (x : D) : k * (2 * w x - f x)^2 ≤ ∑ s ∈ moves P, cut D f (x.val*s)^2 := by
    have he : k * (2 * w x - f x) = ∑ s ∈ moves P, cut D f (x.val*s) := by
      unfold w
      rw [matrixAction]
      change k * (2 * (_ + _ / (2*k)) - _) = _
      field_simp; ring
    apply le_of_mul_le_mul_left _ hk
    rw [← mul_assoc, ← sq, ← mul_pow, he]
    exact sq_sum_le_card_mul_sum_sq
  have ht := sum_le_sum (s := univ) fun x _ => hh x
  rw [← mul_sum, sum_comm (s := univ) (t := moves P)] at ht
  have hs := ht.trans (sum_le_card_nsmul _ _ _ (fun s _ => cutShift D f s))
  rw [nsmul_eq_mul] at hs
  have hu : ∑ x : D, (2 * w x - f x)^2 ≤ f ⬝ᵥ f := le_of_mul_le_mul_left hs hk
  have hw : ∑ x : D, (2 * w x - f x)^2 = 4 * (w ⬝ᵥ w) - 4 * (f ⬝ᵥ w) + f ⬝ᵥ f := by
    simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change w ⬝ᵥ w ≤ f ⬝ᵥ w
  linarith

private lemma massStep (f : D → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, (lazyMatrix P D *ᵥ f) x ≤ ∑ x, f x := by
  have hrow (x : D) : ∑ y, lazyMatrix P D x y ≤ 1 := by
    have ha := matrixAction P D (fun _ => 1) x
    simp only [mulVec, dotProduct, mul_one] at ha
    rw [ha]
    have he : ∑ s ∈ moves P, cut D (fun _ => 1) (x.val*s) ≤ ((moves P).card : ℝ) := by
      simpa using sum_le_card_nsmul (moves P) (fun s => cut D (fun _ => 1) (x.val*s)) 1
        (fun _ _ => by unfold cut; split <;> norm_num)
    have hk := moveCount P
    exact (add_le_add_right (div_le_div_of_nonneg_right he (by positivity)) _).trans
      (by field_simp; norm_num)
  simp only [mulVec, dotProduct]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_mul]
  have hm : ∑ y, lazyMatrix P D y x ≤ 1 := by
    simpa only [show ∀ y, lazyMatrix P D y x = lazyMatrix P D x y from
      fun y => (symmetricWalk P D).isSymm.apply _ _] using hrow x
  exact mul_le_of_le_one_left (hf x) hm

private lemma dirichlet (f : D → ℝ) :
    ∑ s ∈ moves P, (f ⬝ᵥ f - ∑ x ∈ D, cut D f x * cut D f (x*s)) =
      2 * ((moves P).card : ℝ) * (f ⬝ᵥ f - f ⬝ᵥ lazyMatrix P D *ᵥ f) := by
  have hk := moveCount P
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_comm]
  rw [← sum_attach D (fun x => ∑ s ∈ moves P, cut D f x * cut D f (x*s))]
  change _ - ∑ x : D, ∑ s ∈ moves P, cut D f x * cut D f (x.val*s) = _
  simp only [dotProduct, mul_sum, ← sum_sub_distrib, cutOn, matrixAction]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  field_simp; ring

private lemma volumeLoss (f : D → ℝ) (r : ℕ) :
    (P.growth r : ℝ) * (f ⬝ᵥ f - 2 * (moves P).card * (r:ℝ)^2 *
      (f ⬝ᵥ f - f ⬝ᵥ lazyMatrix P D *ᵥ f)) ≤ (∑ x, |f x|)^2 := by
  have h := wordCorrelation P D (cut D f) (by intro x hx; simp [cut,hx]) r
  have he : ∑ x ∈ D, |cut D f x| = ∑ x, |f x| := by
    rw [← sum_attach]; exact sum_congr rfl fun x _ => by rw [cutOn]
  dsimp only at h
  rw [cutSq, he] at h
  rw [mul_right_comm (2 * ((moves P).card:ℝ)), ← dirichlet, mul_comm _ ((r:ℝ)^2)]
  exact h

private lemma positiveWalk : (lazyMatrix P D).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨symmetricWalk P D, fun f => ?_⟩
  rw [star_trivial]
  exact le_trans (by unfold dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _)
    (oneStep P D f)

private lemma positiveLaplacian (h : rapidlyGrowing P) : (1 - lazyMatrix P D).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one.sub (symmetricWalk P D), fun f hf => ?_⟩
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub]
  by_contra! hb
  have hu : 0 < f ⬝ᵥ f := by
    simpa using (dotProduct_star_self_pos_iff (v := f)).mpr hf
  obtain ⟨r,hg,hr⟩ := (h.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((∑ x, |f x|)^2 / (f ⬝ᵥ f))))).exists
  have he : (r:ℝ) ≤ P.growth r := by
    exact_mod_cast le_trans (Nat.le_succ r) ((Nat.le_self_pow (by decide : 12 ≠ 0) _).trans hg)
  have hd := (div_lt_iff₀ hu).mp (hr.trans_le he)
  have ht := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (P.growth r:ℝ) * (2 * (moves P).card * (r:ℝ)^2) by positivity) hb
  linarith [volumeLoss P D f r]

private lemma powerNonneg (m : ℕ) (x y : D) : 0 ≤ (lazyMatrix P D ^ m) x y := by
  induction m generalizing x with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun i _ => mul_nonneg (by unfold lazyMatrix; split_ifs <;> positivity) (ih i)

private lemma massPower (m : ℕ) (y : D) : ∑ x, (lazyMatrix P D ^ m) x y ≤ 1 := by
  induction m with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ']
    exact (massStep P D (fun x => (lazyMatrix P D ^ m) x y)
      (fun x => powerNonneg P D m x y)).trans ih

private lemma returnStep (m : ℕ) (x : D) :
    let v := fun y => (lazyMatrix P D ^ m) y x
    let u := fun y => (lazyMatrix P D ^ (m+1)) y x
    (lazyMatrix P D ^ (2*m)) x x = v ⬝ᵥ v ∧
    (lazyMatrix P D ^ (2*m+1)) x x = v ⬝ᵥ lazyMatrix P D *ᵥ v ∧
    u ⬝ᵥ u ≤ v ⬝ᵥ lazyMatrix P D *ᵥ v ∧ v ⬝ᵥ lazyMatrix P D *ᵥ v ≤ v ⬝ᵥ v := by
  intro v u
  have he : u = lazyMatrix P D *ᵥ v := by funext y; unfold u; rw [pow_succ']; rfl
  have hs := ((symmetricWalk P D).pow m).isSymm
  have h1 : (lazyMatrix P D ^ (2*m)) x x = v ⬝ᵥ v := by
    rw [two_mul, pow_add, Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by rw [hs.apply y x]
  have h2 : (lazyMatrix P D ^ (2*m+1)) x x = v ⬝ᵥ u := by
    rw [two_mul, Nat.add_assoc, pow_add, Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by rw [hs.apply y x]
  have h3 := oneStep P D v
  rw [← he] at h3 ⊢
  refine ⟨h1,h2,h3,?_⟩
  have ht : 0 ≤ ∑ y, (v y - u y)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hv : ∑ y, (v y - u y)^2 = v ⬝ᵥ v - 2 * (v ⬝ᵥ u) + u ⬝ᵥ u := by
    simp only [dotProduct, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith

private lemma descent {t u v k r w C : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : v ≤ u)
    (hw : 0 < w) (hC : 2 * (t + 1) ^ 6 ≤ C * w) (hr : 24 * k * r ^ 2 ≤ t)
    (hn : w * (u - 2 * k * r ^ 2 * (u - v)) ≤ 1) (hi : u * t ^ 6 ≤ C) :
    v * (t + 1) ^ 6 ≤ C := by
  by_contra! hbad
  have h2 : 2 < w * v := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (t+1)^6 by positivity)
    linarith only [hC, mul_lt_mul_of_pos_left hbad hw]
  have h3 : u ≤ 4 * k * r^2 * (u-v) := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [h2, hn, mul_le_mul_of_nonneg_left hv hw.le]
  have h4 : 6 * u ≤ (t+1) * (u-v) := by
    linarith only [h3, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hv), hv]
  have h5 : (t+1)^6 - t^6 ≤ 6 * (t+1)^5 := by
    linarith only [show 0 ≤ 15*t^4 + 40*t^3 + 45*t^2 + 24*t + 5 by positivity]
  linarith only [hbad, hi, mul_le_mul_of_nonneg_left h5 hu,
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ (t+1)^5 by positivity)]

private theorem heatDecay (h : rapidlyGrowing P) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset G) (m : ℕ) (x : S),
      (lazyMatrix P S ^ m) x x ≤ K / (m+1 : ℝ)^6 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let A := 24 * (moves P).card + 1
  have ha : 0 < A := Nat.succ_pos _
  let B : ℝ := (N + 1 : ℝ)^12
  let C : ℝ := 2 * (A:ℝ) ^ 6 * B
  have hb : 1 ≤ B := one_le_pow₀ (by simp)
  have hc : 1 ≤ C := by
    have ha' : 1 ≤ (A:ℝ) := by exact_mod_cast ha
    exact (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2)
      (one_le_pow₀ ha')).trans (le_mul_of_one_le_right (by positivity) hb)
  have hk : 0 < C := zero_lt_one.trans_le hc
  have hv (r : ℕ) : (r + 1 : ℝ)^12 ≤ B * P.growth r := by
    by_cases hr : N ≤ r
    · exact (show (r + 1 : ℝ)^12 ≤ P.growth r by exact_mod_cast hN r hr).trans
        (le_mul_of_one_le_left (by positivity) hb)
    · have hp : 1 ≤ (P.growth r:ℝ) := by
        exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le r
      exact le_trans (show (r + 1 : ℝ)^12 ≤ B by unfold B; gcongr; omega)
        (le_mul_of_one_le_right (by linarith) hp)
  refine ⟨2^6 * C, by positivity, fun S m x => ?_⟩
  let V (i : ℕ) := fun y => (lazyMatrix P S ^ i) y x
  have hu (i) : (V i ⬝ᵥ V i) * (i+1:ℝ)^6 ≤ C := by
    induction i with
    | zero =>
      have h0 := (returnStep P S 0 x).1
      change _ = V 0 ⬝ᵥ V 0 at h0
      rw [← h0]
      simpa using hc
    | succ i ih =>
      let r := Nat.sqrt ((i+1) / A)
      have hr : 24 * (moves P).card * r^2 ≤ i+1 := by
        have h' := Nat.mul_le_mul_left A (Nat.sqrt_le' ((i+1) / A))
        exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (h'.trans (Nat.mul_div_le _ _))
      have hw : i+1+1 ≤ A * (r+1)^2 := by
        have h' := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_sqrt' ((i+1)/A))
        rwa [Nat.mul_comm A]
      have hk' : 2 * ((i:ℝ)+1+1)^6 ≤ C * P.growth r := by
        have hh : (i:ℝ)+1+1 ≤ A * (r+1:ℝ)^2 := by exact_mod_cast hw
        calc
          _ ≤ 2 * (A * (r+1:ℝ)^2)^6 := by gcongr
          _ = 2 * (A:ℝ)^6 * (r+1:ℝ)^12 := by rw [mul_pow, ← pow_mul, mul_assoc]
          _ ≤ _ := by
            unfold C
            rw [mul_assoc (2 * (A:ℝ)^6)]
            exact mul_le_mul_of_nonneg_left (hv r) (by positivity)
      have hvv : (V (i+1) ⬝ᵥ V (i+1)) ≤ V i ⬝ᵥ lazyMatrix P S *ᵥ V i :=
        (returnStep P S i x).2.2.1
      have hle : V i ⬝ᵥ lazyMatrix P S *ᵥ V i ≤ V i ⬝ᵥ V i := (returnStep P S i x).2.2.2
      rw [Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right hvv (by positivity)).trans
        (descent (k := (moves P).card) (r := r) (by positivity)
          (by unfold dotProduct; exact sum_nonneg fun _ _ => mul_self_nonneg _) hle
          (Nat.cast_pos.mpr (P.growth_pos_of_finite P.finite_wordLength_le r)) hk'
          (by exact_mod_cast hr) ((volumeLoss P S (V i) r).trans ?_) ih)
      have hmass : ∑ y, |V i y| ≤ 1 := by
        unfold V
        simp only [abs_of_nonneg (powerNonneg P S i _ x)]
        exact massPower P S i x
      exact pow_le_one₀ (by positivity) hmass
  obtain ⟨i, hi⟩ : ∃ i, m = 2*i ∨ m = 2*i+1 := ⟨m / 2, by omega⟩
  have hle : (lazyMatrix P S ^ m) x x ≤ V i ⬝ᵥ V i := by
    rcases hi with hi | hi
    · rw [hi]; exact (returnStep P S i x).1.le
    · rw [hi, (returnStep P S i x).2.1]; exact (returnStep P S i x).2.2.2
  have hw : (m:ℝ)+1 ≤ 2 * (i+1:ℝ) := by exact_mod_cast (by omega : m+1 ≤ 2*(i+1))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (V i ⬝ᵥ V i) * (2 * (i+1:ℝ))^6 := mul_le_mul hle
      (pow_le_pow_left₀ (by positivity) hw _) (by positivity) ((powerNonneg P S m x x).trans hle)
    _ ≤ 2^6 * C := by rw [mul_pow]; linarith only [hu i]

private lemma finitePropagation {m : ℕ} (x y : D) (h : m < P.wordLength (x.val⁻¹ * y.val)) :
    (lazyMatrix P D ^ m) x y = 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    simp at h
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply sum_eq_zero
    intro z _
    by_cases hz : P.wordLength (x.val⁻¹ * z.val) ≤ 1
    · have hl := P.wordLength_mul_le (x.val⁻¹ * z.val) (z.val⁻¹ * y.val)
      rw [mul_assoc, mul_inv_cancel_left] at hl
      rw [ih z (by omega), mul_zero]
    have hne : x ≠ z := by rintro rfl; simp at hz
    simp [lazyMatrix, memMoves, hz, hne]

private def partialGreen (m : ℕ) := ∑ j ∈ Finset.range m, lazyMatrix P D ^ j

private lemma greenLimit {K : ℝ} (hp : (1 - lazyMatrix P D).PosDef)
    (hd : ∀ (m : ℕ) (x : D), (lazyMatrix P D ^ m) x x ≤ K / (m + 1 : ℝ) ^ 6) :
    Tendsto (partialGreen P D) atTop (nhds (1 - lazyMatrix P D)⁻¹) := by
  let L := lazyMatrix P D
  have hentry (x y : D) (m : ℕ) : (L^m) x y ≤ K / (m+1:ℝ)^6 := by
    have hs := (positiveWalk P D).pow m
    have h := hs.dotProduct_mulVec_nonneg (Pi.single x 1 - Pi.single y 1)
    rw [star_trivial, mulVec_sub, sub_dotProduct, single_dotProduct, single_dotProduct,
      mulVec_single_one, mulVec_single_one] at h
    simp only [Pi.sub_apply, Matrix.col_apply, one_mul, hs.1.isSymm.apply x y] at h
    unfold L
    linarith [hd m x, hd m y]
  have ht : Tendsto (fun m : ℕ => K / (m + 1 : ℝ) ^ 6) atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 6
    simpa only [div_pow, one_pow, zero_pow (by decide : 6 ≠ 0), mul_zero, ← mul_div_assoc,
      mul_one] using h.const_mul K
  have hlim : Tendsto (fun m : ℕ => L^m) atTop (nhds (0 : Matrix D D ℝ)) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => powerNonneg P D i x y) (hentry x y)
  have he (m : ℕ) : partialGreen P D m = (1 - L^m) * (1-L)⁻¹ := by
    rw [← geom_sum_mul_neg, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hp.det_pos.ne'.isUnit,
      Matrix.mul_one]
    rfl
  have ht' := (tendsto_const_nhds (x := (1 : Matrix D D ℝ)) |>.sub hlim).mul_const (1-L)⁻¹
  rw [sub_zero, Matrix.one_mul] at ht'
  exact ht'.congr fun m => (he m).symm

private lemma boundInterval {K : ℝ} (hk : 0 < K)
    (hd : ∀ (m : ℕ) (x : D), (lazyMatrix P D ^ m) x x ≤ K / (m + 1 : ℝ) ^ 6)
    {r m : ℕ} (hr : 0 < r) (hm : r ≤ m) (x : D) :
    (∑ j ∈ Finset.Ico r m, lazyMatrix P D ^ j) x x ≤ K / (r:ℝ)^5 := by
  let f (j : ℕ) := -K / (j:ℝ)^5
  rw [Matrix.sum_apply]
  refine le_trans (b := ∑ j ∈ Finset.Ico r m, (f (j+1) - f j)) (sum_le_sum ?_) ?_
  · intro j hj
    have hj' : (0:ℝ) < j := Nat.cast_pos.mpr (hr.trans_le (mem_Ico.mp hj).1)
    apply (hd j x).trans
    unfold f
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    nlinarith only [show 0 ≤ 4*(j:ℝ)^5 + 15*j^4 + 20*j^3 + 15*j^2 + 6*j + 1 by positivity]
  · rw [sum_Ico_sub f hm]
    unfold f
    rw [neg_div, neg_div]
    linarith [show 0 ≤ K / (m:ℝ)^5 by positivity]

private def cutoff (j : ℕ) := if j = 0 then 0 else radius j

private theorem series (h : rapidlyGrowing P) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Finset G,
      (1 - lazyMatrix P S).PosDef ∧
      ∃ (n : ℕ) (B : Fin n → Matrix S S ℝ),
        ∑ i, B i = (1 - lazyMatrix P S)⁻¹ ∧
        ∀ i, (B i).PosSemidef ∧ (∀ x y, 0 ≤ B i x y) ∧
          (∀ x y : S, 2 * radius i.val < P.wordLength (x.val⁻¹ * y.val) → B i x y = 0) ∧
          (∀ x, B i x x ≤ K / (radius i.val : ℝ)^5) := by
  obtain ⟨K, hk, hd⟩ := heatDecay P h
  have hk' : 1 ≤ K := by
    let U := ({1} : Finset G)
    simpa [Matrix.one_apply] using hd U 0 ⟨1, by simp [U]⟩
  refine ⟨K, hk, fun S => ⟨positiveLaplacian P S h, ?_⟩⟩
  let L := lazyMatrix P S
  let M := (univ : Finset (S × S)).sup (fun p => P.wordLength (p.1.val⁻¹ * p.2.val))
  let N := M + 1
  let Q (j : ℕ) := if j ≤ N then partialGreen P S (cutoff j) else (1 - L)⁻¹
  let B (i : ℕ) := Q (i+1) - Q i
  refine ⟨N+1, fun i => B i.val, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range B, show ∑ i ∈ Finset.range (N+1), B i = _ from
      sum_range_sub Q (N+1)]
    simp [Q, cutoff, partialGreen, L]
  intro i
  let r := cutoff i.val
  have hi := Nat.le_of_lt_succ i.isLt
  have hinterval (m : ℕ) (hm : r ≤ m) :
      partialGreen P S m - partialGreen P S r = ∑ j ∈ Finset.Ico r m, L ^ j :=
    (sum_Ico_eq_sub (fun j => L ^ j) hm).symm
  have hps (m : ℕ) : (∑ j ∈ Finset.Ico r m, L ^ j).PosSemidef :=
    Matrix.posSemidef_sum _ (fun j _ => (positiveWalk P S).pow j)
  have hn (m : ℕ) (x y : S) : 0 ≤ (∑ j ∈ Finset.Ico r m, L^j) x y := by
    rw [Matrix.sum_apply]
    exact sum_nonneg fun j _ => powerNonneg P S j x y
  change (B i.val).PosSemidef ∧ _
  dsimp only [B, Q]
  rw [ite_eq_left hi]
  by_cases hlt : i.val < N
  · let t := cutoff (i.val+1)
    have he : t = 2^i.val := by simp [t, cutoff, radius]
    have hr : r ≤ t := by
      rw [he]; unfold r cutoff radius
      split
      · exact Nat.zero_le _
      · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hr' : t ≤ 2 * radius i.val := by
      rw [he, radius, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [ite_eq_left (show i.val + 1 ≤ N from hlt), hinterval t hr]
    refine ⟨hps t, hn t, fun x y hxy => ?_, fun x => ?_⟩
    · rw [Matrix.sum_apply]
      exact sum_eq_zero fun j hj => finitePropagation P S _ _
        (lt_trans (mem_Ico.mp hj).2 (hr'.trans_lt hxy))
    · by_cases h0 : i.val = 0
      · have ht : t = 1 := by rw [he, h0, pow_zero]
        have hr0 : r = 0 := by simp [r,cutoff,h0]
        simpa [ht, hr0, h0, radius, Matrix.one_apply] using hk'
      · have he' : radius i.val = r := by simp [r,cutoff,h0]
        rw [he']
        exact boundInterval P S hk (hd S)
          (by unfold r cutoff; rw [ite_eq_right h0]; unfold radius; positivity) hr x
  · have he : i.val = M+1 := le_antisymm hi (not_lt.mp hlt)
    have hr : r = radius i.val := by simp [r,cutoff,he]
    rw [ite_eq_right (show ¬ i.val+1 ≤ N from hlt)]
    have hlim := (greenLimit P S (positiveLaplacian P S h) (hd S)).sub_const (partialGreen P S r)
    have heval (x y : S) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim x) y
    refine ⟨isClosed_setOfPred_posSemidef.mem_of_tendsto hlim ?_, fun x y =>
      ge_of_tendsto (heval x y) ?_, fun x y hxy => ?_, fun x => le_of_tendsto (heval x x) ?_⟩
    · filter_upwards [eventually_ge_atTop r] with m hm
      rw [hinterval m hm]
      exact hps m
    · filter_upwards [eventually_ge_atTop r] with m hm
      rw [hinterval m hm]
      exact hn m x y
    · have hw : P.wordLength (x.val⁻¹ * y.val) ≤ M := Finset.le_sup
        (f := fun p : S × S => P.wordLength (p.1.val⁻¹ * p.2.val)) (mem_univ (x,y))
      rw [he, radius, Nat.add_sub_cancel] at hxy
      have hh : M < 2 ^ M := Nat.lt_two_pow_self
      omega
    · filter_upwards [eventually_ge_atTop r] with m hm
      rw [hinterval m hm, ← hr]
      exact boundInterval P S hk (hd S) (by rw [hr]; unfold radius; positivity) hm x

private abbrev Field := EuclideanSpace ℝ D

private def extend (m : ℝ) (v : Field D) (x : G) : ℝ := if hx : x ∈ D then v ⟨x,hx⟩ else m

private def edgeSq (f : G → ℝ) : Sym2 G → ℝ :=
  Sym2.lift ⟨fun x y => (f x - f y)^2, fun _ _ => by dsimp; ring⟩

private lemma edgeIdentity (f : G → ℝ) (h : ∀ x ∉ D, f x = 0) :
    ∑ e ∈ frontier P D, edgeSq f e =
      ∑ s ∈ moves P, ((∑ x ∈ D, f x ^ 2) - ∑ x ∈ D, f x * f (x*s)) := by
  let w (x y : G) := f x * (f x - f y)
  let A (z : G) : Sym2 G → ℝ := Sym2.lift ⟨fun x y =>
    (if z = x then w x y else 0) + (if z = y then w y x else 0), fun x y => add_comm _ _⟩
  have hs (e : Sym2 G) : edgeSq f e = ∑ z ∈ D, A z e := by
    obtain ⟨x,y⟩ := e
    change (f x - f y)^2 = ∑ z ∈ D, ((if z = x then w x y else 0) +
      (if z = y then w y x else 0))
    have he (a b : G) : (if a ∈ D then w a b else 0) = w a b := by
      split
      · rfl
      · rename_i ha; simp [w, h a ha]
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', he, he]
    unfold w; ring
  have ha (x : G) (hx : x ∈ D) :
      ∑ e ∈ frontier P D, A x e = ∑ s ∈ moves P, w x (x*s) := by
    let H := (jumps P).image fun s => s(x, x*s)
    have hsub : H ⊆ frontier P D := fun _ he => mem_biUnion.mpr ⟨x,hx,he⟩
    have hzero (e : Sym2 G) (he : e ∈ frontier P D) (hn : e ∉ H) : A x e = 0 := by
      have hn' : x ∉ e := by
        intro h'
        obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp h'
        exact hn (mem_image.mpr ⟨_, (mulEdge P).mp ((touches P D).mp he).1, by simp⟩)
      obtain ⟨a,b⟩ := e
      rw [Sym2.mem_iff, not_or] at hn'
      change (if x = a then w a b else 0) + (if x = b then w b a else 0) = 0
      rw [ite_eq_right hn'.1, ite_eq_right hn'.2, add_zero]
    rw [← sum_subset hsub hzero]
    unfold H
    rw [sum_image (by
      intro a ha b hb hab
      rcases Sym2.eq_iff.mp hab with h | h
      · exact mul_left_cancel h.2
      · exact mul_left_cancel (h.2.trans h.1))]
    rw [← sum_erase_add _ (fun s => w x (x*s)) (show 1 ∈ moves P by simp [memMoves]),
      mul_one, show w x x = 0 by simp [w], add_zero]
    refine sum_congr rfl fun s h' => ?_
    have hne : x ≠ x*s := fun he =>
      (mem_erase.mp h').1 (mul_left_cancel (he.symm.trans (mul_one x).symm))
    change (if x = x then w x (x*s) else 0) + (if x = x*s then w (x*s) x else 0) = _
    simp [hne]
  simp_rw [hs]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ D, ∑ s ∈ moves P, w x (x*s) := sum_congr rfl ha
    _ = _ := by rw [sum_comm]; simp only [w, mul_sub, sum_sub_distrib, sq]

private def center (m : ℝ) : Field D := WithLp.toLp 2 fun _ => m

private def density (m : ℝ) := MetaMathlibExt.multivariateGaussianPDFReal (center D m)
  (1 - lazyMatrix P D)⁻¹

private lemma densityEdges (m : ℝ) (hp : (1 - lazyMatrix P D).PosDef) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v, density P D m v = c *
      ∏ e ∈ frontier P D, Real.exp (-(edgeSq (extend D m v) e) / (4 * (moves P).card)) := by
  refine ⟨((Real.sqrt (2 * Real.pi)) ^ Fintype.card D)⁻¹ *
    (Real.sqrt ((1 - lazyMatrix P D)⁻¹).det)⁻¹, by positivity, fun v => ?_⟩
  let f : D → ℝ := WithLp.ofLp (v - center D m)
  have he (x : G) : extend D m v x = cut D f x + m := by
    by_cases hx : x ∈ D
    · simp [extend, cut, f, center, hx]
    · simp [extend, cut, hx]
  have hh (e) : edgeSq (extend D m v) e = edgeSq (cut D f) e := by
    obtain ⟨x,y⟩ := e
    change (extend D m v x - extend D m v y)^2 = _
    rw [he, he, add_sub_add_right_eq_sub]; rfl
  unfold density MetaMathlibExt.multivariateGaussianPDFReal
  rw [Matrix.nonsing_inv_nonsing_inv _ hp.det_pos.ne'.isUnit, ← Real.exp_sum,
    ← sum_div, sum_neg_distrib]
  simp_rw [hh]
  rw [edgeIdentity P D _ (by intro x hx; simp [cut,hx]), cutSq, dirichlet,
      sub_mulVec, one_mulVec, dotProduct_sub]
  change _ * Real.exp (-(f ⬝ᵥ f - f ⬝ᵥ lazyMatrix P D *ᵥ f) / 2) = _
  have hk := moveCount P
  congr 2
  field_simp
  ring

private def signedRate (k x y : ℝ) := 1 - Real.exp (-(max 0 (x*y)) / k)

private def signed (m : ℝ) (v : Field D) : Sym2 G → ℝ :=
  Sym2.lift ⟨fun x y => signedRate (moves P).card (extend D m v x) (extend D m v y),
    fun x y => by dsimp [signedRate]; rw [mul_comm]⟩

private def signTest (m : ℝ) (v : Field D) : Sym2 G → ℝ :=
  Sym2.lift ⟨fun x y => 1 - Real.exp (-(max 0 (extend D m v x) * max 0 (extend D m v y)) /
    (moves P).card), fun x y => by dsimp; rw [mul_comm]⟩

omit [Group G] in
private lemma extendAt (m : ℝ) (v : Field D) (a : D) : extend D m v a.val = v a := by
  simp [extend]

private lemma signedValid (m : ℝ) (v : Field D) : valid (frontier P D) (signed P D m v) := by
  rintro ⟨x,y⟩ _
  change signedRate (moves P).card (extend D m v x) (extend D m v y) ∈ Set.Icc (0 : ℝ) 1
  unfold signedRate
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_left _ _)) (by positivity))), sub_le_self _ (Real.exp_pos _).le⟩

private lemma signedContinuous (m : ℝ) (e : Sym2 G) : Continuous fun v => signed P D m v e := by
  have hc (x) : Continuous fun v => extend D m v x := by
    by_cases hx : x ∈ D <;> simp only [extend, hx, dite_true, dite_false] <;> fun_prop
  obtain ⟨x,y⟩ := e
  change Continuous fun v => signedRate (moves P).card (extend D m v x) (extend D m v y)
  unfold signedRate
  fun_prop

private lemma positiveOnly (m : ℝ) (hm : 0 < m) (v : Field D) :
    prob P D (signTest P D m v) = prob P D (signed P D m v) := by
  classical
  let f := extend D m v
  let keep (e : Sym2 G) := ∀ x ∈ e, 0 < f x
  have he : signTest P D m v = fun e => if keep e then signed P D m v e else 0 := by
    funext e
    obtain ⟨x,y⟩ := e
    have hkeep : keep s(x,y) ↔ 0 < f x ∧ 0 < f y := by simp [keep, Sym2.mem_iff]
    change 1 - Real.exp (-(max 0 (f x) * max 0 (f y)) / (moves P).card) =
      if keep s(x,y) then signedRate (moves P).card (f x) (f y) else 0
    rw [hkeep]
    rcases le_or_gt (f x) 0 with hx | hx
    · simp [max_eq_left hx, not_lt.mpr hx]
    rcases le_or_gt (f y) 0 with hy | hy
    · simp [max_eq_left hy, not_lt.mpr hy]
    simp [signedRate, hx, hy, max_eq_right hx.le, max_eq_right hy.le,
      max_eq_right (mul_pos hx hy).le]
  rw [prob, prob, he, skipTrial]
  refine sum_congr rfl fun F hF => ?_
  by_cases hzero : mass (frontier P D) (signed P D m v) F = 0
  · simp [hzero]
  have success : leaves D F → leaves D (F.filter keep) := by
    rintro ⟨x,hx,hr⟩
    let A := fromEdgeSet (F : Set (Sym2 G))
    let B := fromEdgeSet ((F.filter keep : Finset (Sym2 G)) : Set (Sym2 G))
    have good {a b} (h : A.Adj a b) (hp : 0 < f a) : 0 < f b ∧ B.Adj a b := by
      obtain ⟨he,hn⟩ := (fromEdgeSet_adj _).mp h
      have hb : 0 < f b := by
        by_contra! hb
        apply hzero
        refine prod_eq_zero (mem_powerset.mp hF he) ?_
        rw [ite_eq_left (show s(a,b) ∈ F from he)]
        change signedRate (moves P).card (f a) (f b) = 0
        simp [signedRate, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hp.le hb)]
      exact ⟨hb, (fromEdgeSet_adj _).mpr
        ⟨mem_filter.mpr ⟨he, by simp [keep, Sym2.mem_iff, hp, hb]⟩, hn⟩⟩
    have transfer {a b} (w : A.Walk a b) (ha : 0 < f a) : B.Reachable a b := by
      induction w with
      | nil => exact .refl _
      | cons hadj w ih =>
        obtain ⟨hp,hb⟩ := good hadj ha
        exact hb.reachable.trans (ih hp)
    exact ⟨x,hx,(transfer hr.symm.some (by simpa [f, extend, hx] using hm)).symm⟩
  have both : leaves D (F.filter keep) ↔ leaves D F := by
    refine ⟨?_,success⟩
    rintro ⟨x,hx,hr⟩
    exact ⟨x,hx,hr.mono (fromEdgeSet_mono (by exact filter_subset _ _))⟩
  simp only [payoff, both]

open Classical in
private def reflect (U : Set G) : Field D ≃ₗᵢ[ℝ] Field D where
  toFun v := WithLp.toLp 2 (fun x : D => if x.val ∈ U then -v x else v x)
  invFun v := WithLp.toLp 2 (fun x : D => if x.val ∈ U then -v x else v x)
  left_inv v := by ext x; simp only; split <;> simp
  right_inv v := by ext x; simp only; split <;> simp
  map_add' v w := by ext x; simp; split <;> ring
  map_smul' c v := by ext x; simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun x _ => ?_
    change ‖if x.val ∈ U then -v x else v x‖ ^ 2 = ‖v x‖ ^ 2
    split <;> simp

private lemma closedFactor (k x y : ℝ) :
    Real.exp (-(-x-y)^2 / (4*k)) * (1 - signedRate k (-x) y) =
    Real.exp (-(x-y)^2 / (4*k)) * (1 - signedRate k x y) := by
  simp only [signedRate, sub_sub_cancel, ← Real.exp_add, neg_mul]
  congr 1
  rcases le_total 0 (x*y) with h | h
  · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h]; ring
  · rw [max_eq_right (neg_nonneg.mpr h), max_eq_left h]; ring

private lemma reflectedMass (m : ℝ) (hp : (1 - lazyMatrix P D).PosDef)
    (F : Finset (Sym2 G)) (hF : ¬ leaves D F) (v : Field D) :
    let U := {x | (fromEdgeSet (F : Set (Sym2 G))).Reachable 1 x}
    let w := reflect D U v
    density P D m w * mass (frontier P D) (signed P D m w) F =
      density P D m v * mass (frontier P D) (signed P D m v) F := by
  classical
  intro U w
  have hm (x) : extend D m w x = if x ∈ U then -extend D m v x else extend D m v x := by
    by_cases hx : x ∈ D
    · rw [extendAt D m w ⟨x,hx⟩, extendAt D m v ⟨x,hx⟩]; rfl
    have hn : x ∉ U := fun h => hF ⟨x,hx,h⟩
    simp [extend,hx,hn]
  obtain ⟨c, _, hd⟩ := densityEdges P D m hp
  rw [hd, hd, mass, mass, mul_assoc, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun e he => ?_
  obtain ⟨x,y⟩ := e
  have hxy := ((touches P D).mp he).1.ne
  have hc (h : s(x,y) ∈ F) : x ∈ U ↔ y ∈ U := by
    have ha := ((fromEdgeSet_adj (F : Set (Sym2 G))).mpr ⟨h,hxy⟩).reachable
    exact ⟨fun hx => Reachable.trans hx ha, fun hy => Reachable.trans hy ha.symm⟩
  let k : ℝ := (moves P).card
  let B (a b : ℝ) := Real.exp (-(a-b)^2 / (4*k)) *
    (if s(x,y) ∈ F then signedRate k a b else 1 - signedRate k a b)
  suffices h : B (extend D m w x) (extend D m w y) = B (extend D m v x) (extend D m v y) by
    unfold B at h
    by_cases hf : s(x,y) ∈ F
    · rw [ite_eq_left hf, ite_eq_left hf] at h ⊢; exact h
    · rw [ite_eq_right hf, ite_eq_right hf] at h ⊢; exact h
  rw [hm, hm]
  split_ifs with hx hy hy
  · unfold B signedRate
    rw [neg_mul_neg, show (-extend D m v x - -extend D m v y)^2 =
      (extend D m v x - extend D m v y)^2 by ring]
  · have hn : s(x,y) ∉ F := fun he => hy ((hc he).mp hx)
    unfold B; rw [ite_eq_right hn, ite_eq_right hn]; exact closedFactor _ _ _
  · have hn : s(x,y) ∉ F := fun he => hx ((hc he).mpr hy)
    have hb (a b : ℝ) : B a b = B b a := by
      unfold B signedRate; rw [mul_comm a b, show (a-b)^2 = (b-a)^2 by ring]
    rw [hb, hb (extend D m v x) (extend D m v y)]
    unfold B; rw [ite_eq_right hn, ite_eq_right hn]; exact closedFactor _ _ _
  · rfl

private lemma massLe {E : Type} [DecidableEq E] {W : Finset E} {p : E → ℝ} (hp : valid W p)
    (F : Finset E) : mass W p F ≤ 1 := by
  unfold mass
  apply Finset.prod_le_one₀
  · intro e he; split
    · exact (hp e he).1
    · exact sub_nonneg.mpr (hp e he).2
  · intro e he; split
    · exact (hp e he).2
    · exact sub_le_self _ (hp e he).1

private lemma densityIntegral (m : ℝ) (hp : (1 - lazyMatrix P D).PosDef) (H : Field D → ℝ) :
    (∫ v, H v ∂multivariateGaussian (center D m) (1 - lazyMatrix P D)⁻¹) =
    ∫ v, density P D m v * H v := by
  obtain ⟨c,hc,he⟩ := densityEdges P D m hp
  have hn (v) : 0 ≤ density P D m v := by
    rw [he]
    exact mul_nonneg hc (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hm : Measurable (density P D m) := by
    have hv (x : G) : Continuous fun v => extend D m v x := by
      by_cases hx : x ∈ D <;> simp only [extend, hx, dite_true, dite_false] <;> fun_prop
    have hw (e : Sym2 G) : Continuous fun v => edgeSq (extend D m v) e := by
      obtain ⟨x,y⟩ := e
      exact ((hv x).sub (hv y)).pow 2
    rw [funext he]
    exact measurable_const.mul (Finset.measurable_fun_prod _ fun e _ =>
      ((hw e).neg.div_const _).rexp.measurable)
  rw [MetaMathlibExt.multivariateGaussian_eq_withDensity _ hp.inv]
  change (∫ v, H v ∂volume.withDensity (fun x => ENNReal.ofReal (density P D m x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

private def polarity (t : ℝ) : ℝ := if t < 0 then -1 else if 0 < t then 1 else 0

private lemma polarityNeg (t : ℝ) : polarity (-t) = -polarity t := by
  rcases lt_trichotomy t 0 with h | h | h
  · simp [polarity, h, not_lt.mpr h.le, neg_pos.mpr h]
  · simp [polarity,h]
  · simp [polarity, h, not_lt.mpr h.le, neg_lt_zero.mpr h]

private theorem signComparison (hd : 1 ∈ D) (m : ℝ) (hm : 0 < m)
    (hp : (1 - lazyMatrix P D).PosDef) :
    let μ := multivariateGaussian (center D m) (1 - lazyMatrix P D)⁻¹
    1 - 2 * μ.real {v | v ⟨1, hd⟩ ≤ 0} ≤ ∫ v, prob P D (signTest P D m v) ∂μ := by
  classical
  intro μ
  let W := frontier P D
  let o : D := ⟨1,hd⟩
  let b (v : Field D) := polarity (v o)
  let w (F) (v : Field D) := mass W (signed P D m v) F
  have hb : Measurable b := by
    unfold b polarity
    refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const ?_
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const
  have hB (v) : |b v| ≤ 1 := by unfold b polarity; split_ifs <;> norm_num
  have wi (F) : Integrable (w F) μ := by
    have hcont : Continuous (w F) := by
      unfold w mass
      apply continuous_finsetProd
      intro e _
      by_cases h : e ∈ F <;> simp only [h, ite_true, ite_false]
      · exact signedContinuous P D m e
      · exact continuous_const.sub (signedContinuous P D m e)
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (massPositive (signedValid P D m v) F)]
    exact massLe (signedValid P D m v) F
  have bi : Integrable b μ := Integrable.of_bound hb.aestronglyMeasurable 1
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hB v)
  have wbi (F) : Integrable (fun v => w F v * b v) μ := by
    refine Integrable.of_bound ((wi F).aestronglyMeasurable.mul bi.aestronglyMeasurable) 1
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (massPositive (signedValid P D m v) F)]
    exact (mul_le_of_le_one_right (massPositive (signedValid P D m v) F) (hB v)).trans
      (massLe (signedValid P D m v) F)
  have cancel (F) (hf : ¬ leaves D F) : (∫ v, w F v * b v ∂μ) = 0 := by
    let U := {x | (fromEdgeSet (F : Set (Sym2 G))).Reachable 1 x}
    let J := reflect D U
    have he (v : Field D) : b (J v) = -b v := by
      have ho : o.val ∈ U := .refl _
      change polarity (if o.val ∈ U then -(v o) else v o) = -polarity (v o)
      rw [ite_eq_left ho, polarityNeg]
    let H (v : Field D) := density P D m v * (w F v * b v)
    have hh : (fun v => H (J v)) = fun v => -H v := by
      funext v
      unfold H
      rw [he, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc]
      exact congrArg (fun t => -(t * b v)) (reflectedMass P D m hp F hf v)
    have hi := J.measurePreserving.integral_comp J.toMeasurableEquiv.measurableEmbedding H
    rw [hh, integral_neg] at hi
    unfold μ
    rw [densityIntegral P D m hp]
    change (∫ v, H v) = 0
    linarith
  have hs (F) : (∫ v, w F v * b v ∂μ) ≤ ∫ v, w F v * payoff D F ∂μ := by
    by_cases h : leaves D F
    · simp only [payoff, h, ite_true, mul_one]
      apply integral_mono (wbi F) (wi F)
      intro v
      exact mul_le_of_le_one_right (massPositive (signedValid P D m v) F) (abs_le.mp (hB v)).2
    · simp [cancel F h, payoff,h]
  have hsum (v) : ∑ F ∈ W.powerset, w F v * b v = b v := trialConst W (signed P D m v) (b v)
  have hi : (∫ v, b v ∂μ) ≤ ∫ v, prob P D (signTest P D m v) ∂μ := by
    simp_rw [positiveOnly P D m hm]
    convert sum_le_sum (s := W.powerset) (fun F _ => hs F) using 1
    · rw [← integral_finsetSum _ (fun F _ => wbi F)]
      simp_rw [hsum]
    · rw [← integral_finsetSum _ (fun F _ => (wi F).mul_const (payoff D F))]; rfl
  apply le_trans _ hi
  let A := {v : Field D | v o ≤ 0}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hI : Integrable (A.indicator (1 : Field D → ℝ)) μ := (integrable_const _).indicator hA
  have hle : (∫ v, (1:ℝ) - 2 * A.indicator 1 v ∂μ) ≤ ∫ v, b v ∂μ := by
    refine integral_mono ((integrable_const _).sub (hI.const_mul 2)) bi (fun v => ?_)
    by_cases hv : v ∈ A
    · simp only [Set.indicator_of_mem hv, Pi.one_apply]
      linarith [(abs_le.mp (hB v)).1]
    · have hh : 0 < v o := lt_of_not_ge hv
      simp [Set.indicator_of_notMem hv, b, polarity, hh, not_lt.mpr hh.le]
  rw [integral_sub (integrable_const _) (hI.const_mul 2), integral_const_mul,
    integral_indicator_one hA, integral_const, probReal_univ, one_smul] at hle
  exact hle

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n × D)

private def localRows {n : ℕ} (K : ℝ) (w : Fin n × D → Space D n) : Prop :=
  (∀ a, ‖w a‖^2 ≤ K / (radius a.1.val : ℝ)^5) ∧
  (∀ a b, 0 ≤ ⟪w a, w b⟫) ∧ ∀ a b,
    2 * radius a.1.val < P.wordLength (a.2.val⁻¹ * b.2.val) → ⟪w a, w b⟫ = 0

private def active {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ) (T : Finset (Fin n × D))
    (z : Space D n) (e : Sym2 G) : Prop :=
  ∃ a ∈ T, a.2.val ∈ e ∧ A / radius a.1.val < ⟪w a, z⟫

open Classical in
private def switched {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ) (T : Finset (Fin n × D))
    (p : Sym2 G → ℝ) (z : Space D n) (e : Sym2 G) :=
  if active D w A T z e then 1 else p e

private def mixture {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ) (T : Finset (Fin n × D))
    (p : Sym2 G → ℝ) := ∫ z, prob P D (switched D w A T p z) ∂stdGaussian (Space D n)

omit [Group G] [DecidableEq G] in
private lemma activeMeas {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ)
    (T : Finset (Fin n × D)) (e : Sym2 G) : MeasurableSet {z | active D w A T z e} := by
  classical
  simp only [active, Set.ofPred_exists, Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro a
  by_cases h : a ∈ T ∧ a.2.val ∈ e
  · simp only [h.1, h.2, Set.ofPred_true, Set.univ_inter]
    exact measurableSet_lt measurable_const (by fun_prop)
  · rcases not_and_or.mp h with h | h <;> simp [h]

private lemma switchedIntegrable {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ)
    (T : Finset (Fin n × D)) (p : Sym2 G → ℝ) (hp : valid (frontier P D) p) :
    Integrable (fun z => prob P D (switched D w A T p z)) (stdGaussian (Space D n)) := by
  have hm : Measurable (fun z => prob P D (switched D w A T p z)) :=
    observable _ _ (fun e =>
      Measurable.ite (activeMeas D w A T e) measurable_const measurable_const)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine Eventually.of_forall fun z => ?_
  have hv : valid (frontier P D) (switched D w A T p z) := by
    intro e he; unfold switched; split
    · simp
    · exact hp _ he
  have h := drawBounds hv (payoffBounds D)
  unfold prob
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2

open scoped MatrixOrder

private def aggregate {n : ℕ} (w : Fin n × D → Space D n) (x : D) := ∑ i, w (i,x)

private def assemble {n : ℕ} (w : Fin n × D → Space D n) (m : ℝ) (z : Space D n) : Field D :=
  WithLp.toLp 2 fun x => m + ⟪aggregate D w x, z⟫

omit [Group G] [DecidableEq G] in
private lemma assemblyContinuous {n : ℕ} (w : Fin n × D → Space D n) (m : ℝ) :
    Continuous (assemble D w m) := by
  unfold assemble
  fun_prop

omit [Group G] in
private lemma gaussianImage {n : ℕ} (w : Fin n × D → Space D n) (m : ℝ)
    {Q : Matrix D D ℝ} (hw : ∀ x y, ⟪aggregate D w x, aggregate D w y⟫ = Q x y) :
    (stdGaussian _).map (assemble D w m) = multivariateGaussian (center D m) Q := by
  let M : Matrix D (Fin n × D) ℝ := fun x a => aggregate D w x a
  have hM : M * Mᵀ = Q := by
    ext x y
    rw [← hw, Matrix.mul_apply, PiLp.inner_apply]
    simp only [Real.inner_apply]
    rfl
  have he : assemble D w m = (center D m + ·) ∘ toEuclideanLin M := by
    funext z
    ext x
    change m + ⟪aggregate D w x, z⟫ = m + (M *ᵥ z.ofLp) x
    rw [PiLp.inner_apply]
    exact congrArg (m + ·) (Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply, mul_comm])
  rw [he, ← Measure.map_map (by fun_prop) (MetaMathlibExt.continuous_toEuclideanLin M).measurable,
    ← multivariateGaussian_zero_one,
    MetaMathlibExt.map_toEuclideanLin_multivariateGaussian M _ Matrix.PosSemidef.one,
    MetaMathlibExt.map_add_multivariateGaussian, map_zero, add_zero, Matrix.mul_one, hM]

omit [Group G] [DecidableEq G] in
private lemma rowsOfBlocks {n : ℕ} (B : Fin n → Matrix D D ℝ) (hb : ∀ i, (B i).PosSemidef) :
    ∃ w : Fin n × D → Space D n,
      (∀ i j x y, ⟪w (i,x), w (j,y)⟫ = if i = j then B i x y else 0) ∧
      ∀ x y, ⟪aggregate D w x, aggregate D w y⟫ = (∑ i, B i) x y := by
  classical
  let A (i) := CFC.sqrt (B i)
  have hs (i) : (A i).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B i))).1
  have ht (i) : A i * A i = B i := CFC.sqrt_mul_sqrt_self _ (hb i).nonneg
  let w : Fin n × D → Space D n := fun a => WithLp.toLp 2
    (fun b : Fin n × D => if a.1 = b.1 then A a.1 a.2 b.2 else 0)
  have hh (i j x y) : ⟪w (i,x), w (j,y)⟫ = if i = j then B i x y else 0 := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    change (∑ k, ∑ z, ⟪if i = k then A i x z else 0, if j = k then A j y z else 0⟫) = _
    rw [sum_eq_single i]
    · by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl, ← ht i, Matrix.mul_apply]
        refine sum_congr rfl fun z _ => ?_
        simp only [ite_true, Real.inner_apply, (hs i).isSymm.apply z y]
      · simp [h, Ne.symm h]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  refine ⟨w,hh,fun x y => ?_⟩
  simp only [aggregate, sum_inner, inner_sum, hh, sum_ite_eq', mem_univ, ite_true, Matrix.sum_apply]

private lemma scalePos (j : ℕ) : 0 < radius j := by unfold radius; positivity

private lemma reciprocalSum (n : ℕ) : ∑ i : Fin n, (1:ℝ) / radius i.val ≤ 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1:ℝ) / radius j)]
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have ht := summable_geometric_two.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
    rw [hasSum_geometric_two.tsum_eq] at ht
    simp only [radius, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, Nat.zero_sub,
      pow_zero, Nat.cast_one, div_one]
    simp only [div_pow, one_pow] at ht
    linarith

omit [Group G] in
private lemma rareNegative (m K : ℝ) (hm : 0 < m) (hK : 12 * K ≤ m ^ 2)
    {Q : Matrix D D ℝ} (hq : Q.PosSemidef) (o : D) (hd : Q o o ≤ 3 * K) :
    (multivariateGaussian (center D m) Q).real {v | v o ≤ 0} ≤ 1 / 4 := by
  let μ := multivariateGaussian (center D m) Q
  let L : Field D →L[ℝ] ℝ := PiLp.proj 2 (fun _ : D => ℝ) o
  have hX : MemLp (fun v : Field D => v o) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp L
  have he : (∫ v : Field D, v o ∂μ) = m := by
    change (∫ v, L v ∂μ) = m
    rw [ContinuousLinearMap.integral_comp_comm L IsGaussian.integrable_fun_id]
    unfold μ
    rw [integral_id_multivariateGaussian]; rfl
  have hh := meas_ge_le_variance_div_sq hX hm
  rw [he] at hh
  unfold μ at hh
  rw [variance_eval_multivariateGaussian hq] at hh
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  refine le_trans (measure_mono ?_) (hh.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    change v o ≤ 0 at hv
    change m ≤ |v o - m|
    linarith [neg_le_abs (v o - m)]
  · rw [div_le_iff₀ (by positivity)]; linarith

private theorem largeField (h : rapidlyGrowing P) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 < A → ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧
      ∀ S : Finset G, 1 ∈ S → ∃ (n : ℕ) (w : Fin n × S → Space S n),
        localRows P S K w ∧ 1 / 2 ≤ mixture P S w A univ (fun _ => p) := by
  obtain ⟨K, hk, hK⟩ := series P h
  refine ⟨K, hk, fun A ha => ?_⟩
  let m := 1 + 12*K
  let H := m + 3*A
  have hm : 0 < m := by unfold m; positivity
  have hh : 0 < H := by unfold H; positivity
  let p := 1 - Real.exp (-(H*H) / (moves P).card)
  have hp : 0 ≤ p := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (by positivity)))
  have hp' : p < 1 := sub_lt_self _ (Real.exp_pos _)
  refine ⟨p,hp,hp',fun S hS => ?_⟩
  obtain ⟨hl,n,B,hs,hb⟩ := hK S
  obtain ⟨w,hw,hprod⟩ := rowsOfBlocks S B (fun i => (hb i).1)
  let Q := (1 - lazyMatrix P S)⁻¹
  have hq : Q.PosSemidef := hl.inv.posSemidef
  have hg (x y) : ⟪aggregate S w x, aggregate S w y⟫ = Q x y := by rw [hprod, hs]
  have hw' : localRows P S K w := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i,x⟩
      rw [← real_inner_self_eq_norm_sq, hw, ite_eq_left rfl]
      exact (hb i).2.2.2 x
    · rintro ⟨i,x⟩ ⟨j,y⟩
      rw [hw]; split
      · exact (hb i).2.1 x y
      · exact le_rfl
    · rintro ⟨i,x⟩ ⟨j,y⟩ hxy
      rw [hw]; split
      · exact (hb i).2.2.1 x y hxy
      · rfl
  refine ⟨n,w,hw',?_⟩
  have hdiag (x : S) : Q x x ≤ 3 * K := by
    unfold Q
    rw [← hs, Matrix.sum_apply]
    calc
      _ ≤ ∑ i : Fin n, K * (1 / (radius i.val:ℝ)) := by
        apply sum_le_sum
        intro i _
        have hr : 1 ≤ (radius i.val:ℝ) := by exact_mod_cast scalePos i.val
        rw [← mul_div_assoc, mul_one]
        exact ((hb i).2.2.2 x).trans (div_le_div_of_nonneg_left hk.le (by linarith)
          (le_self_pow₀ hr (by decide)))
      _ ≤ _ := by
        rw [← mul_sum, mul_comm 3 K]; exact mul_le_mul_of_nonneg_left (reciprocalSum n) hk.le
  have hrare := rareNegative S m K hm (by unfold m; nlinarith) hq ⟨1,hS⟩ (hdiag _)
  have hs' := signComparison P S hS m hm hl
  dsimp only at hs'
  have hx : (1:ℝ)/2 ≤ ∫ v, prob P S (signTest P S m v) ∂multivariateGaussian (center S m) Q :=
    (show (1:ℝ)/2 ≤ 1 - 2 * (multivariateGaussian (center S m) Q).real
      {v | v ⟨1,hS⟩ ≤ 0} by linarith).trans hs'
  have hmeas : Measurable (fun v => prob P S (signTest P S m v)) := by
    simp_rw [positiveOnly P S m hm]
    exact observable _ _ (fun e => (signedContinuous P S m e).measurable)
  rw [← gaussianImage S w m hg, integral_map (assemblyContinuous S w m).measurable.aemeasurable
    hmeas.aestronglyMeasurable] at hx
  let y := fun z => signTest P S m (assemble S w m z)
  have hv (z) : valid (frontier P S) (y z) := by
    rintro ⟨x,v⟩ _
    unfold y signTest
    simp only [Sym2.lift_mk]
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (le_max_left _ _) (le_max_left _ _))) (by positivity))),
      sub_le_self _ (Real.exp_pos _).le⟩
  have hi : Integrable (fun z => prob P S (y z)) (stdGaussian (Space S n)) := by
    apply Integrable.of_bound
      (hmeas.comp (assemblyContinuous S w m).measurable).aestronglyMeasurable 1
    refine Eventually.of_forall fun z => ?_
    have hz := drawBounds (hv z) (payoffBounds S)
    change ‖trial (frontier P S) (y z) (payoff S)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  refine hx.trans (integral_mono hi (switchedIntegrable P S w A univ (fun _ => p)
    (fun _ _ => ⟨hp,hp'.le⟩)) ?_)
  intro z
  apply higher (hv z) _ _ (upward S)
  · intro e _
    unfold switched
    split
    · simp
    · exact ⟨hp,hp'.le⟩
  intro e he
  unfold switched
  split
  · exact (hv z e he).2
  rename_i hquiet
  have bound (x : G) (hxe : x ∈ e) : max 0 (extend S m (assemble S w m z) x) ≤ H := by
    apply max_le hh.le
    by_cases hx : x ∈ S
    · let b : S := ⟨x,hx⟩
      rw [extendAt S m _ b]
      change m + ⟪aggregate S w b,z⟫ ≤ m + 3*A
      rw [aggregate, sum_inner]
      apply add_le_add_right
      calc
        _ ≤ ∑ i : Fin n, (1 / (radius i.val:ℝ)) * A := by
          refine sum_le_sum fun i _ => ?_
          rw [div_mul_eq_mul_div, one_mul]
          exact le_of_not_gt fun h => hquiet ⟨(i,b),mem_univ _,hxe,h⟩
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (reciprocalSum n) ha.le
    · rw [extend, dite_eq_right hx]; unfold H; linarith
  obtain ⟨x,v⟩ := e
  have hmul := mul_le_mul (bound x (by simp)) (bound v (by simp)) (le_max_left _ _) hh.le
  unfold y signTest p
  simp only [Sym2.lift_mk, sub_le_sub_iff_left, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg hmul) (by positivity)

open Classical in
private def patch (x : G) (r : ℕ) :=
  (frontier P D).filter fun e => ∃ y ∈ e, P.wordLength (x⁻¹*y) ≤ 2*r

private abbrev link (F : Finset (Sym2 G)) := (fromEdgeSet (F : Set (Sym2 G))).Reachable

omit [Group G] in
private lemma firstContact {a b : G} {F W : Finset (Sym2 G)}
    (h : link (F ∪ W) a b) (hn : ¬ link F a b) : ∃ y, link F a y ∧ ∃ e ∈ W, y ∈ e := by
  by_contra! hh
  have aux {u v : G} (w : (fromEdgeSet ((F ∪ W : Finset (Sym2 G)) : Set (Sym2 G))).Walk u v)
      (hu : link F a u) : link F a v := by
    induction w with
    | nil => exact hu
    | @cons x y z hadj w ih =>
      obtain ⟨he,hne⟩ := (fromEdgeSet_adj _).mp hadj
      have hf := (mem_union.mp he).resolve_right fun he => hh x hu _ he (by simp)
      exact ih (hu.trans ((fromEdgeSet_adj _).mpr ⟨hf,hne⟩).reachable)
  exact hn (aux h.some (.refl _))

private lemma patchDistance (x : G) (r : ℕ) {u : G} (h : ∃ e ∈ patch P D x r, u ∈ e) :
    P.wordLength (x⁻¹*u) ≤ 2*r+1 := by
  classical
  obtain ⟨e,he,hu⟩ := h
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hu
  obtain ⟨ht,y,hy,hb⟩ := mem_filter.mp he
  rcases Sym2.mem_iff.mp hy with rfl | rfl
  · omega
  have hj := (mulEdge P).mp ((touches P D).mp ht).1.symm
  have h1 := (memMoves P).mp (mem_erase.mp hj).2
  have ha := P.wordLength_mul_le (x⁻¹*y) (y⁻¹*u)
  rw [mul_assoc, mul_inv_cancel_left] at ha
  omega

private lemma patchPath (x : G) (r : ℕ) (u : G) (hu : P.wordLength (x⁻¹ * u) ≤ 2 * r + 1) :
    ∃ B ⊆ patch P D x r, B.card ≤ 2*r+1 ∧ ∀ K, B ⊆ K → ¬ leaves D K →
      (link K 1 x ↔ link K 1 u) := by
  classical
  let W := patch P D x r
  have path (l : List (ι × Bool)) (y : G) (h : P.wordLength (x⁻¹*y) + l.length ≤ 2*r+1) :
      ∃ B ⊆ W, B.card ≤ l.length ∧ ∀ K, B ⊆ K → ¬ leaves D K →
        (link K 1 y ↔ link K 1 (y * P.wordProd l)) := by
    induction l generalizing y with
    | nil => exact ⟨∅, empty_subset _, by simp [P.wordProd_nil]⟩
    | cons a l ih =>
      obtain ⟨i,b⟩ := a
      let s := cond b (P.val i) (P.val i)⁻¹
      let z := y*s
      have hs : P.wordLength s ≤ 1 := (P.wordLength_le_iff _).mpr
        ⟨[(i,b)], le_rfl, by simp [s, P.wordProd_cons, P.wordProd_nil]⟩
      rw [List.length_cons] at h
      have hz : P.wordLength (x⁻¹*z) + l.length ≤ 2*r+1 := by
        have ha := P.wordLength_mul_le (x⁻¹*y) s
        rw [mul_assoc] at ha
        unfold z; omega
      obtain ⟨B,hB,hc,hw⟩ := ih z hz
      rw [P.wordProd_cons, ← mul_assoc, List.length_cons]
      by_cases he : s(y,z) ∈ W
      · refine ⟨insert s(y,z) B, insert_subset he hB,
          (card_insert_le _ _).trans (Nat.succ_le_succ hc), fun K hk hn => ?_⟩
        have ha := ((touches P D).mp (mem_filter.mp he).1).1
        have hr : link K y z := ((fromEdgeSet_adj _).mpr
          ⟨hk (mem_insert_self _ _), ha.ne⟩).reachable
        exact Iff.trans ⟨fun hy => hy.trans hr, fun hz => hz.trans hr.symm⟩
          (hw K ((subset_insert _ _).trans hk) hn)
      refine ⟨B,hB,hc.trans (Nat.le_succ _),fun K hk hn => ?_⟩
      refine Iff.trans ?_ (hw K hk hn)
      by_cases hyz : y = z
      · rw [hyz]
      have ha : (mulCayley (Set.range P.val)).Adj y z := by
        rw [mulEdge, jumps, mem_erase, memMoves, ne_eq, inv_mul_eq_one]
        exact ⟨hyz, by simpa [z] using hs⟩
      have hu' : ¬ (y ∈ D ∨ z ∈ D) := fun hd => he (mem_filter.mpr
        ⟨(touches P D).mpr ⟨ha,hd⟩, y, by simp, by omega⟩)
      exact iff_of_false (fun h' => hn ⟨y, fun hy => hu' (.inl hy), h'⟩)
        (fun h' => hn ⟨z, fun hz => hu' (.inr hz), h'⟩)
  obtain ⟨l,hl,he⟩ := (P.wordLength_le_iff _).mp hu
  obtain ⟨B,hB,hc,hw⟩ := path l x (by simpa using hl)
  exact ⟨B,hB,hc.trans hl, by simpa [he] using hw⟩

private theorem shortcut (x : G) (r : ℕ) (F : Finset (Sym2 G))
    (h : leaves D (F ∪ patch P D x r)) :
    ∃ B ⊆ patch P D x r, B.card ≤ 4*r + 2 ∧ leaves D (F ∪ B) := by
  by_cases he : leaves D F
  · exact ⟨∅,empty_subset _, by simp, by simpa using he⟩
  obtain ⟨z,hz,hr⟩ := h
  have hn : ¬ link F 1 z := fun h => he ⟨z,hz,h⟩
  obtain ⟨u,hu,hu'⟩ := firstContact hr hn
  obtain ⟨v,hv,hv'⟩ := firstContact hr.symm (fun h => hn h.symm)
  obtain ⟨B,hB,hb,h₁⟩ := patchPath P D x r u (patchDistance P D x r hu')
  obtain ⟨C,hC,hc,h₂⟩ := patchPath P D x r v (patchDistance P D x r hv')
  refine ⟨B ∪ C, union_subset hB hC, (card_union_le _ _).trans (by omega), ?_⟩
  by_contra hnone
  let K := F ∪ (B ∪ C)
  have hK : fromEdgeSet (F : Set (Sym2 G)) ≤ fromEdgeSet (K : Set (Sym2 G)) :=
    fromEdgeSet_mono (show F ⊆ K from subset_union_left)
  have step := (h₁ K (subset_union_left.trans subset_union_right) hnone).mpr (hu.mono hK)
  have step' := (h₂ K (subset_union_right.trans subset_union_right) hnone).mp step
  exact hnone ⟨z,hz,step'.trans (hv.symm.mono hK)⟩

omit [Group G] [DecidableEq G] in
private theorem translate {n : ℕ} (w : Space D n) (U : Set (Space D n)) (hU : MeasurableSet U)
    (ht : ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t → z - t • w ∈ U) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v)
    (hw : ‖w‖^2 ≤ v) :
    (stdGaussian _).real {z ∈ U | a < ⟪w,z⟫} ≤ Real.exp (-a^2 / (2*v)) *
      (stdGaussian _).real U := by
  let c := Real.exp (-a^2 / (2*v))
  let t := a/v
  have htn : 0 ≤ t := div_nonneg ha hv.le
  let S := {z ∈ U | a < ⟪w,z⟫}
  have hs : MeasurableSet S := by
    change MeasurableSet (U ∩ {z : Space D n | a < ⟪w,z⟫})
    exact hU.inter (measurableSet_lt (measurable_const (a := a))
      (show Measurable (fun z : Space D n => ⟪w,z⟫) by fun_prop))
  let φ := MetaMathlibExt.stdGaussianPDFReal (ι := Fin n × D)
  have hd (z : Space D n) (hz : z ∈ S) : φ z ≤ c * φ (z - t • w) := by
    unfold φ MetaMathlibExt.stdGaussianPDFReal
    rw [mul_left_comm c]
    unfold c
    rw [← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, norm_sub_sq_real, real_inner_smul_right, real_inner_comm w z,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg htn, mul_pow]
    have hh := mul_le_mul_of_nonneg_left hz.2.le htn
    have hq := mul_le_mul_of_nonneg_left hw (sq_nonneg t)
    have he : t^2 * v = a^2 / v := by unfold t; field_simp
    have he' : t * a = a^2 / v := by unfold t; field_simp
    linarith [show -a^2 / (2*v) = -(a^2 / v)/2 by ring]
  let μ := stdGaussian (Space D n)
  have hu : μ S ≤ ENNReal.ofReal c * μ U := by
    unfold μ Space
    rw [MetaMathlibExt.stdGaussian_eq_withDensity, withDensity_apply _ hs, withDensity_apply _ hU,
      ← lintegral_indicator hs, ← lintegral_indicator hU]
    let f (z : Space D n) := ENNReal.ofReal (φ z)
    have hf : Measurable f := MetaMathlibExt.measurable_stdGaussianPDFReal.ennreal_ofReal
    have hpres := measurePreserving_sub_right (volume : Measure (Space D n)) (t • w)
    change (∫⁻ z, S.indicator f z) ≤ ENNReal.ofReal c * ∫⁻ z, U.indicator f z
    rw [← hpres.lintegral_comp (hf.indicator hU),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    change S.indicator f z ≤ ENNReal.ofReal c * U.indicator f (z - t • w)
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (ht z hz.1 t htn)]
      exact (ENNReal.ofReal_le_ofReal (hd z hz)).trans_eq (ENNReal.ofReal_mul (Real.exp_pos _).le)
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hu
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hh
  exact hh

open Classical in
private def added {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ) (T : Finset (Fin n × D))
    (z : Space D n) := (frontier P D).filter (active D w A T z)

private lemma addedMeas {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ) (T : Finset (Fin n × D))
    (U : Finset (Sym2 G) → Prop) : MeasurableSet {z | U (added P D w A T z)} := by
  classical
  suffices aux : ∀ (W : Finset (Sym2 G)) (H : Finset (Sym2 G) → Prop),
      MeasurableSet {z | H (W.filter (active D w A T z))} from aux _ U
  intro W
  induction W using Finset.induction_on with
  | empty => intro H; by_cases h : H ∅ <;> simp [h]
  | @insert e W _ ih =>
    intro H
    let F := fun z => W.filter (active D w A T z)
    have he : {z | H ((insert e W).filter (active D w A T z))} =
        ({z | active D w A T z e} ∩ {z | H (insert e (F z))}) ∪
        ({z | active D w A T z e}ᶜ ∩ {z | H (F z)}) := by
      ext z; by_cases h : active D w A T z e <;> simp [F, filter_insert, h]
    rw [he]
    exact ((activeMeas D w A T e).inter (ih (fun f => H (insert e f)))).union
      ((activeMeas D w A T e).compl.inter (ih H))

private lemma forced {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ) (T : Finset (Fin n × D))
    (p : Sym2 G → ℝ) (z : Space D n) :
    prob P D (switched D w A T p z) = trial (frontier P D) p
      (fun F => payoff D (F ∪ added P D w A T z)) := by
  classical
  let S := added P D w A T z
  have hs : S ⊆ frontier P D := filter_subset _ _
  have ht := setTrial p S (frontier P D) hs (payoff D)
  refine Eq.trans ?_ (ht.trans ?_)
  · refine sum_congr rfl fun F _ => congrArg (· * payoff D F) ?_
    unfold mass
    refine prod_congr rfl fun e he => ?_
    simp [switched, S, added, he]
  · refine congrArg (trial (frontier P D) p) (funext fun F => congrArg (payoff D) ?_)
    ext e
    simp [S]

open Classical in
private lemma connectionBonus (x : G) (r : ℕ) (F : Finset (Sym2 G)) (q : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let L := patch P D x r
    let p := fun e => if e ∈ L then q else 0
    payoff D F + (if ¬ leaves D F ∧ leaves D (F ∪ L) then q^(4*r+2) else 0) ≤
      trial (frontier P D) p (fun B => payoff D (F ∪ B)) := by
  intro L p
  have hv : valid (frontier P D) p := by
    intro e _; unfold p; split <;> first | exact hq | simp
  split
  next h =>
    obtain ⟨S, hs, hc, hle⟩ := shortcut P D x r F h.2
    have hsw : S ⊆ frontier P D := hs.trans (filter_subset _ _)
    have he : ∏ e ∈ S, p e = q^S.card := by
      rw [← prod_const]
      exact prod_congr rfl fun e h => ite_eq_left (hs h)
    rw [payoff, ite_eq_right h.1, zero_add]
    refine (pow_le_pow_of_le_one hq.1 hq.2 hc).trans ?_
    rw [← he, ← allRequired p _ S hsw]
    apply compare hv
    intro B _
    split
    next hsb =>
      have hi := upward D (show F ∪ S ⊆ F ∪ B from union_subset_union (Subset.refl _) hsb)
      simpa only [payoff, hle, ite_true] using hi
    next => exact (payoffBounds D _).1
  next =>
    rw [add_zero]
    exact (trialConst _ p _).symm.le.trans (compare hv (fun B _ => upward D subset_union_left))

private lemma localDecrease {n : ℕ} {w : Fin n × D → Space D n} {K : ℝ}
    (hw : localRows P D K w) (A : ℝ) (T : Finset (Fin n × D)) (a : Fin n × D)
    (z : Space D n) (t : ℝ) (ht : 0 ≤ t) :
    added P D w A T (z - t • w a) ⊆ added P D w A T z ∧
    added P D w A T z ⊆ added P D w A T (z - t • w a) ∪ patch P D a.2.val (radius a.1.val) := by
  classical
  constructor
  · intro e he
    obtain ⟨he, b, hb, hx, hu⟩ := mem_filter.mp he
    rw [inner_sub_right, real_inner_smul_right] at hu
    exact mem_filter.mpr ⟨he,b,hb,hx,hu.trans_le (sub_le_self _ (mul_nonneg ht (hw.2.1 b a)))⟩
  intro e he
  obtain ⟨he,b,hb,hx,hu⟩ := mem_filter.mp he
  by_cases h : P.wordLength (a.2.val⁻¹ * b.2.val) ≤ 2 * radius a.1.val
  · exact mem_union_right _ (mem_filter.mpr ⟨he, _, hx, h⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨he,b,hb,hx,?_⟩)
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (w a) (w b),
    hw.2.2 a b (lt_of_not_ge h), mul_zero, sub_zero]
  exact hu

private lemma price (r : ℕ) (hr : 1 ≤ r) (A B K : ℝ) (hk : 0 < K) (hb : 0 < B)
    (hab : 12 * B * K ≤ A ^ 2) :
    Real.exp (-(A / r)^2 / (2 * (K / (r:ℝ)^5))) ≤ Real.exp (-B * r) ^ (4*r+2) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  field_simp
  have h₁ : 4 * (r:ℝ) + 2 ≤ 6 * (r:ℝ)^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hab (sq_nonneg (r:ℝ)),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ B*K by positivity)]

omit [DecidableEq G] in
private lemma leavesMono {E F : Finset (Sym2 G)} (h : E ⊆ F) (he : leaves D E) : leaves D F := by
  obtain ⟨y,hy,hr⟩ := he
  exact ⟨y,hy,hr.mono (fromEdgeSet_mono (by exact h))⟩

private lemma trialIntegral {X E : Type} [DecidableEq E] [MeasurableSpace X]
    (μ : Measure X) (W : Finset E) (p : E → ℝ) (H : Finset E → X → ℝ)
    (hi : ∀ F, Integrable (H F) μ) :
    Integrable (fun z => trial W p (fun F => H F z)) μ ∧
    (∫ z, trial W p (fun F => H F z) ∂μ) = trial W p (fun F => ∫ z, H F z ∂μ) := by
  have hh (F) (_ : F ∈ W.powerset) := (hi F).const_mul (mass W p F)
  unfold trial
  refine ⟨integrable_finsetSum _ hh, ?_⟩
  rw [integral_finsetSum _ hh]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

private lemma paid {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ) (T : Finset (Fin n × D))
    (F : Finset (Sym2 G)) :
    Integrable (fun z => payoff D (F ∪ added P D w A T z)) (stdGaussian (Space D n)) := by
  have h : MeasurableSet {z | leaves D (F ∪ added P D w A T z)} :=
    addedMeas P D w A T (fun J => leaves D (F ∪ J))
  have hm : Measurable (fun z => payoff D (F ∪ added P D w A T z)) :=
    Measurable.ite h measurable_const measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact Eventually.of_forall fun z => by unfold payoff; split <;> simp

private lemma conditionOnBonds {n : ℕ} (w : Fin n × D → Space D n) (A : ℝ)
    (T : Finset (Fin n × D)) (p : Sym2 G → ℝ) :
    mixture P D w A T p = trial (frontier P D) p (fun F =>
      ∫ z, payoff D (F ∪ added P D w A T z) ∂stdGaussian (Space D n)) := by
  unfold mixture
  simp_rw [forced]
  exact (trialIntegral _ _ _ _ (paid P D w A T)).2

private lemma lossBound {n : ℕ} {w : Fin n × D → Space D n} {A B K : ℝ}
    (hw : localRows P D K w) (hk : 0 < K) (hb : 0 < B) (ha : 0 < A) (hab : 12 * B * K ≤ A ^ 2)
    (T : Finset (Fin n × D)) (a : Fin n × D) (F : Finset (Sym2 G)) :
    let r := radius a.1.val
    let L := patch P D a.2.val r
    let q := Real.exp (-B * r)
    let ν := stdGaussian (Space D n)
    (∫ z, payoff D (F ∪ added P D w A (insert a T) z) ∂ν) ≤
      ∫ z, trial (frontier P D) (fun e => if e ∈ L then q else 0)
        (fun J => payoff D ((F ∪ J) ∪ added P D w A T z)) ∂ν := by
  classical
  intro r L q ν
  let E (z) := F ∪ added P D w A T z
  let E' (z) := F ∪ added P D w A (insert a T) z
  let U := {z | ¬ leaves D (E z) ∧ leaves D (E z ∪ L)}
  let V := {z ∈ U | A / r < ⟪w a,z⟫}
  have hu : MeasurableSet U := addedMeas P D w A T
    (fun J => ¬ leaves D (F ∪ J) ∧ leaves D ((F ∪ J) ∪ L))
  have hv : MeasurableSet V := hu.inter (measurableSet_lt (measurable_const (a := A / r))
    (show Measurable (fun z : Space D n => ⟪w a,z⟫) by fun_prop))
  have hr : 0 < r := scalePos _
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (by positivity))⟩
  have hdown (z) (hz : z ∈ U) (t : ℝ) (ht : 0 ≤ t) : z - t • w a ∈ U := by
    obtain ⟨h₁,h₂⟩ := localDecrease P D hw A T a z t ht
    refine ⟨fun h => hz.1 (leavesMono D (union_subset_union (Subset.refl _) h₁) h),
      leavesMono D ?_ hz.2⟩
    exact union_subset (union_subset (subset_union_left.trans subset_union_left)
      (h₂.trans (union_subset_union subset_union_right (Subset.refl _)))) subset_union_right
  have hprice : ν.real V ≤ q ^ (4*r+2) * ν.real U := by
    refine (translate D (w a) U hu hdown (a := A / r) (v := K / (r:ℝ)^5)
      (by positivity) (by positivity) (hw.1 a)).trans ?_
    exact mul_le_mul_of_nonneg_right (price r hr A B K hk hb hab) measureReal_nonneg
  have hl (z) : payoff D (E' z) ≤ payoff D (E z) + V.indicator (1 : Space D n → ℝ) z := by
    have hn : 0 ≤ V.indicator (1 : Space D n → ℝ) z := by
      by_cases hz : z ∈ V <;> simp [hz]
    have hn' := (payoffBounds D (E z)).1
    by_cases hex : leaves D (E' z)
    · by_cases h : leaves D (E z)
      · simp only [payoff,h,hex,ite_true]; linarith
      have hs : E' z ⊆ E z ∪ L := by
        refine union_subset (subset_union_left.trans subset_union_left) ?_
        intro e he
        obtain ⟨hW, b, hb', hmem, hbig⟩ := mem_filter.mp he
        rcases mem_insert.mp hb' with heq | hb'
        · subst b
          exact mem_union_right _ (mem_filter.mpr ⟨hW,_,hmem,by simp⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hW,b,hb',hmem,hbig⟩))
      have hv' : z ∈ V := by
        refine ⟨⟨h, leavesMono D hs hex⟩, ?_⟩
        by_contra! hquiet
        refine h (leavesMono D (union_subset_union (Subset.refl F) ?_) hex)
        intro e he
        obtain ⟨he,b,hb',hmem,hbig⟩ := mem_filter.mp he
        rcases mem_insert.mp hb' with heq | hb'
        · subst b; exact (hquiet.not_gt hbig).elim
        · exact mem_filter.mpr ⟨he,b,hb',hmem,hbig⟩
      rw [Set.indicator_of_mem hv', Pi.one_apply]
      exact (payoffBounds D _).2.trans (le_add_of_nonneg_left hn')
    · rw [payoff, ite_eq_right hex]
      exact add_nonneg hn' hn
  let f (z) := payoff D (E z)
  let c := q ^ (4*r+2)
  have hf : Integrable f ν := paid P D w A T F
  have hU : Integrable (U.indicator (1 : Space D n → ℝ)) ν := (integrable_const _).indicator hu
  have hV : Integrable (V.indicator (1 : Space D n → ℝ)) ν := (integrable_const _).indicator hv
  refine (integral_mono (paid P D w A (insert a T) F) (hf.add hV) hl).trans ?_
  refine le_trans (b := ∫ z, f z + c * U.indicator 1 z ∂ν) ?_ ?_
  · change (∫ z, f z + V.indicator 1 z ∂ν) ≤ _
    rw [integral_add hf hV, integral_add hf (hU.const_mul c), integral_const_mul,
      integral_indicator_one hu, integral_indicator_one hv]
    exact add_le_add_right hprice _
  · refine integral_mono (hf.add (hU.const_mul c)) (trialIntegral ν _ _ _
      (fun J => paid P D w A T (F ∪ J))).1 (fun z => ?_)
    have ht := connectionBonus P D a.2.val r (E z) q hq
    have he (J : Finset (Sym2 G)) : (F ∪ J) ∪ added P D w A T z = E z ∪ J := by
      unfold E; rw [union_right_comm]
    simp only [he]
    change payoff D (E z) + c * U.indicator 1 z ≤ _
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      change ¬ leaves D (E z) ∧ leaves D (E z ∪ patch P D a.2.val r) at hz
      dsimp only at ht
      rw [ite_eq_left hz] at ht
      exact ht
    · rw [Set.indicator_of_notMem hz, mul_zero]
      change ¬ (¬ leaves D (E z) ∧ leaves D (E z ∪ patch P D a.2.val r)) at hz
      simpa only [hz, ite_false] using ht

private theorem replaceOne {n : ℕ} {w : Fin n × D → Space D n} {A B K : ℝ}
    (hw : localRows P D K w) (hk : 0 < K) (hb : 0 < B) (ha : 0 < A) (hab : 12 * B * K ≤ A ^ 2)
    (T : Finset (Fin n × D)) (a : Fin n × D) (p : Sym2 G → ℝ)
    (hp : valid (frontier P D) p) :
    let r := radius a.1.val
    mixture P D w A (insert a T) p ≤ mixture P D w A T (fun e =>
      if e ∈ patch P D a.2.val r then p e + (1-p e)*Real.exp (-B*r) else p e) := by
  intro r
  let q (e : Sym2 G) := if e ∈ patch P D a.2.val r then Real.exp (-B*r) else 0
  have he : (fun e => if e ∈ patch P D a.2.val r then p e + (1-p e)*Real.exp (-B*r) else p e) =
      fun e => p e + (1-p e)*q e := by
    funext e; unfold q; split <;> ring
  rw [he, conditionOnBonds, conditionOnBonds, superpose]
  apply compare hp
  intro F _
  refine (lossBound P D hw hk hb ha hab T a F).trans_eq ?_
  have hh := trialIntegral (stdGaussian (Space D n)) (frontier P D) q _
    (fun J => paid P D w A T (F ∪ J))
  exact hh.2

omit [DecidableEq G] in
private lemma coverWords (n : ℕ) :
    ∃ T : Finset G, T.card ≤ (moves P).card ^ n ∧ ∀ x, P.wordLength x ≤ n → x ∈ T := by
  classical
  induction n with
  | zero => exact ⟨{1}, by simp, by simp [P.wordLength_eq_zero_iff]⟩
  | succ n ih =>
    obtain ⟨T, ht, hc⟩ := ih
    refine ⟨((moves P) ×ˢ T).image (fun p => p.1 * p.2), card_image_le.trans ?_, fun x hx => ?_⟩
    · rw [card_product, pow_succ']; exact Nat.mul_le_mul_left _ ht
    obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff _).mp hx
    cases l with
    | nil =>
      rw [P.wordProd_nil]
      exact mem_image.mpr ⟨(1,1),mem_product.mpr ⟨by simp [memMoves], hc 1 (by simp)⟩,one_mul _⟩
    | cons a l =>
      obtain ⟨i,b⟩ := a
      let s := cond b (P.val i) (P.val i)⁻¹
      have hs : s ∈ moves P := (memMoves P).mpr ((P.wordLength_le_iff _).mpr
        ⟨[(i,b)],le_rfl,by simp [s,P.wordProd_cons,P.wordProd_nil]⟩)
      rw [P.wordProd_cons]
      exact mem_image.mpr ⟨(s, P.wordProd l),mem_product.mpr ⟨hs,
        hc _ ((P.wordLength_wordProd_le l).trans (Nat.le_of_succ_le_succ hl))⟩,rfl⟩

private lemma loadBound (r : ℕ) (e : Sym2 G) :
    (univ.filter (fun x : D => e ∈ patch P D x.val r)).card ≤ 2 * (moves P).card^(2*r) := by
  classical
  obtain ⟨T,ht,hw⟩ := coverWords P (2*r)
  obtain ⟨a,b⟩ := e
  let F := fun p : G × G => p.1 * p.2⁻¹
  let U := ({a,b} : Finset G) ×ˢ T
  apply le_trans (b := (U.image F).card)
  · refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro x hx
    obtain ⟨_,y,hy,hd⟩ := mem_filter.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨(y,x.val⁻¹*y), mem_product.mpr
      ⟨by simpa [Sym2.mem_iff] using hy, hw _ hd⟩, by simp [F]⟩
  refine card_image_le.trans ?_
  unfold U
  rw [card_product]
  exact Nat.mul_le_mul (by simpa using card_insert_le a ({b} : Finset G)) ht

private def cost {n : ℕ} (B : ℝ) (a : Fin n × D) (e : Sym2 G) : ℝ :=
  if e ∈ patch P D a.2.val (radius a.1.val) then Real.exp (-B * radius a.1.val) else 0

private lemma totalCost : ∃ B : ℝ, 0 < B ∧ ∀ (S : Finset G) (n : ℕ) (e : Sym2 G),
    ∑ a : Fin n × S, cost P S B a e ≤ 1 / 2 := by
  let k : ℝ := (moves P).card
  have hk : 1 ≤ k := by
    unfold k; exact_mod_cast card_pos.mpr (show (moves P).Nonempty from ⟨1, by simp [memMoves]⟩)
  let B := 2 * Real.log k + Real.log 16 + 1
  have hb : 0 < B := by
    unfold B
    linarith [Real.log_nonneg hk, Real.log_pos (by norm_num : (1:ℝ)<16)]
  refine ⟨B,hb,fun S n e => ?_⟩
  have hscale (r : ℕ) (hr : 1 ≤ r) :
      2 * k^(2*r) * Real.exp (-B*r) ≤ (1 / (r:ℝ)) / 8 := by
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have he : k^(2*r) = Real.exp ((2 * r : ℝ) * Real.log k) := by
      rw [show (2 * r : ℝ) = ((2*r : ℕ) : ℝ) by push_cast; rfl,
        ← Real.log_pow, Real.exp_log (by positivity)]
    rw [he, mul_assoc, ← Real.exp_add]
    have hu : Real.exp (2 * r * Real.log k + -B * r) ≤ (16 * (r:ℝ))⁻¹ := by
      rw [← inv_le_inv₀ (show 0 < (16 * (r:ℝ))⁻¹ by positivity) (Real.exp_pos _),
        inv_inv, ← Real.exp_neg]
      calc
        _ ≤ Real.exp (Real.log 16) * Real.exp r := by
          rw [Real.exp_log (by norm_num : (0:ℝ)<16)]
          gcongr
          linarith [Real.add_one_le_exp (r:ℝ)]
        _ ≤ _ := by
          rw [← Real.exp_add, Real.exp_le_exp]
          unfold B
          nlinarith [Real.log_pos (by norm_num : (1:ℝ)<16)]
    exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans (by
      exact le_of_eq (by ring))
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : Fin n, (1 / (radius i.val:ℝ)) / 8 := by
      refine sum_le_sum fun i _ => ?_
      let r := radius i.val
      change (∑ x : S, if e ∈ patch P S x.val r then Real.exp (-B*r) else 0) ≤ _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hct : ((univ.filter (fun x : S => e ∈ patch P S x.val r)).card : ℝ) ≤
          2 * k ^ (2*r) := by unfold k; exact_mod_cast loadBound P S r e
      exact (mul_le_mul_of_nonneg_right hct (Real.exp_pos _).le).trans (hscale r (scalePos i.val))
    _ ≤ _ := by rw [← sum_div]; linarith [reciprocalSum n]

private theorem independentExits (h : rapidlyGrowing P) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∀ S : Finset G, 1 ∈ S → 1/2 ≤ prob P S (fun _ => p) := by
  obtain ⟨K, hk, hK⟩ := largeField P h
  obtain ⟨B,hb,hB⟩ := totalCost P
  let A := 12 * B * K + 1
  have ha : 0 < A := by unfold A; positivity
  have hab : 12 * B * K ≤ A^2 := by unfold A; nlinarith
  obtain ⟨p,hp,hp',hdom⟩ := hK A ha
  let b := (1+p)/2
  have hb' : b < 1 := by unfold b; linarith
  refine ⟨b,by unfold b; positivity,hb',fun S hS => ?_⟩
  obtain ⟨n,w,hw,hs⟩ := hdom S hS
  let W := frontier P S
  have hi (T : Finset (Fin n × S)) (u : Sym2 G → ℝ)
      (hl : ∀ e ∈ W, p ≤ u e)
      (hu : ∀ e ∈ W, u e + (1-p) * (∑ a ∈ T, cost P S B a e) ≤ b) :
      mixture P S w A T u ≤ prob P S (fun _ => b) := by
    have upper (e) (he : e ∈ W) : u e ≤ b := by
      have hn : 0 ≤ ∑ a ∈ T, cost P S B a e := by
        apply sum_nonneg
        intro a _; unfold cost; split <;> positivity
      exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp'.le) hn)).trans (hu _ he)
    have hv : valid W u := fun e he => ⟨hp.trans (hl e he), (upper e he).trans hb'.le⟩
    induction T using Finset.induction_on generalizing u with
    | empty =>
      have he : mixture P S w A ∅ u = prob P S u := by
        have hempty (z : Space S n) : switched S w A ∅ u z = u := by
          funext e; simp [switched, active]
        simp only [mixture, hempty, integral_const, probReal_univ, one_smul]
      rw [he]
      exact higher hv (fun _ _ => ⟨by unfold b; positivity,hb'.le⟩) upper (upward S)
    | @insert a T ht ih =>
      let r := radius a.1.val
      let u' := fun e => if e ∈ patch P S a.2.val r then u e + (1-u e) * Real.exp (-B*r) else u e
      have eq (e) : u' e = u e + (1-u e) * cost P S B a e := by
        unfold u' cost r; split <;> ring
      have hn (e) : 0 ≤ cost P S B a e := by unfold cost; split <;> positivity
      have hl' (e) (he : e ∈ W) : p ≤ u' e := by
        rw [eq]
        exact (hl e he).trans (le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr (hv e he).2) (hn e)))
      have hu' (e) (he : e ∈ W) : u' e + (1-p) * (∑ i ∈ T, cost P S B i e) ≤ b := by
        have h := hu e he
        rw [sum_insert ht] at h
        rw [eq]
        linarith only [h, mul_le_mul_of_nonneg_right (hl e he) (hn e)]
      have hup (e) (he : e ∈ W) : u' e ≤ b := by
        have hh : 0 ≤ ∑ i ∈ T, cost P S B i e := by
          apply sum_nonneg; intros; unfold cost; split <;> positivity
        exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp'.le) hh)).trans (hu' _ he)
      exact (replaceOne P S hw hk hb ha hab T a u hv).trans
        (ih u' hl' hu' hup (fun e he => ⟨hp.trans (hl' _ he), (hup _ he).trans hb'.le⟩))
  refine hs.trans (hi univ (fun _ => p) (fun _ _ => le_rfl) (fun e _ => ?_))
  unfold b
  linarith [mul_le_mul_of_nonneg_left (hB S n e) (sub_nonneg.mpr hp'.le)]

private lemma cylinder (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    prob P D (fun _ => p) ≤ (gbernoulliLaw p hp hp').real {ω | ∃ x ∉ D,
      x ∈ gcluster (mulCayley (Set.range P.val)) ω 1} := by
  classical
  let W := frontier P D
  let μ := gbernoulliLaw (V := G) p hp hp'
  let test (F : Finset (Sym2 G)) := (W : Set (Sym2 G)).pi
    (fun e => ({decide (e ∈ F)} : Set Bool))
  have : IsProbabilityMeasure μ := by unfold μ gbernoulliLaw; infer_instance
  have hd : (↑W.powerset : Set (Finset (Sym2 G))).PairwiseDisjoint test := by
    intro A hA B hB hne
    refine Set.disjoint_left.mpr fun ω ha hb => hne ?_
    ext e
    by_cases he : e ∈ W
    · have h₁ : ω e = decide (e ∈ A) := ha e he
      have h₂ : ω e = decide (e ∈ B) := hb e he
      exact decide_eq_decide.mp (h₁.symm.trans h₂)
    exact iff_of_false (fun ha => he (mem_powerset.mp hA ha)) (fun hb => he (mem_powerset.mp hB hb))
  have hm (F : Finset (Sym2 G)) : μ.real (test F) = mass W (fun _ => p) F := by
    unfold test μ gbernoulliLaw mass
    rw [measureReal_def, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
      ENNReal.toReal_prod]
    refine prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ F
    · rw [decide_eq_true he, ite_eq_left he,
        ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
          (measurableSet_singleton true) rfl (by simp), ENNReal.coe_toReal]
      rfl
    · rw [decide_eq_false he, ite_eq_right he,
        ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
          (measurableSet_singleton false) (by simp) rfl, ENNReal.coe_toReal]
      rfl
  let T := W.powerset.filter (leaves D)
  have hu : μ.real (⋃ F ∈ T, test F) = prob P D (fun _ => p) := by
    have ht : (T : Set _).PairwiseDisjoint test :=
      fun _ ha _ hb => hd (mem_filter.mp ha).1 (mem_filter.mp hb).1
    rw [measureReal_biUnion_finset (μ := μ) (s := T) (f := test) ht
      (fun _ _ => MeasurableSet.pi W.finite_toSet.countable (fun _ _ => measurableSet_singleton _))
      (fun _ _ => measure_ne_top _ _)]
    simp only [T, hm, sum_filter, prob, trial, payoff, mul_ite, mul_one, mul_zero, W]
  rw [← hu]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  obtain ⟨F,hF,ho⟩ := Set.mem_iUnion₂.mp hω
  obtain ⟨hs,x,hx,hr⟩ := mem_filter.mp hF
  refine ⟨x,hx,hr.mono ?_⟩
  intro a b hab
  obtain ⟨he,hne⟩ := (fromEdgeSet_adj _).mp hab
  have hw := mem_powerset.mp hs he
  exact ⟨(fromEdgeSet_adj _).mpr ⟨(show ω s(a,b) = decide (s(a,b) ∈ F) from ho _ hw).trans
    (decide_eq_true he), hne⟩, ((touches P D).mp hw).1⟩

omit [DecidableEq G] in
public theorem uniformEscape (h : ∀ᶠ n in atTop, (n + 1) ^ 12 ≤ P.growth n) :
    ∃ (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1), p < 1 ∧ ∀ S : Finset G, 1 ∈ S →
      1/2 ≤ (gbernoulliLaw p h0 h1).real {ω | ∃ x ∉ S,
        x ∈ gcluster (mulCayley (Set.range P.val)) ω 1} := by
  classical
  obtain ⟨p, h0, h1, htest⟩ := independentExits P h
  exact ⟨p, h0, h1.le, h1, fun S hs => (htest S hs).trans (cylinder P S p h0 h1.le)⟩

end MathlibExt.Probability.CayleyPhaseTransition
