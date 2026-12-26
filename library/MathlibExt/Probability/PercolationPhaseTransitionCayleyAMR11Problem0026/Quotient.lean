/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import MathlibExt.Geometry.Euclidean.DiscreteIsometryGroups.NormalAbelian
import Mathlib

/-!
# From a subsequence of polynomial volume to a cyclic quotient

Use the space of Lipschitz harmonic functions vanishing at the identity. A volume condition
on a subsequence suffices to bound its dimension, and to control the image of the action by
translations. The kernel of the resulting map to the integers is finitely generated.
-/

noncomputable section

open Filter Function Subgroup

namespace MathlibExt.Probability.CayleyPhaseTransition

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

private def region (r : ℕ) : Finset G :=
  (show {g | P.wordLength g ≤ r}.Finite from
    Set.finite_coe_iff.mp (P.finite_wordLength_le r)).toFinset

private def directions := region P 1

private def coordinates : Submodule ℝ (G → ℝ) where
  carrier := {u | u 1 = 0 ∧ (∀ x, ∑ s ∈ directions P, (u (x * s) - u x) = 0) ∧
    ∃ B : ℝ, ∀ x s, |u (x * s) - u x| ≤ B * P.wordLength s}
  zero_mem' := by exact ⟨rfl, by simp, 0, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, hu', B, hB⟩ ⟨hv, hv', C, hC⟩
    refine ⟨by simp [hu, hv], fun x => ?_, B+C, fun x s => ?_⟩
    · simp only [Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib, hu', hv', add_zero]
    · simp only [Pi.add_apply, add_sub_add_comm, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hB x s) (hC x s))
  smul_mem' := by
    rintro c u ⟨hu, hu', B, hB⟩
    refine ⟨by simp [hu], fun x => ?_, |c| * B, fun x s => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum, hu', mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB x s) (abs_nonneg _)

private def infrequentBound : Prop :=
  ∃ C : ℕ, ∃ᶠ n in atTop, P.growth n ≤ C * (n + 1) ^ 12

private theorem room (h : infrequentBound P) (A : ℕ) (ha : 0 < A) :
    ∃ n : ℕ, P.growth (A * 4 ^ n) < 2 ^ (26 * n) := by
  obtain ⟨C, hC⟩ := h
  let B := C * (A * 4) ^ 12
  obtain ⟨N, hN, hb⟩ := frequently_atTop.mp hC (A * 4 * (B + 1))
  let n := Nat.log 4 (N / A)
  have hap : 0 < A * 4 := by omega
  have hx : A ≤ N := (show A ≤ A * 4 * (B + 1) by nlinarith).trans hN
  have hdiv : 0 < N / A := (Nat.le_div_iff_mul_le ha).mpr (by simpa using hx)
  have hsmall : A * 4 ^ n ≤ N :=
    (Nat.mul_le_mul_left A (Nat.pow_log_le_self 4 hdiv.ne')).trans (Nat.mul_div_le N A)
  have hlarge : N + 1 ≤ A * 4 * 4 ^ n := by
    have hlt := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_pow_succ_log_self
      (show 1 < 4 by decide) (N / A))
    change N < 4 ^ (n+1) * A at hlt
    rw [pow_succ, Nat.mul_comm _ A, Nat.mul_comm (4 ^ n), ← Nat.mul_assoc] at hlt
    exact hlt
  have hpow : B < 4 ^ n := Nat.le_of_mul_le_mul_left (hN.trans (Nat.le_of_succ_le hlarge)) hap
  have := P.finite_wordLength_le N
  refine ⟨n, ?_⟩
  calc
    P.growth (A * 4 ^ n) ≤ P.growth N := Nat.card_le_card_of_injective
      (fun x => ⟨x.val, x.property.trans hsmall⟩)
      (fun _ _ he => Subtype.ext (by simpa using congrArg Subtype.val he))
    _ ≤ C * (A * 4 * 4 ^ n) ^ 12 := hb.trans (by gcongr)
    _ = B * (4 ^ n) ^ 12 := by rw [mul_pow, ← mul_assoc]
    _ < 4 ^ n * (4 ^ n) ^ 12 := Nat.mul_lt_mul_of_pos_right hpow (by positivity)
    _ = 2 ^ (26 * n) := by
      rw [← pow_succ', ← pow_mul, show (4:ℕ) = 2 ^ 2 from rfl, ← pow_mul]
      congr 1; ring

open Finset
open scoped RealInnerProductSpace

private lemma inRegion (n : ℕ) (x : G) : x ∈ region P n ↔ P.wordLength x ≤ n := by
  simp [region]

private lemma countRegion (n : ℕ) : (region P n).card = P.growth n := by
  rw [region, ← Set.ncard_eq_toFinset_card _ (Set.finite_coe_iff.mp (P.finite_wordLength_le n))]
  exact (Nat.card_coe_set_eq _).symm

omit [Finite ι] in
private lemma boundaryRatio (h : infrequentBound P) (δ : ℝ) (hd : 0 < δ) :
    ∃ n : ℕ, (P.growth (n+1) : ℝ) < (1 + δ) * P.growth n := by
  by_contra! hbad
  have hlow (n : ℕ) : (1 + δ)^n ≤ (P.growth n : ℝ) := by
    induction n with
    | zero => simp [P.growth_zero]
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hbad n)
  obtain ⟨C, hC⟩ := h
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 12
    (show 1 < 1 + δ by linarith)).const_mul ((C:ℝ) * (1+δ))
  rw [mul_zero] at ht
  obtain ⟨n, hn, hk⟩ := (hC.and_eventually ((tendsto_add_atTop_nat 1).eventually
    (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_succ (1 + δ) n] at hk
  push_cast at hk
  have hu : (P.growth n : ℝ) ≤ C * (n+1:ℝ)^12 := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right ((hlow n).trans hu) (show 0 ≤ 1 + δ by positivity)]

private lemma dirOne : 1 ∈ directions P := by simp [directions, inRegion]

private lemma wordStep (s : ι × Bool) : cond s.2 (P.val s.1) (P.val s.1)⁻¹ ∈ directions P := by
  apply (inRegion P _ _).mpr
  exact (P.wordLength_le_iff _).mpr ⟨[s], le_rfl, by simp [P.wordProd_cons, P.wordProd_nil]⟩

private lemma sumInverse (f : G → ℝ) : ∑ s ∈ directions P, f s⁻¹ = ∑ s ∈ directions P, f s := by
  apply sum_nbij' (·⁻¹) (·⁻¹) <;> simp [directions, inRegion]

section Gradients

private abbrev Vec (G : Type) := lp (fun _ : G => ℝ) 2

private def moved (s : G) (f : Vec G) : Vec G :=
  ⟨fun x => f (x * s), memℓp_gen ((Equiv.mulRight s).summable_iff.mpr
    ((lp.memℓp f).summable (by norm_num)))⟩

private def shift (s : G) : Vec G →ₗᵢ[ℝ] Vec G where
  toFun := moved s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g := moved s f
    change ‖g‖ = ‖f‖
    have he : ⟪g,g⟫ = ⟪f,f⟫ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      exact (Equiv.mulRight s).tsum_eq fun i => ⟪f i,f i⟫
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg f, norm_nonneg g]

private lemma shift_mul (x y : G) (f : Vec G) : shift (x*y) f = shift x (shift y f) := by
  apply lp.ext
  funext t
  exact congrArg (fun g => f g) (mul_assoc t x y).symm

private lemma shift_one (f : Vec G) : shift 1 f = f := by
  apply lp.ext
  funext t
  exact congrArg (fun g => f g) (mul_one t)

private def lap : Vec G →ₗ[ℝ] Vec G where
  toFun f := ∑ s ∈ directions P, (shift s f - f)
  map_add' f g := by simp only [map_add, add_sub_add_comm, sum_add_distrib]
  map_smul' a f := by simp only [map_smul, RingHom.id_apply, ← smul_sub, smul_sum]

private theorem byParts (f g : Vec G) :
    ∑ s ∈ directions P, ⟪shift s f - f, shift s g - g⟫ = -2 * ⟪lap P f, g⟫ := by
  have he : ∑ s ∈ directions P, ⟪f, shift s g⟫ = ∑ s ∈ directions P, ⟪shift s f, g⟫ := by
    rw [← sumInverse P (fun s => ⟪shift s f, g⟫)]
    refine sum_congr rfl fun s _ => ?_
    conv_rhs => rw [← (shift s).inner_map_map, ← shift_mul, mul_inv_cancel, shift_one]
  change _ = -2 * ⟪∑ s ∈ directions P, (shift s f - f), g⟫
  simp only [inner_sub_left, inner_sub_right, LinearIsometry.inner_map_map, sum_sub_distrib,
    sum_inner, he]
  ring

private theorem wordBound (f : Vec G) (a : ℝ) (h : ∀ s ∈ directions P, ‖shift s f - f‖ ≤ a)
    (x : G) : ‖shift x f - f‖ ≤ P.wordLength x * a := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic x
  rw [show P.wordLength (P.wordProd l) = l.length from hl]
  clear hl
  induction l with
  | nil => simp [P.wordProd_nil, shift_one]
  | cons s l ih =>
    let g := cond s.2 (P.val s.1) (P.val s.1)⁻¹
    rw [P.wordProd_cons, shift_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (shift g f) _).trans ?_
    rw [← map_sub, LinearIsometry.norm_map]
    exact add_le_add ih (h _ (wordStep P s))

private theorem denseLap [Infinite G] : DenseRange (lap P) := by
  have hcl : (LinearMap.range (lap P)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro f hf
    have he := (Submodule.mem_orthogonal _ _).mp hf (lap P f) ⟨f, rfl⟩
    have hz := byParts P f f
    simp only [he, mul_zero, real_inner_self_eq_norm_sq] at hz
    have hw (s) (hs : s ∈ directions P) : ‖shift s f - f‖ ≤ 0 := by
      have hs' := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz s hs
      exact (sq_eq_zero_iff.mp hs').le
    have hc (x : G) : f x = f 1 := by
      have ht := wordBound P f 0 hw x
      rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at ht
      have h' : f (1*x) = f 1 := congrArg (fun u : Vec G => u 1) ht
      simpa using h'
    have hh := lp.summable_inner (𝕜 := ℝ) f f
    simp_rw [hc, real_inner_self_eq_norm_sq] at hh
    have h1 := (summable_const_iff _).mp hh
    rw [sq_eq_zero_iff, norm_eq_zero] at h1
    change f = 0
    exact lp.ext (funext fun x => (hc x).trans h1)
  exact dense_iff_closure_eq.mpr (congrArg (fun U : Submodule ℝ (Vec G) => (U : Set (Vec G))) hcl)

private lemma nearInvariant (h : infrequentBound P) (δ : ℝ) (hd : 0 < δ) :
    ∃ v : Vec G, 0 < ‖v‖ ∧ ∀ s ∈ directions P, ‖shift s v - v‖ ≤ δ * ‖v‖ := by
  classical
  obtain ⟨n, hn⟩ := boundaryRatio P h (δ^2 / 2) (by positivity)
  rw [← countRegion, ← countRegion] at hn
  let S := region P n
  let v : Vec G := ∑ x ∈ S, lp.single (E := fun _ : G => ℝ) 2 x 1
  have pair (u : Vec G) : ⟪v, u⟫ = ∑ x ∈ S, u x := by
    unfold v
    simp [sum_inner, lp.inner_single_left]
  have apply_v (x) : v x = if x ∈ S then (1:ℝ) else 0 := by
    have hh := pair (lp.single (E := fun _ : G => ℝ) 2 x 1)
    rw [lp.inner_single_right] at hh
    simpa [lp.single_apply, Pi.single_apply] using hh
  have nv : ‖v‖^2 = S.card := by
    rw [← real_inner_self_eq_norm_sq, pair]
    exact (sum_congr rfl (fun x hx => (apply_v x).trans (ite_eq_left hx))).trans (by simp)
  have hs : 0 < (S.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨1, by simp [S, inRegion]⟩)
  refine ⟨v, by nlinarith [norm_nonneg v], fun s hdir => ?_⟩
  let T := S.filter fun x => x*s ∉ S
  have hst : S ⊆ region P (n+1) := fun x hx =>
    (inRegion P _ _).mpr (((inRegion P _ _).mp hx).trans (Nat.le_succ _))
  have ht : T.card ≤ (region P (n+1)).card - S.card := by
    rw [← card_sdiff_of_subset hst]
    apply card_le_card_of_injOn (· * s) _ (mul_left_injective s).injOn
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨(inRegion P _ _).mpr ((P.wordLength_mul_le x s).trans
      (Nat.add_le_add ((inRegion P _ _).mp hx) ((inRegion P _ _).mp hdir))), hx'⟩
  have ht' : (T.card : ℝ) + S.card ≤ (region P (n+1)).card := by
    exact_mod_cast Nat.add_le_of_le_sub (card_le_card hst) ht
  have hv : ⟪v, shift s v⟫ = (S.card : ℝ) - T.card := by
    rw [pair]
    have hw : ∑ x ∈ S, (1 - shift s v x) = (T.card:ℝ) := by
      simp only [T, ← sum_boole]
      apply sum_congr rfl
      intro x _
      change 1 - v (x*s) = _
      rw [apply_v]
      split_ifs <;> simp_all only [sub_zero, sub_self]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hw
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sub_sq_real, LinearIsometry.norm_map, real_inner_comm, hv, mul_pow, nv]
  change ((region P (n+1)).card : ℝ) < (1 + δ^2 / 2) * S.card at hn
  linarith

private lemma smallDefect [Infinite G] (h : infrequentBound P) (ε : ℝ) (he : 0 < ε) :
    ∃ (f : Vec G) (s : G), s ∈ directions P ∧ ‖lap P f‖ < ε * ‖shift s f - f‖ := by
  by_contra! hb
  let k : ℝ := (directions P).card
  have hk : 0 < k := by
    unfold k
    exact_mod_cast card_pos.mpr (show (directions P).Nonempty from ⟨1, dirOne P⟩)
  obtain ⟨v, hv, hs⟩ := nearInvariant P h (ε / k) (by positivity)
  have hi (u : Vec G) : 2 * ⟪u,v⟫ ≤ ‖u‖ * ‖v‖ := by
    refine (denseLap P).induction_on (p := fun z => 2 * ⟪z,v⟫ ≤ ‖z‖ * ‖v‖) u
      (isClosed_le (by fun_prop) (by fun_prop)) (fun f => ?_)
    rw [show 2 * ⟪lap P f, v⟫ = -(-2 * ⟪lap P f,v⟫) by ring, ← byParts, ← sum_neg_distrib]
    calc
      _ ≤ ∑ _s ∈ directions P, (‖lap P f‖ / ε) * (ε / k * ‖v‖) := by
        refine sum_le_sum fun s h' => (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
        exact mul_le_mul ((le_div_iff₀ he).mpr (by rw [mul_comm]; exact hb f s h'))
          (hs _ h') (by positivity) (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; change k * _ = _; field_simp
  have hw := hi v
  rw [real_inner_self_eq_norm_sq] at hw
  nlinarith

end Gradients

/- The same finite-volume correlation bound controls the killed heat kernel. -/
public theorem wordCorrelation (D : Finset G) (f : G → ℝ) (h : ∀ x ∉ D, f x = 0) (r : ℕ) :
    let S := (show {x | P.wordLength x ≤ 1}.Finite from
      Set.finite_coe_iff.mp (P.finite_wordLength_le 1)).toFinset
    let u := ∑ x ∈ D, (f x)^2
    (P.growth r : ℝ) * (u - (r:ℝ)^2 * ∑ s ∈ S, (u - ∑ x ∈ D, f x * f (x*s))) ≤
      (∑ x ∈ D, |f x|)^2 := by
  classical
  let v : Vec G := ⟨f, memℓp_gen (summable_of_ne_finset_zero (s := D)
    (by intro x hx; simp [h x hx]))⟩
  let u := ∑ x ∈ D, (f x)^2
  let c (s : G) := ∑ x ∈ D, f x * f (x*s)
  have hc (s) : ⟪v, shift s v⟫ = c s := by
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := D) (fun x hx => by
      change ⟪f x, f (x*s)⟫ = 0
      rw [h x hx, inner_zero_left])]
    exact sum_congr rfl fun x _ => Real.inner_apply _ _
  have hv : ‖v‖^2 = u := by
    have ht := hc 1
    rw [shift_one, real_inner_self_eq_norm_sq] at ht
    simpa only [c, mul_one, u, sq] using ht
  have he (s) : ‖shift s v - v‖^2 = 2 * (u - c s) := by
    rw [norm_sub_sq_real, LinearIsometry.norm_map, real_inner_comm, hc, hv]
    ring
  let E := ∑ s ∈ directions P, (u - c s)
  have hn (s) (_ : s ∈ directions P) : 0 ≤ u - c s := by
    linarith [he s, sq_nonneg ‖shift s v - v‖]
  have hE : 0 ≤ E := sum_nonneg hn
  have hw (s) (hs : s ∈ directions P) : ‖shift s v - v‖ ≤ Real.sqrt (2 * E) := by
    apply Real.le_sqrt_of_sq_le
    rw [he]
    exact mul_le_mul_of_nonneg_left (single_le_sum hn hs) (by norm_num)
  have hl (s) (hs : s ∈ region P r) : u - (r:ℝ)^2 * E ≤ c s := by
    have hd := (wordBound P v _ hw s).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((inRegion P _ _).mp hs)) (Real.sqrt_nonneg _))
    have hq := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [he, mul_pow, Real.sq_sqrt (by positivity)] at hq
    linarith
  have hu (x : G) : ∑ s ∈ region P r, |f (x*s)| ≤ ∑ y ∈ D, |f y| := by
    rw [← sum_image (f := fun y => |f y|) (mul_right_injective x).injOn]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := D))
      (fun _ _ _ => abs_nonneg _))
    exact le_of_eq (sum_subset subset_union_right (fun y _ hy => by rw [h y hy, abs_zero])).symm
  have hh := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul, countRegion] at hh
  apply hh.trans
  unfold c
  rw [sum_comm, sq (∑ x ∈ D, |f x|), sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (hu x)) (abs_nonneg _)

private theorem almostHarmonic [Infinite G] (h : infrequentBound P) :
    ∀ ε : ℝ, 0 < ε → ∃ u : G → ℝ, u 1 = 0 ∧ (∃ s ∈ directions P, u s = 1) ∧
      (∀ x s, |u (x * s) - u x| ≤ P.wordLength s) ∧
      ∀ x, |∑ s ∈ directions P, (u (x * s) - u x)| ≤ ε := by
  intro ε he
  obtain ⟨f, t, ht, hsmall⟩ := smallDefect P h ε he
  obtain ⟨s, hs, hm⟩ := exists_max_image (directions P) (fun s => ‖shift s f - f‖) ⟨t,ht⟩
  let w := shift s f - f
  have hw : ‖lap P f‖ ≤ ε * ‖w‖ := hsmall.le.trans (mul_le_mul_of_nonneg_left (hm _ ht) he.le)
  have hw' : 0 < ‖w‖ := by
    apply pos_of_mul_pos_right _ he.le
    exact lt_of_le_of_lt (norm_nonneg _)
      (hsmall.trans_le (mul_le_mul_of_nonneg_left (hm _ ht) he.le))
  let u := fun x => ⟪shift x f - f, w⟫ / ‖w‖^2
  have huv (x a : G) : u (x*a) - u x = ⟪shift x (shift a f - f), w⟫ / ‖w‖^2 := by
    unfold u
    rw [← sub_div, ← inner_sub_left, sub_sub_sub_cancel_right, shift_mul, map_sub]
  refine ⟨u, by simp [u, shift_one], ⟨s,hs,?_⟩, fun x a => ?_, fun x => ?_⟩
  · change ⟪w,w⟫ / ‖w‖^2 = 1
    rw [real_inner_self_eq_norm_sq, div_self (by positivity)]
  · rw [huv, abs_div, abs_of_pos (by positivity : 0 < ‖w‖^2), div_le_iff₀ (by positivity)]
    apply (abs_real_inner_le_norm _ _).trans
    rw [LinearIsometry.norm_map, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (wordBound P f _ hm _) hw'.le
  · simp_rw [huv]
    rw [← sum_div, ← sum_inner, ← map_sum, abs_div, abs_of_pos (by positivity : 0 < ‖w‖^2),
      div_le_iff₀ (by positivity)]
    apply (abs_real_inner_le_norm _ _).trans
    rw [LinearIsometry.norm_map, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw hw'.le

private theorem hasCoordinate [Infinite G] (h : infrequentBound P) :
    Nontrivial (coordinates P) := by
  have : Countable G := by
    have hr := Set.countable_range P.lift
    rwa [Set.range_eq_univ.mpr P.lift_surjective, Set.countable_univ_iff] at hr
  have ha (n : ℕ) := almostHarmonic P h (1 / (n + 1 : ℝ)) (by positivity)
  choose u h0 hne hl hd using ha
  let B (g : G) := Set.Icc (-(P.wordLength g : ℝ)) (P.wordLength g : ℝ)
  have hb (n : ℕ) : u n ∈ {v | ∀ g, v g ∈ B g} := by
    intro g
    simpa [B, h0, abs_le] using hl n 1 g
  obtain ⟨v, _, a, ha, hv⟩ :=
    (isCompact_pi_infinite (s := B) (fun _ => isCompact_Icc)).tendsto_subseq hb
  have hpoint := tendsto_pi_nhds.mp hv
  have hv0 : v 1 = 0 := tendsto_nhds_unique (hpoint 1) (by simp [h0])
  have hvne : v ≠ 0 := by
    intro he
    have hevent : ∀ᶠ k in atTop, ∀ s ∈ directions P, u (a k) s < 1 := by
      rw [Filter.eventually_all_finset]
      exact fun s _ => (hpoint s).eventually (gt_mem_nhds (by simp [he]))
    obtain ⟨k, hk⟩ := hevent.exists
    obtain ⟨s, hs, hu⟩ := hne (a k)
    exact (hk s hs).ne hu
  have hmem : v ∈ coordinates P := by
    refine ⟨hv0, fun x => ?_, 1, fun x s => ?_⟩
    · have ht := tendsto_finsetSum (directions P)
        (fun s _ => (hpoint (x*s)).sub (hpoint x))
      have ht' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ha.tendsto_atTop
      exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' ht.abs ht' fun i => hd (a i) x)
    · rw [one_mul]
      exact le_of_tendsto' ((hpoint (x*s)).sub (hpoint x)).abs fun i => hl (a i) x s
  exact ⟨⟨⟨v, hmem⟩, 0, fun he => hvne (congrArg Subtype.val he)⟩⟩

private def squareMass (u : G → ℝ) (R : ℕ) :=
  ∑ x ∈ region P R, u x ^ 2

private lemma cutoffEnergy (u : coordinates P) (R : ℕ) :
    ∃ f : Vec G, (∀ x ∈ region P (2*R), f x = R * u.val x) ∧
      ∑ s ∈ directions P, ‖shift s f - f‖^2 ≤
        (directions P).card * squareMass P u.val (3*R) := by
  classical
  let η (x : G) : ℝ := (min R (3 * R - P.wordLength x) : ℕ)
  let S := region P (3 * R)
  let D := directions P
  let f := (∑ x ∈ S, lp.single (E := fun _ : G => ℝ) 2 x (η x * u.val x) : Vec G)
  have hf (x) : f x = η x * u.val x := by
    have hv : ⟪f, lp.single (E := fun _ : G => ℝ) 2 x 1⟫ =
        ∑ y ∈ S, (η y * u.val y) * lp.single (E := fun _ : G => ℝ) 2 x 1 y := by
      simp only [f, sum_inner, lp.inner_single_left, Real.inner_apply]
    rw [lp.inner_single_right, Real.inner_apply, mul_one] at hv
    rw [hv]
    simp only [lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq']
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
    · have hh : 3 * R < P.wordLength x := lt_of_not_ge (fun h => hx ((inRegion P _ _).mpr h))
      rw [ite_eq_right hx, show η x = 0 by simp [η, Nat.sub_eq_zero_of_le hh.le], zero_mul]
  refine ⟨f, fun x hx => ?_, ?_⟩
  · have := (inRegion P _ _).mp hx
    rw [hf, show η x = R by unfold η; rw [min_eq_left (by omega)]]
  have zero (x : G) (hx : 3 * R ≤ P.wordLength x) : η x = 0 := by
    simp [η, Nat.sub_eq_zero_of_le hx]
  have bd (s : G) (hs : s ∈ D) (x : G) :
      P.wordLength (x*s) ≤ P.wordLength x + 1 ∧ P.wordLength x ≤ P.wordLength (x*s) + 1 := by
    have hl : P.wordLength s ≤ 1 := (inRegion P _ _).mp hs
    exact ⟨(P.wordLength_mul_le _ _).trans (Nat.add_le_add_left hl _), by
      have he := P.wordLength_mul_le (x*s) s⁻¹
      rw [mul_inv_cancel_right, P.wordLength_inv] at he
      omega⟩
  let A (s x : G) := η x ^ 2 * u.val x * (u.val x - u.val (x*s))
  let B (s x : G) := if x ∈ S ∧ x*s ∈ S then u.val x ^ 2 / 2 else 0
  let W (s x : G) := A s x + B s x
  have outside (s : G) (hs : s ∈ D) (x : G) (hx : x ∈ S) (hy : x*s ∉ S) : W s x = 0 := by
    have := bd s hs x
    have h' : ¬ P.wordLength (x*s) ≤ 3*R := fun h => hy ((inRegion P _ _).mpr h)
    simp [W, A, B, hy, zero x (by omega)]
  have flip (s : G) (hs : s ∈ D) :
      ∑ x ∈ S, W s⁻¹ (x*s) ≤ ∑ x ∈ S, W s⁻¹ x := by
    have hi : s⁻¹ ∈ D := (inRegion P _ _).mpr (by
      rw [P.wordLength_inv]; exact (inRegion P _ _).mp hs)
    apply le_of_eq
    rw [← sum_filter_of_ne (p := fun x => x*s ∈ S) (by
      intro x hx hne
      by_contra hy
      have ht := bd s hs x
      have h' : ¬ P.wordLength (x*s) ≤ 3*R := fun h => hy ((inRegion P _ _).mpr h)
      exact hne (by simp [W, A, B, hy, zero (x*s) (by omega)])),
      ← sum_filter_of_ne (s := S) (f := fun x => W s⁻¹ x) (p := fun x => x*s⁻¹ ∈ S) (by
        intro x hx hh
        exact of_not_not fun h => hh (outside _ hi x hx h))]
    apply sum_nbij' (· * s) (· * s⁻¹) <;> simp [and_comm]
  have estimate (s : G) (hs : s ∈ D) : ‖shift s f - f‖^2 ≤
      (∑ x ∈ S, W s x) + ∑ x ∈ S, W s⁻¹ x := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_eq_sum (s := S) (by
      intro x hx
      have := bd s hs x
      have h' : ¬ P.wordLength x ≤ 3*R := fun h => hx ((inRegion P _ _).mpr h)
      change ⟪f (x*s)-f x, f (x*s)-f x⟫ = 0
      simp [hf, zero x (by omega), zero (x*s) (by omega)])]
    apply le_trans _ (add_le_add le_rfl (flip s hs))
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    change ⟪f (x*s)-f x, f (x*s)-f x⟫ ≤ _
    have ht := bd s hs x
    have he : (η x - η (x*s)) ^ 2 ≤ 1 := by
      have ha : |η x - η (x*s)| ≤ 1 := by
        unfold η
        rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
        constructor <;> norm_cast <;> omega
      nlinarith [sq_abs (η x - η (x*s)), abs_nonneg (η x - η (x*s))]
    rw [Real.inner_apply, hf, hf]
    by_cases hy : x*s ∈ S
    · simp only [W, A, B, mul_inv_cancel_right, hx, hy, and_self, ite_true]
      nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (u.val x)),
        mul_le_mul_of_nonneg_right he (sq_nonneg (u.val (x*s))),
        sq_nonneg ((η x - η (x*s)) * (u.val x - u.val (x*s)))]
    · have h' : ¬ P.wordLength (x*s) ≤ 3*R := fun h => hy ((inRegion P _ _).mpr h)
      simp [W, A, B, zero x (by omega), zero (x*s) (by omega), hy]
  have hsum : ∑ s ∈ D, ∑ x ∈ S, A s x = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    simp only [A, ← mul_sum, show (∑ s ∈ D, (u.val x - u.val (x*s))) = 0 by
      rw [← neg_eq_zero, ← sum_neg_distrib]; simp only [neg_sub]; exact u.property.2.1 x, mul_zero]
  have hB : ∑ s ∈ D, ∑ x ∈ S, B s x ≤ ∑ _s ∈ D, ∑ x ∈ S, u.val x ^ 2 / 2 := by
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
      unfold B; split <;> first | exact le_rfl | positivity
  refine (sum_le_sum estimate).trans ?_
  rw [sum_add_distrib, sumInverse P (fun s => ∑ x ∈ S, W s x)]
  simp only [W, sum_add_distrib, hsum, zero_add]
  rw [sum_const, nsmul_eq_mul, ← sum_div] at hB
  change _ ≤ (D.card:ℝ) * ∑ x ∈ S, u.val x ^ 2
  linarith

private theorem smoothing (u : coordinates P) (r R : ℕ) (hr : r ≤ R) :
    let W := region P r
    squareMass P (fun x => u.val x - (∑ g ∈ W, u.val (x * g)) / W.card) R * (R : ℝ) ^ 2 ≤
      (directions P).card * (r : ℝ) ^ 2 * squareMass P u.val (3 * R) := by
  obtain ⟨f, hf, hE⟩ := cutoffEnergy P u R
  let W := region P r
  let S := region P R
  let B : ℝ := (directions P).card * squareMass P u.val (3*R)
  have hB : 0 ≤ B := (sum_nonneg (by intros; positivity)).trans hE
  have hw (s) (hs : s ∈ directions P) : ‖shift s f - f‖ ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le ((single_le_sum (f := fun g => ‖shift g f - f‖ ^ 2)
      (fun _ _ => sq_nonneg _) hs).trans hE)
  have bound (g) (hg : g ∈ W) :
      ∑ x ∈ S, ((R:ℝ) * (u.val x - u.val (x*g))) ^ 2 ≤ (r:ℝ)^2 * B := by
    have hg' := (inRegion P _ _).mp hg
    have ht : ‖shift g f - f‖ ≤ r * Real.sqrt B := (wordBound P f _ hw g).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg') (Real.sqrt_nonneg B))
    have hs := (lp.summable_inner (𝕜 := ℝ) (shift g f - f) (shift g f - f)).sum_le_tsum S
      (fun i _ => by rw [real_inner_self_eq_norm_sq]; positivity)
    rw [← lp.inner_eq_tsum, real_inner_self_eq_norm_sq] at hs
    apply le_trans _ (hs.trans ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by
      rw [mul_pow, Real.sq_sqrt hB])))
    apply le_of_eq
    refine sum_congr rfl fun x hx => ?_
    change _ = ⟪f (x*g) - f x, f (x*g) - f x⟫
    have hx' := (inRegion P _ _).mp hx
    have := P.wordLength_mul_le x g
    rw [Real.inner_apply, hf x ((inRegion P _ _).mpr (by omega)),
      hf (x*g) ((inRegion P _ _).mpr (by omega))]
    ring
  have hW : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr ⟨1, by simp [W, inRegion]⟩)
  let L (x g : G) := (R:ℝ) * (u.val x - u.val (x*g))
  have hj (x : G) : (u.val x - (∑ g ∈ W, u.val (x*g)) / W.card)^2 * (R:ℝ)^2 ≤
      (∑ g ∈ W, L x g ^ 2) / W.card := by
    have hi := sq_sum_le_card_mul_sum_sq (s := W) (f := L x)
    have he : ∑ g ∈ W, L x g = (R:ℝ) * (W.card * u.val x - ∑ g ∈ W, u.val (x*g)) := by
      simp only [L, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [he] at hi
    field_simp
    linarith
  dsimp only
  rw [squareMass, sum_mul, mul_comm ((directions P).card : ℝ), mul_assoc]
  apply (sum_le_sum fun x _ => hj x).trans
  rw [← sum_div, sum_comm, div_le_iff₀ hW]
  apply (sum_le_sum bound).trans
  rw [sum_const, nsmul_eq_mul]
  unfold B
  exact le_of_eq (by ring)

section Gram

open Matrix

variable (E : Submodule ℝ (coordinates P)) {m : ℕ}

private def sample (R : ℕ) : E →ₗ[ℝ] EuclideanSpace ℝ (region P R) where
  toFun u := WithLp.toLp 2 fun x => u.val.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sample_norm (R : ℕ) (u : E) : ‖sample P E R u‖ ^ 2 = squareMass P u.val.val R := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, squareMass]
  simp only [Real.inner_apply, sq]
  exact Finset.sum_attach (region P R) (fun x => u.val.val x * u.val.val x)

private lemma faithful [FiniteDimensional ℝ E] :
    ∃ N, ∀ R ≥ N, Injective (sample P E R) := by
  classical
  let K : ℕ → Submodule ℝ E := fun R => LinearMap.ker (sample P E R)
  have hK : Antitone K := by
    intro i j hij f hf
    change sample P E j f = 0 at hf
    change sample P E i f = 0
    ext x
    exact congrArg (fun y : EuclideanSpace ℝ (region P j) => y
      ⟨x.val, (inRegion P j _).mpr (((inRegion P i _).mp x.property).trans hij)⟩) hf
  have stable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (U : ℕ → Submodule ℝ V) (hu : Antitone U) : ∃ i, ∀ j ≥ i, U i = U j :=
    IsArtinian.monotone_stabilizes (R := ℝ) (M := V) ⟨U, hu⟩
  obtain ⟨N, hs⟩ := stable (V := ↥E) K hK
  refine ⟨N, fun R hR f g hfg => sub_eq_zero.mp ?_⟩
  have hf : f - g ∈ K R := by
    change sample P E R (f-g) = 0
    change sample P E R f - sample P E R g = 0
    exact sub_eq_zero.mpr hfg
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  let t := max N (P.wordLength x)
  have he : K R = K t := (hs R hR).symm.trans (hs t (le_max_left _ _))
  rw [he] at hf
  change sample P E t (f-g) = 0 at hf
  exact congrArg (fun y : EuclideanSpace ℝ (region P t) => y
    ⟨x, (inRegion P t _).mpr (le_max_right _ _)⟩) hf

private def volumeMatrix (b : Module.Basis (Fin m) ℝ E) (R : ℕ) :=
  Matrix.gram ℝ (fun i => sample P E R (b i))

private lemma gram_det_le (hm : 0 < m) (b : Module.Basis (Fin m) ℝ E) (R : ℕ)
    {c : ℝ} (hc : ∑ i, squareMass P (b i).val.val R ≤ (m : ℝ) * c) :
    (volumeMatrix P E b R).det ≤ c ^ m := by
  have hp : (volumeMatrix P E b R).PosSemidef := Matrix.posSemidef_gram ℝ _
  have ht : (volumeMatrix P E b R).trace = ∑ i, squareMass P (b i).val.val R := by
    simp only [Matrix.trace, Matrix.diag_apply, volumeMatrix, Matrix.gram_apply,
      real_inner_self_eq_norm_sq, sample_norm]
  rw [← ht, hp.1.trace_eq_sum_eigenvalues] at hc
  rw [hp.1.det_eq_prod_eigenvalues]
  change ∑ i, hp.1.eigenvalues i ≤ (m : ℝ) * c at hc
  change ∏ i, hp.1.eigenvalues i ≤ c ^ m
  have hm' : 0 < (m:ℝ) := by positivity
  have ha := Real.geom_mean_le_arith_mean univ (fun _ => (1:ℝ)) hp.1.eigenvalues
    (fun _ _ => zero_le_one) (by simpa using hm') (fun i _ => hp.eigenvalues_nonneg i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at ha
  have hn := prod_nonneg (s := univ) (fun i _ => hp.eigenvalues_nonneg i)
  have hz := ha.trans ((div_le_iff₀ hm').mpr (by rw [mul_comm]; exact hc))
  simpa only [Real.rpow_inv_natCast_pow hn hm.ne'] using pow_le_pow_left₀
    (Real.rpow_nonneg hn _) hz m

private lemma normalize (b : Module.Basis (Fin m) ℝ E) (R : ℕ) (h : Injective (sample P E R)) :
    ∃ a : Module.Basis (Fin m) ℝ E,
      Orthonormal ℝ (fun i => sample P E R (a i)) ∧
      ∀ r, (volumeMatrix P E b r).det =
        (volumeMatrix P E b R).det * (volumeMatrix P E a r).det := by
  let e := LinearEquiv.ofInjective (sample P E R) h
  have ht : Module.finrank ℝ (LinearMap.range (sample P E R)) = m := by
    rw [← e.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let w := (stdOrthonormalBasis ℝ (LinearMap.range (sample P E R))).reindex (finCongr ht)
  let a := w.toBasis.map e.symm
  have ho : Orthonormal ℝ (fun i => sample P E R (a i)) := by
    have hs (i) : sample P E R (a i) = (w i).val :=
      congrArg Subtype.val (e.apply_symm_apply (w i))
    rw [orthonormal_iff_ite]
    intro i j
    rw [hs, hs]
    exact orthonormal_iff_ite.mp w.orthonormal i j
  let M := a.toMatrix b
  have fac (r) : volumeMatrix P E b r = M.transpose * volumeMatrix P E a r * M := by
    have hv (i) : sample P E r (b i) = ∑ j, M j i • sample P E r (a j) := by
      simpa only [map_sum, map_smul, M, Module.Basis.toMatrix_apply] using
        congrArg (sample P E r) (a.sum_repr (b i)).symm
    ext i j
    simp only [volumeMatrix, Matrix.gram_apply, hv, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨a, ho, fun r => ?_⟩
  have he : volumeMatrix P E a R = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr ho
  rw [fac r, fac R, he, Matrix.mul_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  ring

private lemma bessel (a : Module.Basis (Fin m) ℝ E) {R r : ℕ} (hr : r ≤ R)
    (ho : Orthonormal ℝ (fun i => sample P E (3 * R) (a i))) (x : G) (hx : x ∈ region P R) :
    ∑ i, ((∑ y ∈ region P r, (a i).val.val (x*y)) / (region P r).card) ^ 2 ≤
      1 / ((region P r).card : ℝ) := by
  classical
  let S := region P (3*R)
  let T := (region P r).image (x * ·)
  have ht : T ⊆ S := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact (inRegion P _ _).mpr ((P.wordLength_mul_le x y).trans
      ((Nat.add_le_add ((inRegion P _ _).mp hx) ((inRegion P _ _).mp hy)).trans (by omega)))
  let z : EuclideanSpace ℝ S := WithLp.toLp 2 (fun y => if y.val ∈ T then 1 else 0)
  have hz (v : EuclideanSpace ℝ S) (w : G → ℝ) (hw : ∀ y : S, v y = w y.val) :
      ⟪v,z⟫ = ∑ y ∈ T, w y := by
    rw [PiLp.inner_apply]
    change (∑ y : S, ⟪v y, if y.val ∈ T then (1:ℝ) else 0⟫) = _
    simp only [hw, Real.inner_apply, mul_ite, mul_one, mul_zero]
    refine (Finset.sum_attach S (fun y => if y ∈ T then w y else 0)).trans ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ht]
  have hn : ‖z‖^2 = (region P r).card := by
    rw [← real_inner_self_eq_norm_sq, hz z (fun y => if y ∈ T then 1 else 0) (fun _ => rfl)]
    rw [sum_boole, filter_true_of_mem (fun _ h => h)]
    exact congrArg Nat.cast (card_image_of_injective _ (mul_right_injective x))
  have hi (i) : ⟪sample P E (3*R) (a i), z⟫ = ∑ y ∈ region P r, (a i).val.val (x*y) := by
    rw [hz _ (a i).val.val (fun _ => rfl)]
    exact sum_image (mul_right_injective x).injOn
  have hb := ho.sum_inner_products_le (s := univ) z
  simp only [hi, hn, Real.norm_eq_abs, sq_abs] at hb
  have hp : 0 < ((region P r).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1, by simp [inRegion]⟩)
  simp only [div_pow, ← sum_div]
  field_simp
  exact hb

private lemma traceEstimate (a : Module.Basis (Fin m) ℝ E) {R r : ℕ} (hr : r ≤ R) (hR : 0 < R)
    (ho : Orthonormal ℝ (fun i => sample P E (3 * R) (a i))) :
    (∑ i, squareMass P (a i).val.val R) ≤
      2 * ((P.growth R : ℝ) / P.growth r) +
      2 * m * ((directions P).card * (r : ℝ)^2 / (R : ℝ)^2) := by
  let T := region P r
  let A (i : Fin m) (x : G) := (∑ g ∈ T, (a i).val.val (x*g)) / (T.card:ℝ)
  have hA : ∑ i, squareMass P (A i) R ≤ (P.growth R : ℝ) / P.growth r := by
    unfold squareMass
    rw [sum_comm]
    refine (sum_le_sum fun x hx => bessel P E a hr ho x hx).trans ?_
    rw [sum_const, nsmul_eq_mul, countRegion, countRegion, ← mul_div_assoc, mul_one]
  let W (i : Fin m) := fun x => (a i).val.val x - A i x
  have hW (i : Fin m) : squareMass P (W i) R ≤ (directions P).card * (r : ℝ)^2 / (R : ℝ)^2 := by
    have h := smoothing P (a i).val r R hr
    have hn : squareMass P (a i).val.val (3*R) = 1 := by
      rw [← sample_norm P E, ho.1 i, one_pow]
    rw [hn, mul_one] at h
    exact (le_div_iff₀ (by positivity)).mpr h
  have hW' := sum_le_sum (s := univ) (fun i _ => hW i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hW'
  calc
    _ ≤ ∑ i, (2 * squareMass P (A i) R + 2 * squareMass P (W i) R) := by
      refine sum_le_sum fun i _ => ?_
      simp only [squareMass, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      unfold W
      nlinarith [sq_nonneg ((a i).val.val x - 2 * A i x)]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

private lemma regionMono : Monotone (region P) := by
  intro i j hij x hx
  exact (inRegion P _ _).mpr (((inRegion P _ _).mp hx).trans hij)

private lemma volumeMono : Monotone P.growth := by
  intro i j hij
  rw [← countRegion, ← countRegion]
  exact card_le_card (regionMono P hij)

private lemma volumePos (i : ℕ) : 0 < (P.growth i : ℝ) :=
  Nat.cast_pos.mpr (P.growth_pos_of_finite P.finite_wordLength_le i)

private lemma thirdScales (h : infrequentBound P) :
    ∃ᶠ j in atTop, P.growth (3 ^ j) ≤ (3 ^ j)^13 := by
  obtain ⟨C, hC⟩ := h
  refine frequently_atTop.mpr fun m => ?_
  let b := max m (C * 3^12)
  obtain ⟨N,hN,hv⟩ := frequently_atTop.mp hC (3^b)
  let j := Nat.log 3 N
  have hj : b ≤ j := by simpa [Nat.log_pow (by decide : 1 < 3), j] using
    (Nat.log_mono_right (b := 3) hN)
  have hp : j < 3 ^ j := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have hn : N + 1 ≤ 3 ^ j * 3 := by
    rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) N
  refine ⟨j, (le_max_left _ _).trans hj, ?_⟩
  calc
    _ ≤ P.growth N := volumeMono P (Nat.pow_log_le_self 3
      (ne_of_gt ((show 0 < 3^b by positivity).trans_le hN)))
    _ ≤ C * (3 ^ j * 3)^12 := hv.trans (by gcongr)
    _ = (C * 3^12) * (3^j)^12 := by rw [mul_pow]; ring
    _ ≤ 3^j * (3^j)^12 := Nat.mul_le_mul_right _ ((le_max_right _ _).trans (hj.trans hp.le))
    _ = _ := by rw [pow_succ' _ 12]

private lemma boundedStep (d v : ℕ → ℝ) (N a : ℕ) (ha : 0 < a)
    (hd : ∀ j ≥ N, d j ≤ d (j + 1)) (hv : Monotone v)
    (h : ∃ᶠ j in atTop, d j + v j ≤ 30 * j * Real.log 3) :
    ∃ j ≥ N + a, d (j+1) - d j ≤ 32 * Real.log 3 ∧ v j - v (j-a) ≤ 32 * a * Real.log 3 := by
  let w j := ∑ i ∈ Finset.range a, v (j + i)
  let t j := a * d (j + a) + w j
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have diff (j) : w (j+1) - w j = v (j+a) - v j := by
    simpa only [w, ← sum_sub_distrib, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
      Nat.add_zero] using (sum_range_sub (fun i => v (j+i)) a)
  have good : ∃ j ≥ N, t (j+1) - t j ≤ 32 * a * Real.log 3 := by
    by_contra! hbad
    have lower (i : ℕ) : t N + (i:ℝ) * (32 * a * Real.log 3) ≤ t (N+i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.cast_succ, ← Nat.add_assoc]
        linarith [hbad (N+i) (by omega)]
    obtain ⟨k, hk⟩ := exists_nat_gt ((30 * (N + a : ℝ) * a * Real.log 3 - t N) /
      (2 * a * Real.log 3))
    rw [div_lt_iff₀ (by positivity)] at hk
    obtain ⟨m, hm, hm'⟩ := frequently_atTop.mp h (N+k+a)
    let i := m - a - N
    have he : m = N + i + a := by unfold i; omega
    have hki : (k:ℝ) ≤ i := by exact_mod_cast (by unfold i; omega : k ≤ i)
    rw [he] at hm'
    have hw : w (N+i) ≤ a * v (N+i+a) := by
      simpa only [w, card_range, nsmul_eq_mul] using
        sum_le_card_nsmul (Finset.range a) (fun j => v (N+i+j)) (v (N+i+a))
          (fun j hj => hv (Nat.add_le_add_left (mem_range.mp hj).le _))
    have hlow := lower i
    change t N + (i:ℝ) * (32 * a * Real.log 3) ≤ a * d (N+i+a) + w (N+i) at hlow
    push_cast at hm'
    linarith only [hlow, hw, mul_le_mul_of_nonneg_left hm' hp.le,
      hk.trans_le (mul_le_mul_of_nonneg_right hki (by positivity))]
  obtain ⟨j,hj,hg⟩ := good
  unfold t at hg
  rw [show j+1+a = j+a+1 by omega] at hg
  refine ⟨j+a, by omega, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith [diff j, hv (show j ≤ j+a by omega)]
  · rw [Nat.add_sub_cancel]
    linarith [diff j, mul_le_mul_of_nonneg_left (hd (j+a) (by omega)) hp.le]

set_option maxHeartbeats 800000 in
-- The determinant comparison changes the basis twice and normalizes logarithms of powers.
private lemma findScale [FiniteDimensional ℝ E] (h : infrequentBound P) (hm : 0 < m)
    (b : Module.Basis (Fin m) ℝ E) (a : ℕ) (ha : 0 < a) :
    ∃ (R r : ℕ) (c : Module.Basis (Fin m) ℝ E),
      0 < r ∧ R = 3^a * r ∧ Orthonormal ℝ (fun i => sample P E (3*R) (c i)) ∧
      (P.growth R : ℝ) / P.growth r ≤ ((3 : ℝ)^32)^a ∧
      (m:ℝ) / (3:ℝ)^32 ≤ ∑ i, squareMass P (c i).val.val R := by
  obtain ⟨N, hN⟩ := faithful P E
  let D (j : ℕ) := (volumeMatrix P E b (3^j)).det
  let d (j : ℕ) := Real.log (D j) / m
  let v (j : ℕ) := Real.log (P.growth (3^j))
  have hp (j : ℕ) (hj : N ≤ j) : N ≤ 3 ^ j :=
    hj.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))
  have hpos (j) (hj : N ≤ j) : 0 < D j := by
    have hin := hN _ (hp j hj)
    have he := b.linearIndependent.map_injOn (sample P E (3 ^ j)) hin.injOn
    exact (Matrix.posDef_gram_iff_linearIndependent.mpr he).det_pos
  have hmono (j) (hj : N ≤ j) : d j ≤ d (j+1) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.log_le_log (hpos j hj)
    obtain ⟨c, hc, he⟩ := normalize P E b _ (hN _ (hp (j+1) (by omega)))
    have hsmall : ∑ i, squareMass P (c i).val.val (3^j) ≤ (m:ℝ) * 1 := by
      have hu (i : Fin m) : squareMass P (c i).val.val (3^j) ≤ 1 := by
        have hv : squareMass P (c i).val.val (3^(j+1)) = 1 := by
          rw [← sample_norm P E, hc.1 i, one_pow]
        rw [← hv]
        exact sum_le_sum_of_subset_of_nonneg (regionMono P (Nat.pow_le_pow_right (by decide)
          (Nat.le_succ j))) (by intros; positivity)
      simpa using (sum_le_sum (s := univ) fun i _ => hu i)
    change (volumeMatrix P E b (3^j)).det ≤ D (j+1)
    rw [he]
    exact mul_le_of_le_one_right (hpos _ (by omega)).le
      (by simpa using gram_det_le P E hm c _ hsmall)
  have hv : Monotone v := fun i j hij => Real.log_le_log (volumePos P _)
    (Nat.cast_le.mpr (volumeMono P (Nat.pow_le_pow_right (by decide) hij)))
  have hmf : 0 < (m:ℝ) := by positivity
  have hupper : ∃ᶠ j in atTop, d j + v j ≤ 30 * j * Real.log 3 := by
    have hLip (i : Fin m) : ∀ᶠ j in atTop, ∀ x ∈ region P (3^j),
        |(b i).val.val x| ≤ ((3:ℝ)^j)^2 := by
      obtain ⟨B, hB⟩ := (b i).val.property.2.2
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).eventually
        (eventually_ge_atTop B)] with j hj x hx
      have hl := hB 1 x
      rw [one_mul, (b i).val.property.1, sub_zero] at hl
      have hlen : (P.wordLength x:ℝ) ≤ 3^j := by exact_mod_cast (inRegion P _ _).mp hx
      rw [sq]
      exact hl.trans ((mul_le_mul_of_nonneg_right hj (by positivity)).trans
        (mul_le_mul_of_nonneg_left hlen (by positivity)))
    refine ((thirdScales P h).and_eventually
      ((eventually_ge_atTop N).and (Filter.eventually_all.mpr hLip))).mono ?_
    rintro j ⟨hg, hj, hL⟩
    have hgr : (P.growth (3^j):ℝ) ≤ ((3:ℝ)^j)^13 := by exact_mod_cast hg
    have ht (i : Fin m) : squareMass P (b i).val.val (3^j) ≤ ((3:ℝ)^j)^17 := by
      apply (sum_le_card_nsmul _ _ (((3:ℝ)^j)^4) (fun x hx => ?_)).trans
      · rw [nsmul_eq_mul, countRegion]
        refine (mul_le_mul_of_nonneg_right hgr (by positivity)).trans ?_
        rw [← pow_add]
      · rw [← sq_abs, show 4 = 2*2 by decide, pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (hL i x hx) _
    have hdet := gram_det_le P E hm b (3^j) (c := ((3:ℝ)^j)^17) (by
      simpa using sum_le_sum (s := univ) fun i _ => ht i)
    have h₁ := Real.log_le_log (hpos j hj) hdet
    have h₂ := Real.log_le_log (volumePos P _) hgr
    simp only [Real.log_pow] at h₁ h₂
    norm_num at h₁ h₂
    change Real.log (D j) / m + Real.log (P.growth (3^j)) ≤ _
    rw [← le_sub_iff_add_le, div_le_iff₀ hmf]
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hmf.le]
  obtain ⟨j,hj,hd,hv'⟩ := boundedStep d v N a ha hmono hv hupper
  have hnj : N ≤ j := by omega
  have hj' : 3^(j+1) = 3 * 3^j := pow_succ' (3:ℕ) j
  obtain ⟨c, hc, he⟩ := normalize P E b _ (hN _ (hp (j+1) (by omega)))
  refine ⟨3^j, 3^(j-a), c, by positivity, by rw [← pow_add, Nat.add_sub_of_le (by omega : a ≤ j)],
    by rw [← hj']; exact hc, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (div_pos (volumePos P _) (volumePos P _)) (by positivity),
      Real.log_div (volumePos P _).ne' (volumePos P _).ne', Real.log_pow, Real.log_pow]
    norm_num; unfold v at hv'; linarith
  · let Q := (volumeMatrix P E c (3^j)).det
    have hQ : D j = D (j+1) * Q := he _
    have hq : (1 / (3:ℝ)^32)^m ≤ Q := by
      have h₁ := hpos (j+1) (by omega)
      rw [← mul_le_mul_iff_right₀ h₁, ← hQ, ← Real.log_le_log_iff (by positivity) (hpos j hnj),
        Real.log_mul h₁.ne' (by positivity), Real.log_pow, one_div, Real.log_inv, Real.log_pow]
      unfold d at hd
      rw [← sub_div, div_le_iff₀ hmf] at hd
      norm_num
      linarith
    by_contra! hbad
    have ht := gram_det_le P E hm c (3 ^ j)
      (c := (∑ i, squareMass P (c i).val.val (3^j)) / m) (by rw [mul_div_cancel₀ _ hmf.ne'])
    have ht' : (∑ i, squareMass P (c i).val.val (3^j)) / m < 1 / (3:ℝ)^32 := by
      rw [div_lt_iff₀ hmf]; linarith
    exact (pow_lt_pow_left₀ ht' (by unfold squareMass; positivity) hm.ne').not_ge (hq.trans ht)

end Gram

private theorem dimensionBound (h : infrequentBound P) :
    FiniteDimensional ℝ (coordinates P) := by
  classical
  let D : ℝ := 3^32
  have hp : 0 < D := by unfold D; positivity
  let k : ℝ := (directions P).card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  obtain ⟨a, ha⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).eventually
    (eventually_gt_atTop (4 * k * D + 1))).exists
  have ha' : 0 < a := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at ha
    nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * D ^ a * D)
  have hm' : 0 < m := Nat.cast_pos.mp ((show 0 < 4 * D ^ a * D by positivity).trans hm)
  let b := Module.Free.chooseBasis ℝ (coordinates P)
  cases finite_or_infinite (Module.Free.ChooseBasisIndex ℝ (coordinates P)) with
  | inl hi => exact Module.Finite.of_basis b
  | inr hi =>
    let e := (Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℝ (coordinates P)))
    let g : Fin m → Module.Free.ChooseBasisIndex ℝ (coordinates P) := fun i => e i.val
    have hg : Injective g := fun _ _ he => Fin.ext (e.injective he)
    let E := Submodule.span ℝ (Set.range (b ∘ g))
    let c : Module.Basis (Fin m) ℝ E := Module.Basis.span (b.linearIndependent.comp g hg)
    have : FiniteDimensional ℝ E := Module.Finite.of_basis c
    obtain ⟨R, r, w, hr, he, ho, hv, ht⟩ := findScale P E h hm' c a ha'
    have hR : 0 < R := by rw [he]; positivity
    have hrR : r ≤ R := he.symm ▸ Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^a)
    have hu := ht.trans (traceEstimate P E w hrR hR ho)
    have he' : (R:ℝ) = 3 ^ a * (r:ℝ) := by exact_mod_cast he
    have hs : k * (r:ℝ)^2 / (R:ℝ)^2 ≤ 1 / (4 * D) := by
      rw [he', mul_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h₁ : 4 * k * D ≤ (3^a:ℝ)^2 := by nlinarith [mul_nonneg hk hp.le]
      linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (r:ℝ))]
    have hv' : (P.growth R : ℝ) / P.growth r ≤ D ^ a := hv
    have hm'' : 2 * D ^ a < m / (2 * D) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hsum := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (m:ℝ) by positivity)
    change (m:ℝ) / D ≤ 2 * _ + 2 * m * (k * (r:ℝ)^2 / (R:ℝ)^2) at hu
    exfalso
    linarith only [hu, hsum, hm'', hv', show (m:ℝ) / D = m / (2*D) + 2 * m * (1/(4*D)) by
      field_simp; ring]

private def move (g : G) : coordinates P →ₗ[ℝ] coordinates P where
  toFun u := ⟨fun x => u.val (g*x) - u.val g, by
    obtain ⟨B,hB⟩ := u.property.2.2
    refine ⟨by simp, fun x => ?_, B, fun x y => ?_⟩
    · simp only [sub_sub_sub_cancel_right, ← mul_assoc]
      exact u.property.2.1 _
    · rw [sub_sub_sub_cancel_right, ← mul_assoc]
      exact hB _ _⟩
  map_add' u v := Subtype.ext (funext fun x => add_sub_add_comm _ _ _ _)
  map_smul' a u := Subtype.ext (funext fun x => (mul_sub a _ _).symm)

private lemma move_mul (x y : G) (u : coordinates P) :
    move P x (move P y u) = move P (y*x) u := by
  refine Subtype.ext (funext fun g => ?_)
  change (u.val (y*(x*g)) - u.val y) - (u.val (y*x) - u.val y) = _
  rw [sub_sub_sub_cancel_right, ← mul_assoc]; rfl

private lemma move_one (u : coordinates P) : move P 1 u = u := by
  refine Subtype.ext (funext fun g => ?_)
  change u.val (1*g) - u.val 1 = u.val g
  rw [one_mul, u.property.1, sub_zero]

private lemma sampleAction [FiniteDimensional ℝ (coordinates P)] :
    ∃ (n : ℕ) (L : coordinates P →ₗ[ℝ] EuclideanSpace ℝ (region P n)),
      Injective L ∧ ∀ u, ∃ C : ℝ, ∀ g, ‖L (move P g u)‖ ≤ C := by
  let E : Submodule ℝ (coordinates P) := ⊤
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective E.subtype E.subtype_injective
  obtain ⟨N,hN⟩ := faithful P E
  let i := (LinearEquiv.ofTop E rfl).symm
  let L := (sample P E N).comp i.toLinearMap
  refine ⟨N, L, (hN _ le_rfl).comp i.injective, fun u => ?_⟩
  obtain ⟨B, hB⟩ := u.property.2.2
  refine ⟨Real.sqrt (∑ x ∈ region P N, (B * P.wordLength x) ^ 2), fun g => ?_⟩
  apply Real.le_sqrt_of_sq_le
  change ‖sample P E N (i (move P g u))‖ ^ 2 ≤ _
  rw [sample_norm]
  refine sum_le_sum fun x _ => ?_
  change (u.val (g*x) - u.val g)^2 ≤ _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB _ _) _

private lemma reverseBound {F W : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L : F →ₗ[ℝ] W) (hi : Injective L) (T : G → F →ₗ[ℝ] F)
    (ht : ∀ g u, T g⁻¹ (T g u) = u) (hb : ∀ u, ∃ C : ℝ, ∀ g, ‖L (T g u)‖ ≤ C) :
    ∀ u : F, u ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∀ g, c ≤ ‖L (T g u)‖ := by
  obtain ⟨J, hj⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let b := Module.finBasis ℝ F
  let B := fun i => ((b.coord i).comp J).toContinuousLinearMap
  choose C hC using hb
  let R := ∑ i, ‖B i‖ * C (b i)
  have hr : 0 ≤ R := sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _)
    ((norm_nonneg _).trans (hC _ 1)))
  have he (x : F) (g : G) : ‖L (T g x)‖ ≤ R * ‖L x‖ := by
    have hl : J (L x) = x := DFunLike.congr_fun hj x
    calc
      _ = ‖∑ i, (b.repr x i) • L (T g (b i))‖ := by
        have hh := congrArg (fun y => L (T g y)) (b.sum_repr x)
        simp only [map_sum, map_smul] at hh
        rw [hh]
      _ ≤ ∑ i, ‖(b.repr x i) • L (T g (b i))‖ := norm_sum_le _ _
      _ ≤ _ := by
        unfold R
        rw [Finset.sum_mul]
        refine sum_le_sum fun i _ => ?_
        have hcoord : ‖b.repr x i‖ ≤ ‖B i‖ * ‖L x‖ := by
          have hw := (B i).le_opNorm (L x)
          change ‖b.repr (J (L x)) i‖ ≤ _ at hw
          rwa [hl] at hw
        rw [norm_smul, mul_right_comm _ (C (b i))]
        exact mul_le_mul hcoord (hC _ _) (by positivity) (by positivity)
  intro u hu
  have hpos : 0 < ‖L u‖ := norm_pos_iff.mpr fun h => hu (hi (h.trans (map_zero L).symm))
  refine ⟨‖L u‖ / (R+1), by positivity, fun g => (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hz := he (T g u) g⁻¹
  rw [ht] at hz
  linarith [norm_nonneg (L (T g u))]

private def meanOn (R : ℕ) (F : G → ℝ) := (∑ x ∈ region P R, F x) / P.growth R

private lemma meanBound (R : ℕ) (F : G → ℝ) (a b : ℝ) (hf : ∀ x, F x ∈ Set.Icc a b) :
    meanOn P R F ∈ Set.Icc a b := by
  rw [meanOn, Set.mem_Icc, le_div_iff₀ (volumePos P _), div_le_iff₀ (volumePos P _)]
  constructor
  · simpa [countRegion, mul_comm] using sum_le_sum (s := region P R) (fun x _ => (hf x).1)
  · simpa [countRegion, mul_comm] using sum_le_sum (s := region P R) (fun x _ => (hf x).2)

private lemma meanMove (R : ℕ) (F : G → ℝ) (B : ℝ) (hb : ∀ x, |F x| ≤ B)
    (δ : ℝ) (hd : (P.growth (R + 1) : ℝ) ≤ (1 + δ) * P.growth R) (s : G) (hs : s ∈ directions P) :
    |meanOn P R (fun x => F (s*x)) - meanOn P R F| ≤ 2 * δ * B := by
  classical
  let S := region P R
  let T := region P (R+1)
  have hm (U : Finset G) (hu : U ⊆ T) (hc : U.card = P.growth R) :
      |(∑ x ∈ T, F x) - ∑ x ∈ U, F x| ≤ δ * P.growth R * B := by
    have h := card_le_card hu
    have he : ((T \ U).card : ℝ) ≤ δ * P.growth R := by
      rw [card_sdiff_of_subset hu, Nat.cast_sub h, hc, show T.card = _ from countRegion P _]
      linarith
    rw [← sum_sdiff hu, add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => hb x).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right he ((abs_nonneg _).trans (hb 1))
  have hS := hm S (regionMono P (Nat.le_succ R)) (countRegion P _)
  have hT := hm (S.image (s * ·)) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (inRegion P _ _).mpr ((P.wordLength_mul_le _ _).trans (by
      have := (inRegion P _ _).mp hx
      have hh := (inRegion P _ _).mp hs
      omega))) (by rw [card_image_of_injective _ (mul_right_injective s), countRegion])
  rw [sum_image (mul_right_injective s).injOn] at hT
  rw [meanOn, meanOn, ← sub_div, abs_div, abs_of_pos (volumePos P _), div_le_iff₀ (volumePos P _)]
  change |(∑ x ∈ S, F (s*x)) - ∑ x ∈ S, F x| ≤ _
  rw [abs_le] at hS hT ⊢
  constructor <;> linarith

private theorem invariantProduct [FiniteDimensional ℝ (coordinates P)] (h : infrequentBound P) :
    ∃ B : InnerProductSpace.Core ℝ (coordinates P),
      ∀ g u v, B.inner (move P g u) (move P g v) = B.inner u v := by
  obtain ⟨N,L,hi,hL⟩ := sampleAction P
  have hrev := reverseBound L hi (move P)
    (fun g u => by rw [move_mul, mul_inv_cancel, move_one]) hL
  choose C hC using hL
  let F (u v : coordinates P) (x : G) := ⟪L (move P x u), L (move P x v)⟫
  have bound (u v : coordinates P) (x) : |F u v x| ≤ C u * C v := by
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hC u x) (hC v x) (norm_nonneg _) ((norm_nonneg _).trans (hC u x)))
  choose R hr using fun n : ℕ => boundaryRatio P h (1 / (n + 1 : ℝ)) (by positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let J (u v : coordinates P) (n : ℕ) := meanOn P (R n) (F u v)
  have limits (u v : coordinates P) : ∃ y, Tendsto (J u v) (U : Filter ℕ) (nhds y) := by
    obtain ⟨y,_,hy⟩ := (isCompact_Icc (a := -(C u * C v)) (b := C u * C v)).ultrafilter_le_nhds
      (U.map (J u v)) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        change ∀ᶠ n in (U : Filter ℕ), J u v n ∈ Set.Icc _ _
        exact Eventually.of_forall fun n =>
          meanBound P (R n) _ _ _ (fun x => abs_le.mp (bound u v x)))
    exact ⟨y, hy⟩
  choose B hB using limits
  have definite (u : coordinates P) (hu : u ≠ 0) : 0 < B u u := by
    obtain ⟨c, hc, hl⟩ := hrev u hu
    have hl' (x) : F u u x ∈ Set.Icc (c^2) (C u * C u) := by
      refine ⟨?_, (abs_le.mp (bound u u x)).2⟩
      unfold F
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ hc.le (hl x) 2
    exact (show 0 < c^2 by positivity).trans_le (ge_of_tendsto' (hB u u)
      (fun n => (meanBound P (R n) _ _ _ hl').1))
  have hadd (u v w) : B (u+v) w = B u w + B v w := by
    refine tendsto_nhds_unique (hB _ _) (((hB u w).add (hB v w)).congr ?_)
    intro n
    simp only [J, meanOn, F, map_add, inner_add_left, sum_add_distrib, add_div]
  have hsmul (u v) (c : ℝ) : B (c • u) v = c * B u v := by
    refine tendsto_nhds_unique (hB _ _) (((hB u v).const_mul c).congr ?_)
    intro n
    simp only [J, meanOn, F, map_smul, real_inner_smul_left, ← mul_sum, ← mul_div_assoc]
  have hu (u v) : B u v = B v u := by
    refine tendsto_nhds_unique (hB _ _) ((hB v u).congr ?_)
    intro n
    simp only [J, meanOn, F, real_inner_comm]
  have hzero (u) : B u u = 0 → u = 0 := fun he => by
    by_contra hne; exact (definite u hne).ne he.symm
  have hn (u) : 0 ≤ B u u := by
    by_cases hu' : u = 0
    · subst u; linarith [hadd 0 0 0, show B (0+0) 0 = B 0 0 by rw [add_zero]]
    exact (definite u hu').le
  let I : InnerProductSpace.Core ℝ (coordinates P) :=
    { inner := B
      conj_inner_symm := fun u v => hu v u
      re_inner_nonneg := hn
      add_left := hadd
      smul_left := hsmul
      definite := hzero }
  have key (s : G) (hs : s ∈ directions P) (u v) : B (move P s u) (move P s v) = B u v := by
    have ht := ((hB (move P s u) (move P s v)).sub (hB u v)).abs
    have ht' := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).mul_const
      (C u * C v)
    rw [mul_zero, zero_mul] at ht'
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto' ht (ht'.mono_left (Ultrafilter.of_le _))
    intro n
    simpa only [J, F, move_mul] using meanMove P (R n) (F u v) _ (bound u v) _ (hr n).le s hs
  refine ⟨I, fun g u v => ?_⟩
  change B (move P g u) (move P g v) = B u v
  obtain ⟨l, hgeo, rfl⟩ := P.exists_isGeodesic g
  clear hgeo
  induction l generalizing u v with
  | nil => simp [P.wordProd_nil, move_one]
  | cons s l ih => rw [P.wordProd_cons, ← move_mul, ← move_mul, ih]; exact key _ (wordStep P s) _ _

private lemma maximumPrinciple (u : coordinates P) (x : G) (hx : ∀ y, u.val y ≤ u.val x) :
    u = 0 := by
  have step (y : G) (hy : u.val y = u.val x) (s : G) (hs : s ∈ directions P) :
      u.val (y*s) = u.val x := by
    have he : ∑ t ∈ directions P, (u.val x - u.val (y*t)) = 0 := by
      rw [← hy, ← neg_eq_zero, ← sum_neg_distrib]
      simp only [neg_sub]
      exact u.property.2.1 _
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun t _ => sub_nonneg.mpr (hx (y*t)))).mp he _ hs)).symm
  have hall (z : G) : u.val z = u.val x := by
    obtain ⟨l,hgeo,hl⟩ := P.exists_isGeodesic (x⁻¹*z)
    clear hgeo
    suffices aux : ∀ y, u.val y = u.val x → u.val (y * P.wordProd l) = u.val x by
      simpa [hl] using aux x rfl
    clear hl
    induction l with
    | nil => simp [P.wordProd_nil]
    | cons a l ih =>
      intro y hy
      rw [P.wordProd_cons, ← mul_assoc]
      exact ih _ (step y hy _ (wordStep P a))
  exact Subtype.ext (funext fun z => (hall z).trans ((hall 1).symm.trans u.property.1))

set_option maxHeartbeats 800000 in
-- Elaboration transports the action through the invariant norm and an orthonormal basis.
private theorem euclideanAction [Infinite G] (h : infrequentBound P) :
    ∃ n : ℕ, ∃ ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)),
      Infinite ρ.range := by
  have hn := hasCoordinate P h
  have hd := dimensionBound P h
  obtain ⟨I, hI⟩ := invariantProduct P h
  let V := ↥(coordinates P)
  let : InnerProductSpace.Core ℝ V := I
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore I.toCore
  let n := Module.finrank ℝ V
  let W := EuclideanSpace ℝ (Fin n)
  let e : V ≃ₗᵢ[ℝ] W := (stdOrthonormalBasis ℝ V).repr
  let τ (g : G) : V ≃ₗᵢ[ℝ] V :=
    { move P g with
      invFun := move P g⁻¹
      left_inv := fun u => by
        change move P g⁻¹ (move P g u) = u
        rw [move_mul, mul_inv_cancel, move_one]
      right_inv := fun u => by
        change move P g (move P g⁻¹ u) = u
        rw [move_mul, inv_mul_cancel, move_one]
      norm_map' := fun u => by
        have he : ⟪move P g u, move P g u⟫ = ⟪u,u⟫ := hI g u u
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he }
  let F (g : G) : V →ₗ[ℝ] ℝ :=
    { toFun := fun u => u.val g
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let b := stdOrthonormalBasis ℝ V
  let point (g : G) : W := WithLp.toLp 2 (fun i => F g (b i))
  have hp (g) (u : V) : ⟪point g, e u⟫ = u.val g := by
    have hj := congrArg (F g) (b.sum_repr u)
    rw [map_sum] at hj
    rw [PiLp.inner_apply]
    change _ = F g u
    apply Eq.trans _ hj
    refine sum_congr rfl fun i _ => ?_
    rw [Real.inner_apply, map_smul, smul_eq_mul, mul_comm]
  let Λ (g : G) := (e.symm.trans (τ g)).trans e
  let A (g : G) : W ≃ᵃⁱ[ℝ] W :=
    (AffineIsometryEquiv.constVAdd ℝ W (point g)) * (Λ g).symm.toAffineIsometryEquiv
  have heq (g : G) (w : W) (u : V) :
      ⟪A g w, e u⟫ = u.val g + ⟪w, e (move P g u)⟫ := by
    change ⟪point g + (Λ g).symm w, e u⟫ = _
    have hl : (Λ g) (e u) = e (move P g u) := by simp [Λ, τ]
    rw [inner_add_left, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, hl]
    rw [hp]
  let ρ : G →* (W ≃ᵃⁱ[ℝ] W) :=
    { toFun := A
      map_one' := by
        apply AffineIsometryEquiv.ext
        intro w
        apply ext_inner_right ℝ
        intro v
        obtain ⟨u, rfl⟩ := e.surjective v
        change ⟪A 1 w,e u⟫ = ⟪w,e u⟫
        rw [heq, move_one, u.property.1, zero_add]
      map_mul' := by
        intro g k
        apply AffineIsometryEquiv.ext
        intro w
        apply ext_inner_right ℝ
        intro v
        obtain ⟨u, rfl⟩ := e.surjective v
        change ⟪A (g*k) w,e u⟫ = ⟪A g (A k w),e u⟫
        rw [heq, heq, heq, move_mul]
        change _ = u.val g + (u.val (g*k) - u.val g + _)
        ring }
  refine ⟨n, ρ, ⟨fun hfin => ?_⟩⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let score (a : ρ.range) := ⟪a.val 0,e u⟫
  have hs (g) : score (ρ.rangeRestrict g) = u.val g := by
    change ⟪A g 0, e u⟫ = _
    rw [heq, inner_zero_left, add_zero]
  obtain ⟨a,ha⟩ := Finite.exists_max score
  obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective a
  exact hu (maximumPrinciple P u g fun y => by rw [← hs, ← hs]; exact ha _)

section Separation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private abbrev Rot (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := V ≃ₗᵢ[ℝ] V

private def gap (U : Rot V) := ‖(U : V →L[ℝ] V) - 1‖

private lemma gap_nn (U : Rot V) : 0 ≤ gap U := norm_nonneg _

private lemma gap_inv (U : Rot V) : gap U⁻¹ = gap U := by
  have ht := LinearIsometryEquiv.norm_inv_mul_sub_one (1 : Rot V) U
  rw [mul_one, norm_sub_rev ((1 : Rot V) : V →L[ℝ] V)] at ht
  exact ht

private lemma gap_mul (U W : Rot V) : gap (U * W) ≤ gap U + gap W := by
  have he : ((U * W : Rot V) : V →L[ℝ] V) - 1 = (U : V →L[ℝ] V) - 1 +
      (U : V →L[ℝ] V) * ((W : V →L[ℝ] V) - 1) := by
    change (U : V →L[ℝ] V) * (W : V →L[ℝ] V) - 1 = _
    rw [mul_sub, mul_one]; abel
  unfold gap
  rw [he]
  exact (norm_add_le _ _).trans (by rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_mul])

private lemma gap_pow (U : Rot V) (k : ℕ) : gap (U ^ k) ≤ k * gap U := by
  induction k with
  | zero =>
    rw [pow_zero]
    change ‖(1 : V →L[ℝ] V) - 1‖ ≤ _
    simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (gap_mul _ _).trans (add_le_add_left ih _)

private lemma gap_lower (U : Rot V) (k : ℕ) (hk : 0 < k) (hu : k * gap U ≤ 1 / 2) :
    gap U / 2 ≤ gap (U ^ k) := by
  let A : V →L[ℝ] V := U
  have herr (j : ℕ) (hj : j ≤ k) :
      ‖((U ^ j : Rot V) : V →L[ℝ] V) - 1 - (j : ℝ) • (A - 1)‖ ≤ j * (gap U / 2) := by
    induction j with
    | zero =>
      rw [pow_zero]
      change ‖(1 : V →L[ℝ] V) - 1 - _‖ ≤ _
      simp
    | succ j ih =>
      let B : V →L[ℝ] V := (U ^ j : Rot V)
      have hb : ‖B - 1‖ ≤ 1 / 2 :=
        (gap_pow U j).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : j ≤ k))
          (gap_nn U)).trans hu)
      rw [pow_succ, Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
      change ‖B * A - 1 - _‖ ≤ _
      rw [show B * A - 1 - ((j:ℝ) • (A-1) + (A-1)) =
        B - 1 - (j:ℝ) • (A-1) + (B-1)*(A-1) by noncomm_ring]
      refine (norm_add_le _ _).trans (add_le_add (ih (by omega)) ((norm_mul_le _ _).trans ?_))
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
        (by unfold gap; dsimp [A]; linarith)
  have hh := norm_sub_norm_le ((k:ℝ) • (A-1)) (((U ^ k : Rot V) : V →L[ℝ] V) - 1)
  rw [norm_smul, Real.norm_natCast, norm_sub_rev ((k:ℝ) • (A-1))] at hh
  change k * gap U - gap (U ^ k) ≤ _ at hh
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith [herr k le_rfl, mul_le_mul_of_nonneg_right hk' (gap_nn U)]

private lemma digit (U A B : Rot V) {i j : ℕ} (h : U ^ i * A = U ^ j * B)
    (hu : i * gap U ≤ 1 / 2) (hs : gap A + gap B < gap U / 2) : i ≤ j := by
  by_contra! hj
  have he : U ^ (i-j) = B * A⁻¹ := by
    rw [← pow_mul_pow_sub U hj.le, mul_assoc] at h
    exact eq_mul_inv_iff_mul_eq.mpr (mul_left_cancel h)
  have hd := gap_lower U (i-j) (by omega) ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le i j)) (gap_nn U)).trans hu)
  rw [he] at hd
  have hb := gap_mul B A⁻¹
  rw [gap_inv] at hb
  linarith

omit [Finite ι] in
private lemma lengthPower (x : G) (k : ℕ) : P.wordLength (x ^ k) ≤ k * P.wordLength x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add_right ih _)

variable [FiniteDimensional ℝ V]

private lemma contraction {X Y : Rot V} (M : ℕ) (hm : 1 ≤ (M : ℝ))
    (hx : 100 * M * gap X < 1) (hy : 100 * M * gap Y < 1) (hn : ¬ Commute X Y) :
    (¬ Commute (X⁻¹ * (Y * X * Y⁻¹)) Y) ∧
    100 * M * gap (X⁻¹ * (Y * X * Y⁻¹)) < 1 ∧
    8 * M * gap (X⁻¹ * (Y * X * Y⁻¹)) < gap X := by
  have hpos : 0 < gap X := by
    by_contra! hneg
    have hu : (X : V →L[ℝ] V) = 1 := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm hneg (gap_nn _)))
    have he : X = 1 := LinearIsometryEquiv.ext fun x => DFunLike.congr_fun hu x
    exact hn (he.symm ▸ Commute.one_left _)
  have hs : 8 * M * gap (X⁻¹ * (Y * X * Y⁻¹)) < gap X := by
    have h := LinearIsometryEquiv.norm_sub_conj_le X Y
    have hu : ‖(X : V →L[ℝ] V) - (Y : V →L[ℝ] V)‖ ≤ gap X + gap Y := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
      rw [norm_sub_rev 1]; exact le_rfl
    have hk : 16 * M * (gap X + gap Y) < 1 := by linarith
    unfold gap at hpos ⊢
    rw [LinearIsometryEquiv.norm_inv_mul_sub_one, norm_sub_rev]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity)) ?_
    unfold gap at hk ⊢
    linarith only [mul_lt_mul_of_pos_left hk hpos]
  have hd : gap (X⁻¹ * (Y * X * Y⁻¹)) ≤ gap X := by
    exact (le_mul_of_one_le_left (gap_nn _) (by linarith : (1:ℝ) ≤ 8 * M)).trans hs.le
  refine ⟨fun hc => ?_, (mul_le_mul_of_nonneg_left hd (by positivity)).trans_lt hx, hs⟩
  have hxi : gap X⁻¹ < 1 := by
    rw [gap_inv]
    exact lt_of_le_of_lt (le_mul_of_one_le_left hpos.le (by linarith : (1:ℝ) ≤ 100 * M)) hx
  have hcomm : Commute Y (X⁻¹ * Y * (X⁻¹)⁻¹) := by
    have he := hc.symm.mul_right (Commute.refl Y)
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_inv] using he
  have hi := LinearIsometryEquiv.commute_of_commute_conj Y X⁻¹
    (fun _ hu => LinearIsometryEquiv.inner_apply_self_pos _ hxi hu) hcomm
  exact hn (by simpa using hi.symm.inv_left)

omit [Finite ι] in
private theorem manyWords (ρ : G →* Rot V) (M : ℕ) (hm : 1 ≤ (M : ℝ)) (y : G)
    (hy : 100 * M * gap (ρ y) < 1) (k : ℕ) (x : G) (hx : 100 * M * gap (ρ x) < 1)
    (hn : ¬ Commute (ρ x) (ρ y)) :
    ∃ T : Finset G, T.card = M ^ k ∧ ∀ g ∈ T,
      P.wordLength g ≤ M * (P.wordLength x + 2 * P.wordLength y + 1) * 4^k ∧
      gap (ρ g) ≤ 2 * M * gap (ρ x) := by
  classical
  induction k generalizing x with
  | zero =>
    refine ⟨{1}, by simp, fun g hg => ?_⟩
    rw [Finset.mem_singleton] at hg
    subst g
    rw [map_one, P.wordLength_one]
    change 0 ≤ _ ∧ ‖(1 : V →L[ℝ] V) - 1‖ ≤ _
    simp only [sub_self, norm_zero]
    exact ⟨Nat.zero_le _, mul_nonneg (by positivity) (gap_nn _)⟩
  | succ k ih =>
    let z := x⁻¹ * (y * x * y⁻¹)
    obtain ⟨hz, hz', hd⟩ := contraction M hm hx hy hn
    have he : ρ x⁻¹ * (ρ y * ρ x * (ρ y)⁻¹) = ρ z := by simp [z]
    rw [map_inv] at he
    rw [he] at hz hz' hd
    obtain ⟨T, ht, hT⟩ := ih z hz' hz
    let F := fun p : ℕ × G => x ^ p.1 * p.2
    have hsmall (i : ℕ) (hi : i ∈ Finset.range M) : i * gap (ρ x) ≤ 1 / 2 := by
      have hi' : (i:ℝ) ≤ M := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
      linarith [mul_le_mul_of_nonneg_right hi' (gap_nn (ρ x))]
    have hin : Set.InjOn F (↑(Finset.range M ×ˢ T) : Set (ℕ × G)) := by
      rintro ⟨i,u⟩ hu ⟨j,v⟩ hv heq
      obtain ⟨hi,hu⟩ := Finset.mem_product.mp hu
      obtain ⟨hj,hv⟩ := Finset.mem_product.mp hv
      change x^i * u = x^j * v at heq
      have hh := congrArg ρ heq
      rw [map_mul, map_mul, map_pow, map_pow] at hh
      have hs := (hT u hu).2
      have hs' := (hT v hv).2
      have hEq : i = j := le_antisymm
        (digit _ _ _ hh (hsmall i hi) (by linarith [gap_nn (ρ x)]))
        (digit _ _ _ hh.symm (hsmall j hj) (by linarith [gap_nn (ρ x)]))
      subst j
      exact Prod.ext rfl (mul_left_cancel heq)
    refine ⟨(Finset.range M ×ˢ T).image F, ?_, fun g hg => ?_⟩
    · rw [Finset.card_image_of_injOn hin, Finset.card_product, Finset.card_range, ht, pow_succ']
    obtain ⟨⟨i,u⟩, hmem, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hi,hu⟩ := Finset.mem_product.mp hmem
    have hi' := (Finset.mem_range.mp hi).le
    obtain ⟨hu',hu''⟩ := hT u hu
    change P.wordLength (x^i*u) ≤ _ ∧ gap (ρ (x^i*u)) ≤ _
    constructor
    · have hlen : P.wordLength z ≤ 2 * P.wordLength x + 2 * P.wordLength y := by
        have h₁ := P.wordLength_mul_le x⁻¹ (y * x * y⁻¹)
        have h₂ := P.wordLength_mul_le (y*x) y⁻¹
        rw [P.wordLength_inv] at h₁ h₂
        have h₃ := P.wordLength_mul_le y x
        unfold z
        omega
      have hl : P.wordLength z + 2 * P.wordLength y + 1 ≤
          2 * (P.wordLength x + 2 * P.wordLength y + 1) := by omega
      refine (P.wordLength_mul_le _ _).trans ((Nat.add_le_add (lengthPower P x i) hu').trans ?_)
      rw [pow_succ]
      have hh := Nat.mul_le_mul_right (4 ^ k) (Nat.mul_le_mul_left M hl)
      have h₁ := Nat.mul_le_mul_right (P.wordLength x) hi'
      have h₂ : M * P.wordLength x ≤ M * (P.wordLength x + 2 * P.wordLength y + 1) * 4^k := by
        exact (Nat.mul_le_mul_left M (by omega : P.wordLength x ≤ P.wordLength x +
          2 * P.wordLength y + 1)).trans (Nat.le_mul_of_pos_right _ (by positivity))
      linarith
    · rw [map_mul, map_pow]
      refine (gap_mul _ _).trans ((add_le_add (gap_pow _ _) hu'').trans ?_)
      have hi'' : (i:ℝ) ≤ M := by exact_mod_cast hi'
      linarith only [hd, gap_nn (ρ x), mul_le_mul_of_nonneg_right hi'' (gap_nn (ρ x)),
        mul_le_mul_of_nonneg_right hm (gap_nn (ρ x))]

end Separation

private theorem commutingImage (h : infrequentBound P) {n : ℕ}
    (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x y : H, Commute (ρ x) (ρ y) := by
  classical
  let M : ℕ := 2 ^ 26
  have hM : (1:ℝ) ≤ M := by norm_num [M]
  let r : ℝ := 1 / (100 * M)
  have hr : 0 < r := by unfold r M; positivity
  let S := {x | gap (ρ x) < r}
  have hc : (ρ '' S).Pairwise Commute := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
    by_contra hn
    have hs (a : G) (ha : a ∈ S) : 100 * M * gap (ρ a) < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp ha
    obtain ⟨k, hk⟩ := room P h (M * (P.wordLength x + 2 * P.wordLength y + 1))
      (by unfold M; positivity)
    obtain ⟨T, ht, hT⟩ := manyWords P ρ M hM y (hs y hy) k x (hs x hx) hn
    have := P.finite_wordLength_le (M * (P.wordLength x + 2 * P.wordLength y + 1) * 4 ^ k)
    have hw : Nat.card T ≤ P.growth (M * (P.wordLength x + 2 * P.wordLength y + 1) * 4 ^ k) :=
      Nat.card_le_card_of_injective (fun x => ⟨x.val, (hT x.val x.property).1⟩)
        (fun _ _ he => Subtype.ext (by simpa using congrArg Subtype.val he))
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ht, show M = 2^26 from rfl, ← pow_mul] at hw
    exact hk.not_ge hw
  let H := Subgroup.closure S
  refine ⟨H, ?_, ?_⟩
  · let V := EuclideanSpace ℝ (Fin n)
    let L (x : G) : V →L[ℝ] V := ρ x
    obtain ⟨t, _, htf, ht⟩ := Metric.finite_approx_of_totallyBounded
      (isCompact_closedBall (0 : V →L[ℝ] V) 1).totallyBounded (r/2) (by positivity)
    have cov (q : G ⧸ H) : ∃ c : t, dist (L q.out) c.val < r/2 := by
      have hL : L q.out ∈ Metric.closedBall 0 1 := by
        rw [mem_closedBall_zero_iff]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          change ‖ρ q.out x‖ ≤ _
          rw [LinearIsometryEquiv.norm_map, one_mul]
      obtain ⟨c, hc, hh⟩ := Set.mem_iUnion₂.mp (ht hL)
      exact ⟨⟨c, hc⟩, hh⟩
    choose c hc' using cov
    have := htf.to_subtype
    rw [finiteIndex_iff_finite_quotient]
    apply Finite.of_injective c
    intro a b hab
    have ha := hc' a
    rw [hab] at ha
    have hb := hc' b
    have hdist := (dist_triangle_right (L b.out) (L a.out) (c b).val).trans_lt
      (add_lt_add hb ha)
    rw [← a.out_eq, ← b.out_eq, QuotientGroup.eq]
    apply Subgroup.subset_closure
    change gap (ρ (a.out⁻¹ * b.out)) < r
    rw [map_mul, map_inv, gap, LinearIsometryEquiv.norm_inv_mul_sub_one]
    rwa [dist_eq_norm, add_halves] at hdist
  · have : IsMulCommutative (H.map ρ) := by
      rw [show H = Subgroup.closure S by rfl, MonoidHom.map_closure]
      exact Subgroup.isMulCommutative_closure hc
    intro x y
    let a : H.map ρ := ⟨ρ x, x, x.property, rfl⟩
    let b : H.map ρ := ⟨ρ y, y, y.property, rfl⟩
    have hmul := congrArg Subtype.val (mul_comm' a b)
    exact hmul

private theorem integerFactor {B : Type} [Group B] [Group.FG G] (ρ : G →* B)
    (hρ : Infinite ρ.range) (H : Subgroup G) [H.FiniteIndex]
    (hc : ∀ x y : H, Commute (ρ x) (ρ y)) : ∃ f : H →* Multiplicative ℤ, Surjective f := by
  let K := H.map ρ.rangeRestrict
  have hi : K.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective H ρ.rangeRestrict_surjective
  have hin : Infinite K := ⟨fun hfin => hρ.not_finite (K.finite_iff_finite_and_finiteIndex.mpr
    ⟨hfin, hi⟩)⟩
  let f : H →* K := ρ.rangeRestrict.subgroupMap H
  have hf : Surjective f := ρ.rangeRestrict.subgroupMap_surjective H
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := by
      intro x y
      obtain ⟨u, rfl⟩ := hf x
      obtain ⟨v, rfl⟩ := hf y
      exact Subtype.ext (Subtype.ext (hc u v).eq) }
  have : Group.FG K := Group.fg_of_surjective hf
  obtain ⟨I, J, _, _, p, hp, e, ⟨a⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod K
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  cases isEmpty_or_nonempty J with
  | inl hj => exact (hin.not_finite (Finite.of_injective a a.injective)).elim
  | inr hj =>
    obtain ⟨j⟩ := hj
    let π := (Pi.evalMonoidHom (fun _ : J => Multiplicative ℤ) j).comp
      (MonoidHom.fst (J → Multiplicative ℤ) ((i : I) → Multiplicative (ZMod (p i ^ e i))))
    refine ⟨π.comp (a.toMonoidHom.comp f), fun z => ?_⟩
    obtain ⟨k, hk⟩ := a.surjective (fun _ => z, 1)
    obtain ⟨x, hx⟩ := hf k
    refine ⟨x, ?_⟩
    change (a (f x)).1 j = z
    rw [hx, hk]

private theorem mapsToIntegers [Infinite G] (h : infrequentBound P) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Surjective f := by
  have : Group.FG G := P.fg
  obtain ⟨n, ρ, hρ⟩ := euclideanAction P h
  let L := (AffineIsometryEquiv.linearIsometryEquivHom (EuclideanSpace ℝ (Fin n))).comp ρ
  rcases finite_or_infinite L.range with hfin | hin
  · have hi : L.ker.FiniteIndex := ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
    refine ⟨L.ker, hi, integerFactor ρ hρ L.ker ?_⟩
    intro x y
    have ht (x : L.ker) := (AffineIsometryEquiv.linearIsometryEquiv_eq_refl_iff
      (ρ x.val)).mp x.property
    rw [ht x, ht y]
    change _ * _ = _ * _
    ext v
    simp [add_left_comm]
  · obtain ⟨H, hi, hc⟩ := commutingImage P h L
    exact ⟨H, hi, integerFactor L hin H hc⟩

private theorem stableSlice (h : infrequentBound P) (H : Subgroup G) (K : Subgroup H)
    (A : ℕ) (ha : 0 < A) :
    ∃ r ≥ A, ∀ x : H, x ∈ K → P.wordLength x.val ≤ r + A →
      x ∈ Subgroup.closure {y : H | y ∈ K ∧ P.wordLength y.val ≤ r} := by
  classical
  let C (j : ℕ) := Subgroup.closure {y : H | y ∈ K ∧ P.wordLength y.val ≤ A * (j + 1)}
  by_contra! hno
  have hp (j : ℕ) : ∃ T : Finset H, T.card = 2 ^ j ∧
      ∀ x ∈ T, x ∈ C j ∧ P.wordLength x.val ≤ A * (j + 1) ^ 2 := by
    induction j with
    | zero => exact ⟨{1}, by simp, by simp [C]⟩
    | succ j ih =>
      obtain ⟨T, ht, hc⟩ := ih
      obtain ⟨x, hk, hx, hnot⟩ := hno (A * (j + 1)) (by nlinarith)
      change x ∉ C j at hnot
      rw [← Nat.mul_succ] at hx
      have hx' : x ∈ C (j+1) := subset_closure ⟨hk, hx⟩
      have hinc : C j ≤ C (j+1) := Subgroup.closure_mono fun y hy =>
        ⟨hy.1, hy.2.trans (Nat.mul_le_mul_left A (Nat.le_succ _))⟩
      have hdis : Disjoint T (T.image (x * ·)) := by
        rw [Finset.disjoint_left]
        intro y hy hxy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxy
        exact hnot (by simpa using (C j).mul_mem (hc _ hy).1 ((C j).inv_mem (hc _ hz).1))
      refine ⟨T ∪ T.image (x * ·), ?_, fun y hy => ?_⟩
      · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _
          (mul_right_injective x), ht, pow_succ, mul_two]
      rcases Finset.mem_union.mp hy with hy | hy
      · exact ⟨hinc (hc y hy).1, (hc y hy).2.trans (by gcongr; omega)⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨(C _).mul_mem hx' (hinc (hc z hz).1), (P.wordLength_mul_le _ _).trans ?_⟩
      apply (Nat.add_le_add hx (hc z hz).2).trans
      rw [← Nat.left_distrib]
      exact Nat.mul_le_mul_left A (by nlinarith)
  obtain ⟨n, hn⟩ := room P h (A * 27 ^ 2) (by positivity)
  obtain ⟨T, ht, hc⟩ := hp (26*n)
  have hl : A * (26*n+1)^2 ≤ A * 27^2 * 4^n := by
    have hs : n + 1 ≤ 2^n := Nat.lt_two_pow_self
    rw [mul_assoc, show (4:ℕ) = 2^2 from rfl, ← pow_mul, Nat.mul_comm 2 n, pow_mul, ← mul_pow]
    exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _)
  have := P.finite_wordLength_le (A * 27 ^ 2 * 4 ^ n)
  have hw : Nat.card T ≤ P.growth (A * 27 ^ 2 * 4 ^ n) := Nat.card_le_card_of_injective
    (fun x => ⟨x.val.val, (hc _ x.property).2.trans hl⟩) (by
      intro a b he
      have h' := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext h'))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ht] at hw
  exact hn.not_ge hw

private theorem finiteKernelGenerators (h : infrequentBound P) (H : Subgroup G)
    (hi : H.FiniteIndex) (f : H →* Multiplicative ℤ) (hf : Surjective f) : Group.FG f.ker := by
  classical
  have : Group.FG G := P.fg
  obtain ⟨n, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG H)
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  let J (x : H) := x * t ^ (-(f x).toAdd)
  have hk (x) : J x ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    unfold J
    rw [map_mul, map_zpow, ht, ← ofAdd_zsmul, zsmul_eq_mul, mul_one,
      Int.cast_id, ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]
  let size (g : H) := 2 * P.wordLength g.val + P.wordLength (J g).val +
    P.wordLength (J g⁻¹).val
  let A := (Finset.univ.sup fun i => size (Q.val i)) + 1
  obtain ⟨r, hr, hstable⟩ := stableSlice P h H f.ker A (Nat.succ_pos _)
  let T := {g : H | g ∈ f.ker ∧ P.wordLength g.val ≤ r}
  let L := Subgroup.closure T
  have hL : L ≤ f.ker := (Subgroup.closure_le _).mpr fun _ hu => hu.1
  have hmul (g y : H) (hg : 2 * P.wordLength g.val ≤ A) (hj : P.wordLength (J g).val ≤ A)
      (hy : J y ∈ L) : J (g*y) ∈ L := by
    have hconj : L ≤ L.comap (MulAut.conj g).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      change g * x * g⁻¹ ∈ L
      apply hstable
      · exact Subgroup.Normal.conj_mem (H := f.ker) _ hx.1 _
      · have hw := P.wordLength_mul_le (g.val * x.val) g.val⁻¹
        rw [P.wordLength_inv] at hw
        change P.wordLength (g.val * x.val * g.val⁻¹) ≤ _
        have := P.wordLength_mul_le g.val x.val
        have hxr := hx.2
        omega
    have he : J (g*y) = (g * J y * g⁻¹) * J g := by
      unfold J
      rw [map_mul, toAdd_mul, neg_add_rev, zpow_add]
      group
    rw [he]
    exact L.mul_mem (hconj hy) (subset_closure (show J g ∈ T from ⟨hk _, hj.trans hr⟩))
  have hall (x : H) : J x ∈ L := by
    have hx : x ∈ Subgroup.closure (Set.range Q.val) := by rw [Q.closure_eq_top]; trivial
    induction hx using Subgroup.closure_induction_left with
    | one => simp [J]
    | mul_left g hg y _ ih | inv_mul_cancel g hg y _ ih =>
      obtain ⟨i, rfl⟩ := hg
      have hs : size (Q.val i) < A := Nat.lt_succ_of_le (Finset.le_sup
        (f := fun i => size (Q.val i)) (Finset.mem_univ i))
      unfold size at hs
      apply hmul _ _ _ _ ih <;> first | omega | rw [Subgroup.coe_inv, P.wordLength_inv]; omega
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  refine ⟨T, le_antisymm hL (fun x hx => ?_), ?_⟩
  · simpa [J, MonoidHom.mem_ker.mp hx] using hall x
  · exact ((show {g : G | P.wordLength g ≤ r}.Finite from
      Set.finite_coe_iff.mp (P.finite_wordLength_le r)).preimage H.subtype_injective.injOn).subset
        (fun _ hu => hu.2)

public theorem extensionOnSubsequence [Infinite G]
    (h : ∃ C : ℕ, ∃ᶠ n in atTop, P.growth n ≤ C * (n + 1) ^ 12) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ,
      Surjective f ∧ Group.FG f.ker := by
  obtain ⟨H, hi, f, hf⟩ := mapsToIntegers P h
  exact ⟨H, hi, f, hf, finiteKernelGenerators P h H hi f hf⟩

end MathlibExt.Probability.CayleyPhaseTransition
