/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.DeficiencyOneTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The deficiency-one theorem for weakly reversible networks

On each linkage class, write `A` for its Laplacian and `P` for the subspace of incidence
vectors killed by the composition map. We seek positive weights `z` with `A z ∈ P` and
`log z` orthogonal to `P`. If `P` is a line, lift a generator `w` through `A` and shift the
lift along a positive kernel vector until it touches the boundary of the positive orthant.
Doing the same for `-w` gives a second endpoint. The two monomials with exponents the positive
and negative parts of `w` exchange order between the endpoints, so somewhere inside the
segment `w ⬝ᵥ log z = 0`.

Independence of the class subspaces then gives one linear functional realising all the log
ratios. `exists_pos_sub_mem_log_orthogonal` realises it in the prescribed compatibility class.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

open Finset
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

section Weights

variable {K R : Type*} [Fintype K] [DecidableEq K] [Fintype R] {s t : R → K} {a : R → ℝ}

/-- The weighted Laplacian as a linear map. -/
private noncomputable def lapMap (s t : R → K) (a : R → ℝ) : (K → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun := lap s t a
  map_add' x y := by
    funext i
    simp [lap, mul_add, add_mul, sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [lap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun r _ => by ring

/-- On a strongly connected class the Laplacian has a positive kernel vector and hits
all vectors of sum zero. Add the total mass at a fixed vertex to get an invertible map. -/
private theorem lap_solve [Nonempty K] (ha : ∀ r, 0 < a r)
    (hc : ∀ p : K → Prop, (∀ r, p (s r) → p (t r)) → (∃ i, p i) → ∀ i, p i) :
    (∃ e, (∀ i, 0 < e i) ∧ lapMap s t a e = 0) ∧
      ∀ w : K → ℝ, ∑ i, w i = 0 → ∃ v, lapMap s t a v = w := by
  obtain ⟨j⟩ := ‹Nonempty K›
  let L := lapMap s t a
  have hpos : ∀ v, L v = 0 → (∃ i, 0 < v i) → ∀ i, 0 < v i := fun v hv =>
    hc (fun i => 0 < v i) (pos_of_lap_eq_zero ha hv)
  let B : (K → ℝ) →ₗ[ℝ] (K → ℝ) := L + (LinearMap.single ℝ (fun _ : K => ℝ) j) ∘ₗ
    (∑ i : K, (LinearMap.proj i : (K → ℝ) →ₗ[ℝ] ℝ))
  have hB (v : K → ℝ) : B v = L v + Pi.single j (∑ i, v i) := by simp [B]
  have hsum (v : K → ℝ) : ∑ i, B v i = ∑ i, v i := by
    simp only [hB, Pi.add_apply, sum_add_distrib]
    rw [show ∑ i, L v i = 0 from sum_lap a v]
    simp
  have hsur : Function.Surjective B := by
    apply LinearMap.surjective_of_injective
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : ∑ i, v i = 0 := by rw [← hsum, hv]; simp
    rw [hB, h0, Pi.single_zero, add_zero] at hv
    have hneg : ∀ i ∈ univ, v i ≤ 0 := by
      intro i _
      exact not_lt.mp fun hi => (sum_pos (fun k _ => hpos v hv ⟨i, hi⟩ k) univ_nonempty).ne' h0
    exact funext fun i => (sum_eq_zero_iff_of_nonpos hneg).mp h0 i (mem_univ i)
  constructor
  · obtain ⟨e, he⟩ := hsur (Pi.single j 1)
    have h1 : ∑ i, e i = 1 := by rw [← hsum, he]; simp
    rw [hB, h1, add_eq_right] at he
    refine ⟨e, hpos e he ?_, he⟩
    by_contra! h
    exact one_pos.not_ge (h1 ▸ sum_nonpos (s := univ) fun i _ => h i)
  · intro w hw
    obtain ⟨v, hv⟩ := hsur w
    have h0 : ∑ i, v i = 0 := by rw [← hsum, hv, hw]
    rw [hB, h0, Pi.single_zero, add_zero] at hv
    exact ⟨v, hv⟩

omit [Fintype K] in
/-- At a zero coordinate of a nonnegative vector, only inflows contribute. If the vector
has both zero and positive coordinates, at least one such inflow is strictly positive. -/
private theorem boundary_inflow (ha : ∀ r, 0 < a r)
    (hc : ∀ p : K → Prop, (∀ r, p (s r) → p (t r)) → (∃ i, p i) → ∀ i, p i)
    {u : K → ℝ} (hu : ∀ i, 0 ≤ u i) (hz : ∃ i, u i = 0) (hp : ∃ i, 0 < u i) :
    (∀ i, u i = 0 → 0 ≤ lapMap s t a u i) ∧ ∃ i, u i = 0 ∧ 0 < lapMap s t a u i := by
  have hin (i : K) (hi : u i = 0) :
      lapMap s t a u i = ∑ r, if t r = i then a r * u (s r) else 0 := by
    change lap s t a u i = _
    apply sum_congr rfl
    intro r _
    by_cases h : s r = i <;> simp [h, hi]
  have hn (i : K) (r : R) : 0 ≤ if t r = i then a r * u (s r) else 0 :=
    ite_nonneg (mul_nonneg (ha r).le (hu _)) le_rfl
  constructor
  · intro i hi
    rw [hin i hi]
    exact sum_nonneg fun r _ => hn i r
  · obtain ⟨i, hi⟩ := hz
    have hcross : ¬ ∀ r, 0 < u (s r) → 0 < u (t r) := fun h =>
      (hc (fun j => 0 < u j) h hp i).ne' hi
    push Not at hcross
    obtain ⟨r, hr, ht⟩ := hcross
    have h0 := le_antisymm ht (hu _)
    refine ⟨t r, h0, ?_⟩
    rw [hin _ h0]
    exact sum_pos' (fun q _ => hn _ q) ⟨r, mem_univ _, by simpa using mul_pos (ha r) hr⟩

/-- At a boundary point with nonzero Laplacian, the positive-part monomial vanishes
and the negative-part monomial is positive. -/
private theorem boundary_products (ha : ∀ r, 0 < a r)
    (hc : ∀ p : K → Prop, (∀ r, p (s r) → p (t r)) → (∃ i, p i) → ∀ i, p i)
    {u w : K → ℝ} (hu : ∀ i, 0 ≤ u i) (hz : ∃ i, u i = 0)
    (hl : lapMap s t a u = w) (hw : w ≠ 0) :
    ∏ i, u i ^ max (w i) 0 < ∏ i, u i ^ max (-w i) 0 := by
  have hp : ∃ i, 0 < u i := by
    by_contra! h
    have hu0 : u = 0 := funext fun i => le_antisymm (h i) (hu i)
    exact hw (by rw [← hl, hu0, map_zero])
  have hh := boundary_inflow ha hc hu hz hp
  rw [hl] at hh
  obtain ⟨hn, i, hi, hwi⟩ := hh
  rw [prod_eq_zero (mem_univ i) (by rw [hi, max_eq_left hwi.le, Real.zero_rpow hwi.ne'])]
  refine prod_pos fun j _ => ?_
  rcases (hu j).eq_or_lt with hj | hj
  · rw [max_eq_right (neg_nonpos.mpr (hn j hj.symm)), Real.rpow_zero]
    exact one_pos
  · exact Real.rpow_pos_of_pos hj _

/-- The log-pairing with `w` vanishes inside the segment joining two nonnegative
boundary lifts of `w` and `-w` with no common zero. -/
private theorem segment_root (ha : ∀ r, 0 < a r)
    (hc : ∀ p : K → Prop, (∀ r, p (s r) → p (t r)) → (∃ i, p i) → ∀ i, p i)
    {u v w : K → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu0 : ∃ i, u i = 0) (hv0 : ∃ i, v i = 0) (huv : ∀ i, 0 < u i + v i)
    (hlu : lapMap s t a u = w) (hlv : lapMap s t a v = -w) (hw : w ≠ 0) :
    ∃ z : K → ℝ, (∀ i, 0 < z i) ∧ (∃ b : ℝ, lapMap s t a z = b • w) ∧
      (fun i => Real.log (z i)) ⬝ᵥ w = 0 := by
  let z (b : ℝ) := (1 - b) • u + b • v
  let f (q : K → ℝ) (b : ℝ) := ∏ i, z b i ^ max (q i) 0
  have hcont (q : K → ℝ) : Continuous (f q) := by
    refine continuous_finsetProd univ fun i _ => ?_
    exact (Real.continuous_rpow_const (le_max_right (q i) 0)).comp
      (show Continuous (fun b => z b i) by simp only [z, Pi.add_apply, Pi.smul_apply]; fun_prop)
  have hleft : f w 0 - f (-w) 0 < 0 := by
    simpa [f, z, sub_neg] using boundary_products ha hc hu hu0 hlu hw
  have hright : 0 < f w 1 - f (-w) 1 := by
    simpa [f, z, sub_pos] using boundary_products ha hc hv hv0 hlv (neg_ne_zero.mpr hw)
  obtain ⟨b, ⟨hb, hb'⟩, heq⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
    ((hcont w).sub (hcont (-w))).continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨hleft, hright⟩)
  have hz (i : K) : 0 < z b i := by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (hu i).eq_or_lt with h | h
    · rw [← h, mul_zero, zero_add]
      exact mul_pos hb (by simpa [← h] using huv i)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb') h) (mul_nonneg hb.le (hv i))
  refine ⟨z b, hz, ⟨1 - b - b, ?_⟩, ?_⟩
  · simp only [z, map_add, map_smul, hlu, hlv, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  · have hlog (q : K → ℝ) : Real.log (f q b) = ∑ i, max (q i) 0 * Real.log (z b i) := by
      unfold f
      rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hz i) _).ne']
      exact sum_congr rfl fun i _ => Real.log_rpow (hz i) _
    have he : f w b = f (-w) b := sub_eq_zero.mp heq
    have he' := sub_eq_zero.mpr (congrArg Real.log he)
    rw [hlog, hlog, ← sum_sub_distrib] at he'
    refine Eq.trans (sum_congr rfl fun i _ => ?_) he'
    simp only [Pi.neg_apply]
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring

/-- Solve the class weight equations by lifting a generator of the deficiency space. -/
private theorem lap_weights [Nonempty K] (ha : ∀ r, 0 < a r)
    (hc : ∀ p : K → Prop, (∀ r, p (s r) → p (t r)) → (∃ i, p i) → ∀ i, p i)
    (P : Submodule ℝ (K → ℝ)) (hd : Module.finrank ℝ P ≤ 1)
    (hs : ∀ w ∈ P, ∑ i, w i = 0) :
    ∃ z : K → ℝ, (∀ i, 0 < z i) ∧ lapMap s t a z ∈ P ∧
      ∀ p ∈ P, (fun i => Real.log (z i)) ⬝ᵥ p = 0 := by
  obtain ⟨⟨e, he, he0⟩, hsolve⟩ := lap_solve ha hc
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hd
  suffices ∃ z : K → ℝ, (∀ i, 0 < z i) ∧ (∃ b : ℝ, lapMap s t a z = b • (w : K → ℝ)) ∧
      (fun i => Real.log (z i)) ⬝ᵥ (w : K → ℝ) = 0 by
    obtain ⟨z, hz, ⟨b, hb⟩, hlog⟩ := this
    refine ⟨z, hz, hb.symm ▸ P.smul_mem b w.2, fun p hp => ?_⟩
    obtain ⟨c, hc'⟩ := hw ⟨p, hp⟩
    have heq : c • (w : K → ℝ) = p := congrArg Subtype.val hc'
    rw [← heq, dotProduct_smul, hlog, smul_zero]
  by_cases hw0 : (w : K → ℝ) = 0
  · exact ⟨e, he, ⟨0, by rw [he0, zero_smul]⟩, by rw [hw0, dotProduct_zero]⟩
  obtain ⟨v, hv⟩ := hsolve w (hs _ w.2)
  let q (i : K) := v i / e i
  obtain ⟨i, -, hmin⟩ := univ.exists_min_image q univ_nonempty
  obtain ⟨j, -, hmax⟩ := univ.exists_max_image q univ_nonempty
  let l := v - q i • e
  let u := q j • e - v
  have hl : lapMap s t a l = w := by simp [l, hv, he0]
  have hu : lapMap s t a u = -(w : K → ℝ) := by simp [u, hv, he0]
  have hle (k : K) : 0 ≤ l k := sub_nonneg.mpr ((le_div_iff₀ (he k)).mp (hmin k (mem_univ k)))
  have hue (k : K) : 0 ≤ u k := sub_nonneg.mpr ((div_le_iff₀ (he k)).mp (hmax k (mem_univ k)))
  have hlt : q i < q j := by
    refine (hmin j (mem_univ j)).lt_of_ne fun h => hw0 ?_
    have hl0 : l = 0 := by
      funext k
      have heq : q i = q k := le_antisymm (hmin k (mem_univ k)) (h ▸ hmax k (mem_univ k))
      simp [l, heq, q, (he k).ne']
    rw [← hl, hl0, map_zero]
  refine segment_root ha hc hle hue ⟨i, by simp [l, q, (he i).ne']⟩
    ⟨j, by simp [u, q, (he j).ne']⟩ (fun k => ?_) hl hu hw0
  simp only [l, u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_lt_mul_of_pos_right hlt (he k)]

end Weights

variable {S ρ : Type*} {N : ReactionNetwork S ρ}

/-- Weak reversibility makes every nonempty forward-closed subset of a class the entire
class: follow a return path to get backward closure. -/
private theorem class_closed [Finite ρ] (hwr : N.IsWeaklyReversible)
    (θ : N.linkageGraph.ConnectedComponent) (p : θ.supp → Prop)
    (hp : ∀ r, p (sK θ r) → p (tK θ r)) (hne : ∃ c, p c) : ∀ c, p c := by
  classical
  let : Fintype θ.supp := Fintype.ofFinite _
  let U := univ.filter p
  have hm (c) : c ∈ U ↔ p c := by simp [U]
  have hU : ∀ r, sK θ r ∈ U → tK θ r ∈ U := fun r h => (hm _).2 (hp r ((hm _).1 h))
  have hboth (r) : sK θ r ∈ U ↔ tK θ r ∈ U := by
    refine ⟨hU r, fun h => ?_⟩
    obtain ⟨d, hd, he⟩ := lift_reach U hU (hwr r.1) ⟨tK θ r, h, rfl⟩
    have : d = sK θ r := Subtype.ext (Subtype.ext he)
    exact this ▸ hd
  obtain ⟨c, hc⟩ := hne
  rcases class_hconn U hboth with h | h
  · exact absurd ((hm c).2 hc) (by simp [h])
  · exact fun d => (hm d).1 (by rw [h]; exact mem_univ _)

/-- For each class, one functional on the species space prescribes the log ratios that
make its field vanish. Only the values on reaction vectors matter. -/
private theorem class_functional [Fintype S] [Fintype ρ] (hwr : N.IsWeaklyReversible)
    (θ : N.linkageGraph.ConnectedComponent) (hd : N.linkageClassDeficiency θ ≤ 1)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) :
    ∃ φ : Module.Dual ℝ (S → ℝ), ∀ x : S → ℝ, (∀ i, 0 < x i) →
      (∀ v ∈ N.linkageClassStoichiometricSubspace θ, (fun i => Real.log (x i)) ⬝ᵥ v = φ v) →
      N.linkageClassField θ k x = 0 := by
  classical
  let : Fintype θ.supp := Fintype.ofFinite _
  have : Nonempty θ.supp := θ.nonempty_supp.to_subtype
  let a : {r // N.linkageClassOf r = θ} → ℝ := fun r => k r.1
  let Y := (Matrix.of fun i (c : θ.supp) => (c.1.1 i : ℝ)).mulVecLin
  let D := Submodule.span ℝ (Set.range fun r : {r // N.linkageClassOf r = θ} =>
    (Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1 : θ.supp → ℝ))
  have hs : ∀ w ∈ D, ∑ c, w c = 0 := by
    intro w hw'
    induction hw' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨r, rfl⟩ := hw
      simp [sum_sub_distrib]
    | zero => simp
    | add x y _ _ hx hy => simp [sum_add_distrib, hx, hy]
    | smul b x _ hx => simp [← mul_sum, hx]
  obtain ⟨z, hz, hL, hlog⟩ := lap_weights (a := a) (fun r => hk r.1) (class_closed hwr θ)
    (LinearMap.ker Y ⊓ D) (finrank_ker_inf_le_one hd) (fun w hw => hs w hw.2)
  let F := Y.comp D.subtype
  let g := (dotProductEquiv ℝ θ.supp (fun c => Real.log (z c))).comp D.subtype
  have hg : g ∈ LinearMap.range F.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun d hd => hlog d ⟨LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hd), d.2⟩
  obtain ⟨φ, hφ⟩ := hg
  refine ⟨φ, fun x hx hpair => ?_⟩
  let p (c : θ.supp) := Real.log (mono x c / z c)
  have hp (c : θ.supp) : p c = (fun i => Real.log (x i)) ⬝ᵥ
      (fun i => (c.1.1 i : ℝ)) - Real.log (z c) := by
    unfold p
    rw [Real.log_div (mono_pos hx c).ne' (hz c).ne', mono,
      Real.log_prod (fun i _ => pow_ne_zero _ (hx i).ne')]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Real.log_pow, mul_comm]
  have he (r : {r // N.linkageClassOf r = θ}) : p (sK θ r) = p (tK θ r) := by
    let d : D := ⟨Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1, Submodule.subset_span ⟨r, rfl⟩⟩
    have hY : F d = (fun i => (N.prod r.1 i : ℝ)) - (fun i => (N.src r.1 i : ℝ)) := by
      change Y (Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1) = _
      rw [map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one]
      rfl
    have h := LinearMap.congr_fun hφ d
    change φ (F d) = (fun c => Real.log (z c)) ⬝ᵥ
      (Pi.single (tK θ r) 1 - Pi.single (sK θ r) 1) at h
    rw [← hpair (F d) (by rw [hY]; exact reactionVector_mem_linkageClassStoichiometricSubspace r.2),
      hY, dotProduct_sub, dotProduct_sub, dotProduct_single_one, dotProduct_single_one] at h
    rw [hp, hp]
    simp only [sK, tK] at h ⊢
    linarith only [h]
  obtain ⟨c₀⟩ := ‹Nonempty θ.supp›
  have hc := class_closed hwr θ (fun c => p c₀ = p c) (fun r h => h.trans (he r)) ⟨c₀, rfl⟩
  let b := mono x c₀ / z c₀
  have hmono : (mono x : θ.supp → ℝ) = b • z := by
    funext c
    have hrat : b = mono x c / z c := Real.log_injOn_pos
      (div_pos (mono_pos hx c₀) (hz c₀)) (div_pos (mono_pos hx c) (hz c)) (hc c)
    exact ((eq_div_iff (hz c).ne').mp hrat).symm
  have hzero : Y (lapMap (sK θ) (tK θ) a (mono x)) = 0 := by
    rw [hmono, map_smul, map_smul, LinearMap.mem_ker.mp hL.1, smul_zero]
  funext i
  rw [linkageClassField_eq_sum]
  have hi := congrFun hzero i
  change ∑ c, (c.1.1 i : ℝ) * lap (sK θ) (tK θ) a (mono x) c = 0 at hi
  rw [sum_mul_lap] at hi
  exact hi

/-- Linear functionals on independent subspaces can be realised simultaneously by
pairing with one vector. -/
private theorem glue_pairings {ι : Type*} [Finite ι] [Fintype S] (V : ι → Submodule ℝ (S → ℝ))
    (hind : iSupIndep V) (φ : ι → Module.Dual ℝ (S → ℝ)) :
    ∃ μ : S → ℝ, ∀ i, ∀ v ∈ V i, μ ⬝ᵥ v = φ i v := by
  classical
  let := Fintype.ofFinite ι
  let F : (∀ i, V i) →ₗ[ℝ] (S → ℝ) := ∑ i, (V i).subtype ∘ₗ LinearMap.proj i
  let G : Module.Dual ℝ (∀ i, V i) := ∑ i, φ i ∘ₗ (V i).subtype ∘ₗ LinearMap.proj i
  have hsur : Function.Surjective F.dualMap := by
    rw [LinearMap.dualMap_surjective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hs : ∑ i, (v i : S → ℝ) = 0 := by simpa [F] using hv
    exact funext fun i => Subtype.ext ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind
      univ (fun j => (v j : S → ℝ)) (fun j _ => (v j).2) hs i (mem_univ i))
  obtain ⟨ψ, hψ⟩ := hsur G
  obtain ⟨μ, hμ⟩ := (dotProductEquiv ℝ S).surjective ψ
  refine ⟨μ, fun i v hv => ?_⟩
  have hi := LinearMap.congr_fun hψ (Pi.single i ⟨v, hv⟩)
  change dotProductEquiv ℝ S μ v = _
  rw [hμ]
  simp only [LinearMap.dualMap_apply, F, G, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.subtype_apply] at hi
  rw [sum_eq_single i, sum_eq_single i, Pi.single_eq_same] at hi
  · exact hi
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]; simp
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]; rfl
  · simp

variable (N)

/-- **Deficiency-one theorem, weakly reversible case** (Feinberg 1987, Theorem 6.2.1). Let the
network have finitely many species (`[Fintype S]`), reactions (`[Fintype ρ]`) and linkage
classes. Suppose each linkage class contains just one terminal strong linkage class, every
linkage-class deficiency is at most one, the linkage-class deficiencies sum to the deficiency of
the network, and the network is weakly reversible. Then for all positive rate constants `k` and
every positive state `x₀` there is exactly one positive steady state `x` of the mass-action
system with `x - x₀` in the stoichiometric subspace.

Source: M. Feinberg, Chem. Eng. Sci. 42 (1987) 2229–2268, Theorem 6.2.1.

Source: M. D. Johnston, J. Math. Chem. 54 (2016) 1612–1631, Theorem 2.2 (arXiv:1602.08396v2), the
case of natural-number coefficients. -/
theorem existsUnique_pos_steadyState_of_isWeaklyReversible [Fintype S] [Fintype ρ]
    (hT : OneTerminalClassPerLinkageClass N)
    [Fintype N.linkageGraph.ConnectedComponent] (hδ : ∀ θ, N.linkageClassDeficiency θ ≤ 1)
    (hsum : ∑ θ, N.linkageClassDeficiency θ = N.deficiency)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x₀ : S → ℝ}
    (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : S → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k x = 0 := by
  choose φ hφ using fun θ => class_functional hwr θ (hδ θ) hk
  obtain ⟨μ, hμ⟩ := glue_pairings _ (sum_linkageClassDeficiency_eq_iff.mp hsum) φ
  obtain ⟨x, hx, hmem, horth⟩ := exists_pos_sub_mem_log_orthogonal N.stoichiometricSubspace
    (fun i => Real.exp_pos (μ i)) hx₀
  have heq : N.massActionField k x = 0 := by
    refine (massActionField_eq_zero_iff_of_sum_linkageClassDeficiency_eq hsum).mpr fun θ =>
      hφ θ x hx fun v hv => ?_
    have h := horth v (linkageClassStoichiometricSubspace_le θ hv)
    simp only [Real.log_exp] at h
    rw [← hμ θ v hv, ← sub_eq_zero, ← sub_dotProduct]
    exact h
  refine ⟨x, ⟨hx, hmem, heq⟩, fun y hy => ?_⟩
  apply eq_of_pos_steadyState N hT hδ hsum hk hy.1 hx _ hy.2.2 heq
  simpa using N.stoichiometricSubspace.sub_mem hy.2.1 hmem

end WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted
