/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.EpistasisPropagation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint perturbations of two reversible reactions

The small-effect epistasis coefficient has a simultaneous limit. It is nonpositive for strictly
parallel reactions and at least one for strictly serial reactions.
-/

@[expose] public section

namespace WantedExt.Biology.SerialParallelEpistasisWanted

open Filter Topology
open WantedExt.Biology.EpistasisPropagationWanted

/-- The undirected graph of positive-rate reactions within the two-port module. -/
def moduleGraph {V : Type*} [DecidableEq V] (k : V → V → ℝ)
    (I : Finset V) (a b : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j =>
    i ∈ insert a (insert b I) ∧ j ∈ insert a (insert b I) ∧ 0 < k i j

/-- Parallel reactions have simple I/O paths containing the first but not the second reaction,
and the second but not the first. These paths are necessarily distinct. -/
def IsParallel {V : Type*} (G : SimpleGraph V) (a b : V) (e f : Sym2 V) : Prop :=
  ∃ p q : G.Walk a b, p.IsPath ∧ q.IsPath ∧
    e ∈ p.edges ∧ f ∉ p.edges ∧ f ∈ q.edges ∧ e ∉ q.edges

/-- Serial reactions occur together on a simple I/O path. -/
def IsSerial {V : Type*} (G : SimpleGraph V) (a b : V) (e f : Sym2 V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ e ∈ p.edges ∧ f ∈ p.edges

/-- Strictly parallel reactions are parallel and are not serial. -/
def IsStrictlyParallel {V : Type*} (G : SimpleGraph V) (a b : V)
    (e f : Sym2 V) : Prop :=
  IsParallel G a b e f ∧ ¬ IsSerial G a b e f

/-- Strictly serial reactions are serial and are not parallel. -/
def IsStrictlySerial {V : Type*} (G : SimpleGraph V) (a b : V)
    (e f : Sym2 V) : Prop :=
  IsSerial G a b e f ∧ ¬ IsParallel G a b e f

/-- Scale both directions of each focal reversible reaction by its relative mutation factor. -/
noncomputable def mutateRates {V : Type*} [DecidableEq V] (k : V → V → ℝ)
    (e f : Sym2 V) (d : ℝ × ℝ) : V → V → ℝ :=
  fun i j => k i j * (if s(i, j) = e then 1 + d.1 else 1) *
    (if s(i, j) = f then 1 + d.2 else 1)

/-- The module's effective forward rate after the two independent reaction mutations. -/
noncomputable def twoReactionRate {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) (a b : V) (e f : Sym2 V)
    (d : ℝ × ℝ) : ℝ :=
  reducedRate (mutateRates k e f d) I a b

end WantedExt.Biology.SerialParallelEpistasisWanted

end

namespace WantedExt.Biology.SerialParallelEpistasisWanted

open Filter Topology Finset
open WantedExt.Biology.EpistasisPropagationWanted

noncomputable section

private def punctured := 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)

private def change (F : ℝ × ℝ → ℝ) (d : ℝ × ℝ) := (F d - F (0, 0)) / F (0, 0)

private def joint (F : ℝ × ℝ → ℝ) (d : ℝ × ℝ) :=
  epistasis (change F (d.1, 0)) (change F (0, d.2)) (change F d)

private lemma cancellation {a b A B T p q P Q P' Q' : ℝ}
    (hp : P - p = -(a * P * A + b * Q * T)) (hq : Q - q = -(a * P * T + b * Q * B))
    (hp' : P' - p = -(a * P' * A)) (hq' : Q' - q = -(b * Q' * B)) :
    (a * P * p + b * Q * q) - a * P' * p - b * Q' * q =
      -(a * b * T * (Q * P' + P * Q')) := by
  have hx : p * (P - P') = -(b * Q * T * P') := by
    linear_combination P' * hp - P * hp'
  have hy : q * (Q - Q') = -(a * P * T * Q') := by
    linear_combination Q' * hq - Q * hq'
  linear_combination a * hx + b * hy

private lemma coeff {a b F p q P Q P' Q' T X : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : F ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hp' : P' ≠ 0) (hq' : Q' ≠ 0)
    (h : X - a * P' * p - b * Q' * q = -(a * b * T * (Q * P' + P * Q'))) :
    epistasis (a * P' * p / F) (b * Q' * q / F) (X / F) =
      -(F * T) * (Q * P' + P * Q') / (2 * (p * q) * (P' * Q')) := by
  unfold epistasis
  rw [← sub_div, ← sub_div, h]
  field_simp

-- The two perturbed voltage drops obey two scalar feedback equations.
private lemma small_effect (F P Q : ℝ × ℝ → ℝ) (ok : ℝ × ℝ → Prop)
    (c d A B T : ℝ) (hc : 0 < c) (hd : 0 < d) (hy : 0 < F (0, 0))
    (hA : deriv (fun t => F (t, 0)) 0 ≠ 0) (hB : deriv (fun t => F (0, t)) 0 ≠ 0)
    (hp : ContinuousAt P (0, 0)) (hq : ContinuousAt Q (0, 0))
    (h : ∀ᶠ z in 𝓝 (0, 0), ok z ∧
      F z - F (0, 0) = z.1 * c * P z * P (0, 0) + z.2 * d * Q z * Q (0, 0) ∧
      P z - P (0, 0) = -(z.1 * c * P z * A + z.2 * d * Q z * T) ∧
      Q z - Q (0, 0) = -(z.1 * c * P z * T + z.2 * d * Q z * B)) :
    P (0, 0) ≠ 0 ∧ Q (0, 0) ≠ 0 ∧ punctured.NeBot ∧
    (∀ᶠ z in punctured, -1 < z.1 ∧ -1 < z.2 ∧
      (∀ t : ℝ × ℝ, t = z ∨ t = (z.1, 0) ∨ t = (0, z.2) → ok t ∧ 0 < F t) ∧
      change F (z.1, 0) ≠ 0 ∧ change F (0, z.2) ≠ 0) ∧
    Tendsto (joint F) punctured (𝓝 (-(F (0, 0) * T) / (P (0, 0) * Q (0, 0)))) := by
  have h1 : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h2 : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hp0 : P (0, 0) ≠ 0 := by
    intro he
    have hcst : (fun t => F (t, 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ => F (0, 0) := by
      filter_upwards [h1.eventually h] with t ht
      exact sub_eq_zero.mp (by simpa [he] using ht.2.1)
    exact hA (hcst.deriv_eq.trans (deriv_const _ _))
  have hq0 : Q (0, 0) ≠ 0 := by
    intro he
    have hcst : (fun t => F (0, t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => F (0, 0) := by
      filter_upwards [h2.eventually h] with t ht
      exact sub_eq_zero.mp (by simpa [he] using ht.2.1)
    exact hB (hcst.deriv_eq.trans (deriv_const _ _))
  have hF : ContinuousAt F (0, 0) := by
    have hcont : ContinuousAt (fun z : ℝ × ℝ =>
        z.1 * c * P z * P (0, 0) + z.2 * d * Q z * Q (0, 0) + F (0, 0)) (0, 0) := by
      fun_prop
    apply hcont.congr
    filter_upwards [h] with z hz
    exact (sub_eq_iff_eq_add.mp hz.2.1).symm
  have hl : punctured.NeBot := by
    change (𝓝[({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)] (0, 0)).NeBot
    rw [nhdsWithin_prod_eq]
    infer_instance
  have hz : Tendsto (fun z : ℝ × ℝ => z) punctured (𝓝 (0, 0)) := nhdsWithin_le_nhds
  have hz1 := h1.comp hz.fst_nhds
  have hz2 := h2.comp hz.snd_nhds
  have hp1 := hp.tendsto.comp hz1
  have hq2 := hq.tendsto.comp hz2
  have hd0 : ∀ᶠ z in punctured, z.1 ≠ 0 ∧ z.2 ≠ 0 := self_mem_nhdsWithin
  have hne := (hp1.eventually_ne hp0).and (hq2.eventually_ne hq0)
  refine ⟨hp0, hq0, hl, ?_, ?_⟩
  · have hgood := h.and (hF.eventually (lt_mem_nhds hy))
    filter_upwards [hz.eventually hgood, hz1.eventually hgood, hz2.eventually hgood,
      hz.fst_nhds.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      hz.snd_nhds.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)), hd0, hne]
      with z hz' he hf hx hy' hn hn'
    simp only [Function.comp_apply] at he hf hn'
    refine ⟨hx, hy', ?_, ?_, ?_⟩
    · rintro t (rfl | rfl | rfl)
      · exact ⟨hz'.1.1, hz'.2⟩
      · exact ⟨he.1.1, he.2⟩
      · exact ⟨hf.1.1, hf.2⟩
    · unfold change
      rw [he.1.2.1]
      simp only [zero_mul, add_zero]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn.1 hc.ne') hn'.1) hp0) hy.ne'
    · unfold change
      rw [hf.1.2.1]
      simp only [zero_mul, zero_add]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn.2 hd.ne') hn'.2) hq0) hy.ne'
  · let R := fun z : ℝ × ℝ => -(F (0, 0) * T) * (Q z * P (z.1, 0) + P z * Q (0, z.2)) /
        (2 * (P (0, 0) * Q (0, 0)) * (P (z.1, 0) * Q (0, z.2)))
    have hR : ContinuousAt R (0, 0) := by
      have hP : ContinuousAt (fun z : ℝ × ℝ => P (z.1, 0)) (0, 0) :=
        hp.tendsto.comp (h1.comp continuous_fst.continuousAt)
      have hQ : ContinuousAt (fun z : ℝ × ℝ => Q (0, z.2)) (0, 0) :=
        hq.tendsto.comp (h2.comp continuous_snd.continuousAt)
      exact (continuousAt_const.mul ((hq.mul hP).add (hp.mul hQ))).div
        (continuousAt_const.mul (hP.mul hQ)) (by simp [hp0, hq0])
    have heq : R (0, 0) = -(F (0, 0) * T) / (P (0, 0) * Q (0, 0)) := by
      dsimp [R]
      field_simp
      ring
    rw [← heq]
    apply (hR.tendsto.comp hz).congr'
    filter_upwards [hz.eventually h, hz1.eventually h, hz2.eventually h, hd0, hne]
      with z h0 he hf hn hn'
    simp only [Function.comp_apply, zero_mul, add_zero, zero_add] at he hf hn'
    dsimp only [Function.comp_apply, id, R, joint, change]
    rw [he.2.1, hf.2.1, h0.2.1]
    exact (coeff (mul_ne_zero hn.1 hc.ne') (mul_ne_zero hn.2 hd.ne') hy.ne' hp0 hq0 hn'.1 hn'.2
      (cancellation h0.2.2.1 h0.2.2.2 he.2.2.1 hf.2.2.2)).symm

variable {V : Type*} [Fintype V] [DecidableEq V]

-- For symmetric conductances the pairing of current with a test voltage is symmetric.
-- A drive fixes the port voltages; a response injects a unit dipole with both ports grounded.
private def current (c : V → V → ℝ) (u : V → ℝ) (i : V) := ∑ j, c i j * (u i - u j)

private def energy (c : V → V → ℝ) (u z : V → ℝ) := ∑ i, current c u i * z i

private def drive (c : V → V → ℝ) (a b : V) (u : V → ℝ) (Y : ℝ) : Prop :=
  u a = 0 ∧ u b = 1 ∧ ∀ z, energy c u z = Y * (z b - z a)

private def response (c : V → V → ℝ) (a b x y : V) (v : V → ℝ) : Prop :=
  v a = 0 ∧ v b = 0 ∧ ∀ z : V → ℝ, z a = 0 → z b = 0 → energy c v z = z x - z y

open Matrix

private def conduct (k : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b i j : V) :=
  if i ∈ insert a (insert b I) ∧ j ∈ insert a (insert b I) then k i j * w i else 0

-- The generator acts on concentrations, so the voltage equation uses its transpose.
-- Use a row vector for the internal voltage and the inverse on the right.
private def potential (k : V → V → ℝ) (I : Finset V) (b : V) (B : ℝ) (g : V → ℝ) (i : V) :=
  if hi : i ∈ I then -(((fun j : I => g j) ᵥ* (internalMatrix k I)⁻¹) ⟨i, hi⟩)
  else if i = b then B else 0

omit [Fintype V] in
private lemma conduct_symm {k : V → V → ℝ} {w : V → ℝ} (I : Finset V) (a b : V)
    (h : ∀ i j, k i j * w i = k j i * w j) (i j : V) :
    conduct k w I a b i j = conduct k w I a b j i := by
  unfold conduct
  simp only [and_comm, h i j]

private lemma current_apply {k : V → V → ℝ} {I : Finset V} {a b i : V} (w u : V → ℝ)
    (hm : IsTwoPortModule k I a b) (hi : i ∈ insert a (insert b I)) (ha : u a = 0) :
    current (conduct k w I a b) u i =
      ((∑ j ∈ insert a (insert b I), k i j) * u i - k i b * u b -
        ∑ j : I, u j * k i j) * w i := by
  let M := insert a (insert b I)
  have hM : a ∉ insert b I := by simp [hm.1, hm.2.1]
  have hsum : (∑ j ∈ M, u j * k i j) = k i b * u b + ∑ j : I, u j * k i j := by
    rw [show M = insert a (insert b I) from rfl, sum_insert hM,
      sum_insert hm.2.2.1, sum_subtype I (fun j => Iff.rfl) (fun j => u j * k i j), ha]
    ring
  unfold current
  rw [← sum_subset (subset_univ M) (fun j _ hj => by
    simp [conduct, show j ∉ insert a (insert b I) from hj])]
  calc
    _ = ((∑ j ∈ M, k i j) * u i - ∑ j ∈ M, u j * k i j) * w i := by
      rw [sum_mul, ← sum_sub_distrib, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      change j ∈ insert a (insert b I) at hj
      rw [conduct, ite_eq_left ⟨hi, hj⟩]
      ring
    _ = _ := by rw [hsum]; ring

private lemma current_interior {k : V → V → ℝ} {I : Finset V} {a b : V}
    (w : V → ℝ) (hm : IsTwoPortModule k I a b) (hdiag : ∀ i, k i i = 0)
    (hI : (internalMatrix k I).det ≠ 0) (B : ℝ) (g : V → ℝ) (i : I) :
    current (conduct k w I a b) (potential k I b B g) i = (g i - k i b * B) * w i := by
  let u := potential k I b B g
  have ha : u a = 0 := by simp [u, potential, hm.2.1, hm.1]
  have hb : u b = B := by simp [u, potential, hm.2.2.1]
  have hrow : (fun j : I => u j) = -((fun j : I => g j) ᵥ* (internalMatrix k I)⁻¹) := by
    funext j
    simp [u, potential, j.property]
  have heq : ((fun j : I => u j) ᵥ* internalMatrix k I) i = -g i := by
    rw [hrow, Matrix.neg_vecMul, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hI),
      vecMul_one]
    rfl
  have hform : ((fun j : I => u j) ᵥ* internalMatrix k I) i =
      (∑ j : I, u j * k i j) - (∑ l, k i l) * u i := by
    change (∑ j : I, u j * (if (j : V) = i then -(∑ l, k j l) else k i j)) = _
    calc
      _ = ∑ j : I, (u j * k i j - if j = i then (∑ l, k i l) * u i else 0) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases h : j = i
        · subst j; simp [hdiag]; ring
        · simp [h, show (j : V) ≠ i from fun he => h (Subtype.ext he)]
      _ = _ := by simp [sum_sub_distrib]
  have ht : ∑ j ∈ insert a (insert b I), k i j = ∑ j, k i j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp only [mem_insert, not_or] at hj
    exact (hm.2.2.2 _ i.property _ hj.2.2 hj.1 hj.2.1).1
  change current _ u i = _
  rw [current_apply w u hm (by simp [i.property]) ha, ht, hb]
  congr 1
  linarith only [heq, hform]

private lemma energy_apply (k : V → V → ℝ) (w u z : V → ℝ) {I : Finset V} {a b : V}
    (hm : IsTwoPortModule k I a b) :
    let c := conduct k w I a b
    energy c u z = current c u a * z a + (current c u b * z b + ∑ i : I, current c u i * z i) := by
  let M := insert a (insert b I)
  have hM : a ∉ insert b I := by simp [hm.1, hm.2.1]
  dsimp only [energy]
  rw [← sum_subset (subset_univ M) (fun i _ hi => by
    change i ∉ insert a (insert b I) at hi
    simp [current, conduct, hi]), show M = insert a (insert b I) from rfl, sum_insert hM,
    sum_insert hm.2.2.1, sum_subtype I (fun j => Iff.rfl) (fun j => current _ u j * z j)]

omit [DecidableEq V] in
private lemma total_current (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) (u : V → ℝ) :
    energy c u (fun _ => 1) = 0 := by
  simp only [energy, current, mul_one]
  have h : (∑ i, ∑ j, c i j * (u i - u j)) = -(∑ i, ∑ j, c i j * (u i - u j)) := by
    conv => lhs; rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring
  linarith

private lemma drive_potential {k : V → V → ℝ} {I : Finset V} {a b : V} {w : V → ℝ}
    (hm : IsTwoPortModule k I a b) (hdiag : ∀ i, k i i = 0)
    (hI : (internalMatrix k I).det ≠ 0) (hwa : w a = 1)
    (hs : ∀ i j, k i j * w i = k j i * w j) :
    drive (conduct k w I a b) a b (potential k I b 1 (fun j => k j b)) (reducedRate k I a b) := by
  let u := potential k I b 1 (fun j => k j b)
  let c := conduct k w I a b
  have ha : u a = 0 := by simp [u, potential, hm.2.1, hm.1]
  have hb : u b = 1 := by simp [u, potential, hm.2.2.1]
  have hi (i : I) : current c u i = 0 := by
    simpa using current_interior w hm hdiag hI 1 (fun j => k j b) i
  have he : current c u a = -reducedRate k I a b := by
    have ht : (∑ j : I, u j * k a j) =
        -(∑ i : I, ∑ j : I, k i b * (internalMatrix k I)⁻¹ i j * k a j) := by
      rw [sum_comm (f := fun i j : I => k i b * (internalMatrix k I)⁻¹ i j * k a j),
        ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp [u, potential, vecMul_apply, dotProduct, sum_mul]
    rw [current_apply w u hm (by simp) ha, ha, hb, hwa, ht]
    simp [reducedRate, hm.2.1, hm.2.2.1, hm.1]
    ring
  have ht := total_current c (conduct_symm I a b hs) u
  rw [energy_apply k w u _ hm] at ht
  change drive c a b u _
  refine ⟨ha, hb, fun z => ?_⟩
  rw [energy_apply k w u z hm]
  simp only [← show c = conduct k w I a b from rfl, hi, he, zero_mul, sum_const_zero, add_zero,
    mul_one] at ht ⊢
  linear_combination z b * ht

private lemma exists_response {k : V → V → ℝ} {I : Finset V} {a b x y : V} {w : V → ℝ}
    (hm : IsTwoPortModule k I a b) (hdiag : ∀ i, k i i = 0)
    (hI : (internalMatrix k I).det ≠ 0) (hw : ∀ i, 0 < w i)
    (he : (moduleGraph k I a b).Adj x y) :
    ∃ v, response (conduct k w I a b) a b x y v := by
  let g := fun i => ((if i = x then (1 : ℝ) else 0) - (if i = y then 1 else 0)) / w i
  let v := potential k I b 0 g
  refine ⟨v, by simp [v, potential, hm.2.1], by simp [v, potential, hm.2.2.1], ?_⟩
  intro z ha hb
  have hi (i : I) : current (conduct k w I a b) v i =
      (if (i : V) = x then (1 : ℝ) else 0) - (if (i : V) = y then 1 else 0) := by
    rw [current_interior w hm hdiag hI 0 g]
    simp [g, (hw i).ne']
  have hm' : x ∈ insert a (insert b I) ∧ y ∈ insert a (insert b I) := by
    rw [moduleGraph, SimpleGraph.fromRel_adj] at he
    rcases he.2 with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.1, h.1⟩
  have hsum (j : V) (hj : j ∈ insert a (insert b I)) :
      (∑ i : I, (if (i : V) = j then (1 : ℝ) else 0) * z i) = z j := by
    rw [← sum_subtype I (fun i => Iff.rfl) (fun i => (if i = j then (1 : ℝ) else 0) * z i)]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq']
    split_ifs with h
    · rfl
    · simp only [mem_insert, h, or_false] at hj
      rcases hj with rfl | rfl <;> simp [ha, hb]
  rw [energy_apply k w v z hm]
  simp only [ha, hb, mul_zero, zero_add, hi, sub_mul, sum_sub_distrib, hsum x hm'.1, hsum y hm'.2]

private def scaleEdge (c : V → V → ℝ) (e : Sym2 V) (d : ℝ) (i j : V) :=
  c i j * if s(i, j) = e then 1 + d else 1

omit [Fintype V] in
private lemma scale_symm {c : V → V → ℝ} (hs : ∀ i j, c i j = c j i) (e : Sym2 V)
    (d : ℝ) (i j : V) : scaleEdge c e d i j = scaleEdge c e d j i := by
  unfold scaleEdge
  rw [hs i j, Sym2.eq_swap (a := i) (b := j)]

private lemma scale_energy {c : V → V → ℝ} (hs : ∀ i j, c i j = c j i) {x y : V}
    (hxy : x ≠ y) (d : ℝ) (u z : V → ℝ) :
    energy (scaleEdge c s(x, y) d) u z = energy c u z + d * c x y * (u x - u y) * (z x - z y) := by
  have hi (i : V) : current (scaleEdge c s(x, y) d) u i = current c u i +
      (if i = x then d * c x y * (u x - u y) else 0) -
      (if i = y then d * c x y * (u x - u y) else 0) := by
    let D := d * c x y * (u x - u y)
    have aux (j : V) : scaleEdge c s(x, y) d i j * (u i - u j) = c i j * (u i - u j) +
        (if j = y then if i = x then D else 0 else 0) -
        (if j = x then if i = y then D else 0 else 0) := by
      by_cases h : s(i, j) = s(x, y)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [scaleEdge, D, hxy.symm]; ring
        · simp [scaleEdge, D, hxy, Sym2.eq_swap (a := i) (b := j), hs i j]; ring
      · rw [scaleEdge, ite_eq_right h]
        simp only [Sym2.eq_iff, not_or] at h
        split_ifs <;> first | ring1 | tauto
    simp only [current, aux, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, D]
  simp only [energy, hi, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  ring

private lemma perturbed_drive {k : V → V → ℝ} {I : Finset V} {a b x y r s : V} {w : V → ℝ}
    (hm : IsTwoPortModule k I a b) (hdiag : ∀ i, k i i = 0)
    (hwa : w a = 1) (hs : ∀ i j, k i j * w i = k j i * w j)
    (hxy : x ≠ y) (hrs : r ≠ s) (hne : s(x, y) ≠ s(r, s)) (z : ℝ × ℝ)
    (hdet : (internalMatrix (mutateRates k s(x, y) s(r, s) z) I).det ≠ 0) :
    let l := mutateRates k s(x, y) s(r, s) z
    let u := potential l I b 1 (fun j => l j b)
    let c := conduct k w I a b
    u a = 0 ∧ u b = 1 ∧ ∀ g, energy c u g + z.1 * c x y * (u x - u y) * (g x - g y) +
      z.2 * c r s * (u r - u s) * (g r - g s) = reducedRate l I a b * (g b - g a) := by
  intro l u c
  have hm' : IsTwoPortModule l I a b := by
    refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    intro i hi j hj hja hjb
    obtain ⟨hi', hj'⟩ := hm.2.2.2 i hi j hj hja hjb
    simp [l, mutateRates, hi', hj']
  have hs' (i j : V) : l i j * w i = l j i * w j := by
    simp only [l, mutateRates, Sym2.eq_swap (a := i) (b := j)]
    linear_combination (if s(j, i) = s(x, y) then 1 + z.1 else 1) *
      (if s(j, i) = s(r, s) then 1 + z.2 else 1) * hs i j
  have hd := drive_potential hm' (by simp [l, mutateRates, hdiag]) hdet hwa hs'
  refine ⟨hd.1, hd.2.1, fun g => ?_⟩
  have hc : conduct l w I a b = scaleEdge (scaleEdge c s(x, y) z.1) s(r, s) z.2 := by
    funext i j
    simp only [conduct, c, scaleEdge, l, mutateRates]
    split <;> ring
  have he : scaleEdge c s(x, y) z.1 r s = c r s := by simp [scaleEdge, hne.symm]
  have hcs := conduct_symm I a b hs
  rw [← hd.2.2 g, hc, scale_energy (scale_symm hcs _ _) hrs, scale_energy hcs hxy, he]

private lemma network (k : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b x y r s : V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0)
    (hw : ∀ i, 0 < w i) (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hm : IsTwoPortModule k I a b)
    (he : (moduleGraph k I a b).Adj x y) (hf : (moduleGraph k I a b).Adj r s)
    (hne : s(x, y) ≠ s(r, s)) (hI : (internalMatrix k I).det ≠ 0) :
    let F := twoReactionRate k I a b s(x, y) s(r, s)
    ∃ (c : V → V → ℝ) (U : ℝ × ℝ → V → ℝ) (v t : V → ℝ),
      (∀ i j, c i j = c j i) ∧ (∀ i j, 0 ≤ c i j) ∧
      (∀ i j, 0 < c i j ↔ (moduleGraph k I a b).Adj i j) ∧
      drive c a b (U (0, 0)) (F (0, 0)) ∧ response c a b x y v ∧ response c a b r s t ∧
      (∀ i, ContinuousAt (fun z => U z i) (0, 0)) ∧
      ∀ᶠ z in 𝓝 (0, 0), (internalMatrix (mutateRates k s(x, y) s(r, s) z) I).det ≠ 0 ∧
        U z a = 0 ∧ U z b = 1 ∧
        ∀ g, energy c (U z) g + z.1 * c x y * (U z x - U z y) * (g x - g y) +
          z.2 * c r s * (U z r - U z s) * (g r - g s) = F z * (g b - g a) := by
  let W := fun i => w i / w a
  have hw' (i) : 0 < W i := div_pos (hw i) (hw a)
  have hwa : W a = 1 := div_self (hw a).ne'
  have bal (i j : V) : k i j * W i = k j i * W j := by
    simp only [W, ← mul_div_assoc, hbalance i j]
  let c := conduct k W I a b
  have hs : ∀ i j, c i j = c j i := conduct_symm I a b bal
  have hn (i j) : 0 ≤ c i j := by
    unfold c conduct
    split
    · exact mul_nonneg (hk i j) (hw' i).le
    · exact le_rfl
  have hg (i j) : 0 < c i j ↔ (moduleGraph k I a b).Adj i j := by
    rw [moduleGraph, SimpleGraph.fromRel_adj]
    constructor
    · intro h
      unfold c conduct at h
      split at h
      next hmem =>
        have hpos := (mul_pos_iff_of_pos_right (hw' i)).mp h
        exact ⟨fun e => by subst j; simp [hdiag] at hpos, Or.inl ⟨hmem.1, hmem.2, hpos⟩⟩
      next => exact (lt_irrefl _ h).elim
    · rintro ⟨_, ⟨hi, hj, hij⟩ | ⟨hj, hi, hji⟩⟩
      · simpa [c, conduct, hi, hj] using mul_pos hij (hw' i)
      · rw [hs]; simpa [c, conduct, hi, hj] using mul_pos hji (hw' j)
  let l := mutateRates k s(x, y) s(r, s)
  let M := fun z => internalMatrix (l z) I
  let U := fun z => potential (l z) I b 1 (fun j => l z j b)
  have h0 : l (0, 0) = k := by funext i j; simp [l, mutateRates]
  have hm0 : (M (0, 0)).det ≠ 0 := by simpa only [M, h0] using hI
  have hl (i j : V) : Continuous (fun z => l z i j) := by
    unfold l mutateRates
    split_ifs <;> fun_prop
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    change Continuous fun z => if (i : V) = j then -(∑ m, l z i m) else l z j i
    split_ifs
    · exact (continuous_finsetSum _ fun m _ => hl i m).neg
    · exact hl j i
  have hinv : ContinuousAt (fun z => (M z)⁻¹) (0, 0) := by
    apply (continuousAt_matrix_inv _ _).comp hM.continuousAt
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hm0
  have hU (i) : ContinuousAt (fun z => U z i) (0, 0) := by
    by_cases hi : i ∈ I
    · simp only [U, potential, dite_eq_left hi, Matrix.vecMul_apply, dotProduct, Matrix.col]
      apply ContinuousAt.neg
      apply tendsto_finsetSum
      intro j _
      exact (hl j b).continuousAt.tendsto.mul
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv.tendsto j)) ⟨i, hi⟩)
    · simp only [U, potential, dite_eq_right hi]
      exact continuousAt_const
  obtain ⟨v, hv⟩ := exists_response hm hdiag hI hw' he
  obtain ⟨t, ht⟩ := exists_response hm hdiag hI hw' hf
  refine ⟨c, U, v, t, hs, hn, hg, ?_, hv, ht, hU, ?_⟩
  · change drive c a b (potential (l (0, 0)) I b 1 (fun j => l (0, 0) j b))
      (reducedRate (l (0, 0)) I a b)
    rw [h0]
    exact drive_potential hm hdiag hI hwa bal
  · filter_upwards [hM.matrix_det.continuousAt.tendsto.eventually_ne hm0] with z hz
    exact ⟨hz, perturbed_drive hm hdiag hwa bal he.ne hf.ne hne z hz⟩

omit [DecidableEq V] in
private lemma symmetric_energy (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) (u v : V → ℝ) :
    energy c u v = energy c v u := by
  have aux (f g : V → ℝ) : energy c f g =
      (∑ i, ∑ j, c i j * f i * g i) - ∑ i, ∑ j, c i j * f j * g i := by
    simp [energy, current, mul_sub, sub_mul, sum_sub_distrib, sum_mul]
  rw [aux, aux, sum_comm (f := fun i j => c i j * u j * v i)]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring

omit [DecidableEq V] in
private lemma pair_response {c : V → V → ℝ} {u v z : V → ℝ} {a b x y : V} {Y : ℝ}
    (hs : ∀ i j, c i j = c j i) (hu : drive c a b u Y) (hv : response c a b x y v)
    (ha : z a = 0) (hb : z b = 1) :
    energy c z v = (z x - z y) - (u x - u y) := by
  have h := hv.2.2 (fun i => z i - u i) (by simp [ha, hu.1]) (by simp [hb, hu.2.1])
  have hh : energy c v (fun i => z i - u i) = energy c v z - energy c v u := by
    simp [energy, mul_sub, sum_sub_distrib]
  rw [hh, symmetric_energy c hs v u, hu.2.2, hv.1, hv.2.1] at h
  rw [symmetric_energy c hs z v]
  linarith

omit [DecidableEq V] in
private lemma energy_combo (c : V → V → ℝ) (u v z : V → ℝ) (A B : ℝ) :
    energy c (fun i => A * u i + B * v i) z = A * energy c u z + B * energy c v z := by
  simp only [energy, current, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq V] in
private lemma energy_nn (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (u : V → ℝ) : 0 ≤ energy c u u := by
  have h : 2 * energy c u u = ∑ i, ∑ j, c i j * (u i - u j) ^ 2 := by
    simp only [two_mul, energy, current, sum_mul]
    conv => lhs; rhs; rw [sum_comm]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring
  have h' : 0 ≤ 2 * energy c u u := by
    rw [h]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg _)
  linarith

omit [DecidableEq V] in
private lemma rising_path (G : SimpleGraph V) (c : V → V → ℝ) (u : V → ℝ) (a b : V)
    (e : Sym2 V) (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (hg : ∀ i j, 0 < c i j → G.Adj i j ∧ s(i, j) ≠ e)
    (hz : ∀ i, i ≠ a → i ≠ b → current c u i = 0)
    (i j : V) (hij : 0 < c i j) (hu : u j < u i) :
    ∃ t, (t = a ∨ t = b) ∧ ∃ p : G.Walk i t,
      p.IsPath ∧ e ∉ p.edges ∧ ∀ l ∈ p.support, u i ≤ u l := by
  by_cases h : i = a ∨ i = b
  · exact ⟨i, h, .nil, .nil, by simp, by simp⟩
  obtain ⟨k, hk, hik⟩ : ∃ k, 0 < c i k ∧ u i < u k := by
    by_contra! h'
    have hp : 0 < current c u i := by
      apply sum_pos' _ ⟨j, mem_univ _, mul_pos hij (sub_pos.mpr hu)⟩
      intro k _
      rcases (hn i k).eq_or_lt with he | he
      · rw [← he, zero_mul]
      · exact mul_nonneg he.le (sub_nonneg.mpr (h' k he))
    exact hp.ne' (hz i (mt Or.inl h) (mt Or.inr h))
  have hki : 0 < c k i := by rwa [hs k i]
  obtain ⟨t, ht, p, hp, he, ht'⟩ := rising_path G c u a b e hs hn hg hz k i hki hik
  have hi : i ∉ p.support := fun hmem => hik.not_ge (ht' i hmem)
  refine ⟨t, ht, .cons (hg i k hk).1 p, hp.cons hi, ?_, ?_⟩
  · simp [he, (hg i k hk).2.symm]
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact le_rfl
    · exact hik.le.trans (ht' l hl)
termination_by (univ.filter fun k => u i < u k).card
decreasing_by
  apply card_lt_card
  have sub : (univ.filter fun l => u k < u l) ⊆ univ.filter fun l => u i < u l := by
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, hik.trans (mem_filter.mp hl).2⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨k, by simp [hik], by simp⟩

omit [DecidableEq V] in
private lemma active_path (G : SimpleGraph V) (c : V → V → ℝ) (u : V → ℝ) (a b : V)
    (e : Sym2 V) (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (hg : ∀ i j, 0 < c i j → G.Adj i j ∧ s(i, j) ≠ e)
    (hz : ∀ i, i ≠ a → i ≠ b → current c u i = 0)
    (i j : V) (hij : 0 < c i j) (hu : u j < u i) :
    ∃ p : G.Walk a b, p.IsPath ∧ s(i, j) ∈ p.edges ∧ e ∉ p.edges := by
  obtain ⟨t, ht, p, hp, hpe, hp'⟩ := rising_path G c u a b e hs hn hg hz i j hij hu
  have hz' (l) (ha : l ≠ a) (hb : l ≠ b) : current c (fun m => -u m) l = 0 := by
    rw [← neg_zero, ← hz l ha hb]
    simp only [current, ← sum_neg_distrib, ← mul_neg, neg_sub_neg, neg_sub]
  obtain ⟨t', ht', q, hq, hqe, hq'⟩ := rising_path G c (fun m => -u m) a b e hs hn hg hz'
    j i (by rwa [hs j i]) (neg_lt_neg hu)
  have disj (l) (hl : l ∈ p.support) (hl' : l ∈ q.support) : False :=
    hu.not_ge ((hp' l hl).trans (neg_le_neg_iff.mp (hq' l hl')))
  have hne : t ≠ t' := by
    rintro rfl
    exact disj _ p.end_mem_support q.end_mem_support
  let w := p.reverse.append (.cons (hg i j hij).1 q)
  have hw : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hp.reverse.support_nodup, hq.support_nodup, ?_⟩
    intro l hl m hm h
    subst m
    exact disj l (by simpa using hl) hm
  have hw' : s(i, j) ∈ w.edges ∧ e ∉ w.edges := by simp [w, hpe, hqe, (hg i j hij).2.symm]
  rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
  · contradiction
  · exact ⟨w, hw, hw'⟩
  · exact ⟨w.reverse, hw.reverse, by simpa using hw'⟩
  · contradiction

open SimpleGraph

private def lane (G : SimpleGraph V) (P : V → Prop) (i j : V) : Prop :=
  ∃ p : G.Walk i j, ∀ l ∈ p.support, P l

omit [Fintype V] [DecidableEq V] in
private lemma lane_start {G : SimpleGraph V} {P : V → Prop} {i j : V} (h : lane G P i j) : P i := by
  obtain ⟨p, hp⟩ := h
  exact hp _ p.start_mem_support

omit [Fintype V] [DecidableEq V] in
private lemma lane_cons {G : SimpleGraph V} {P : V → Prop} {i j k : V} (h : lane G P i j)
    (ha : G.Adj k i) (hk : P k) : lane G P k j := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.cons ha p, fun l hl => ?_⟩
  exact (List.mem_cons.mp hl).elim (fun he => he.symm ▸ hk) (hp l)

omit [DecidableEq V] in
private lemma energy_cross (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) (f g : V → ℝ) :
    2 * energy c f g = ∑ i, ∑ j, c i j * (f i - f j) * (g i - g j) := by
  simp only [two_mul, energy, current, sum_mul]
  conv => lhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring

omit [DecidableEq V] in
-- At each level, at least one of the two strict level sets connects its port to the
-- corresponding end of the first edge. Otherwise, keep w - t only on the two port
-- components. Its energy would be strictly below that of the unit-voltage drive.
private lemma level_cover (G : SimpleGraph V) (c : V → V → ℝ) (a b x y : V)
    (u w : V → ℝ) (Y A D : ℝ) (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (hu : drive c a b u Y)
    (ha : w a = 0) (hb : w b = 1) (hA : A < Y) (hD : 0 < D)
    (hw : ∀ z : V → ℝ, energy c w z = A * (z b - z a) + D * (z x - z y))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lane G (fun i => t < w i) x b ∨ lane G (fun i => w i < t) y a := by
  classical
  by_contra! h
  let S := fun i => lane G (fun j => t < w j) i b ∨ lane G (fun j => w j < t) i a
  let g := fun i => if S i then w i - t else 0
  have hga : g a = -t := by
    rcases ht.1.eq_or_lt with he | he
    · simp [g, ha, ← he]
    · have hsa : S a := Or.inr ⟨.nil, by simpa [ha] using he⟩
      simp [g, hsa, ha]
  have hgb : g b = 1 - t := by
    rcases ht.2.eq_or_lt with he | he
    · simp [g, hb, he]
    · have hsb : S b := Or.inl ⟨.nil, by simpa [hb] using he⟩
      simp [g, hsb, hb]
  have hx : g x ≤ 0 := by
    unfold g
    split
    next h' => exact sub_nonpos.mpr (lane_start (h'.resolve_left h.1)).le
    next => exact le_rfl
  have hy : 0 ≤ g y := by
    unfold g
    split
    next h' => exact sub_nonneg.mpr (lane_start (h'.resolve_right h.2)).le
    next => exact le_rfl
  have edge (i j) (hij : G.Adj i j) (hi : S i) (hj : ¬ S j) : (w i - t) * (w j - t) ≤ 0 := by
    rcases hi with hi | hi
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (lane_start hi).le)
        (sub_nonpos.mpr (not_lt.mp fun h' => hj (.inl (lane_cons hi hij.symm h'))))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (lane_start hi).le)
        (sub_nonneg.mpr (not_lt.mp fun h' => hj (.inr (lane_cons hi hij.symm h'))))
  have hle : 2 * energy c g g ≤ 2 * energy c w g := by
    rw [energy_cross c hs, energy_cross c hs]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases (hn i j).eq_or_lt with h0 | hij
    · simp [← h0]
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hij.le
    dsimp only [g]
    split_ifs with hi hj hj'
    · exact le_of_eq (by ring)
    · linarith only [edge i j ((hg i j).mp hij) hi hj]
    · linarith only [edge j i ((hg i j).mp hij).symm hj' hi]
    · simp
  have hlow := energy_nn c hs hn (fun i => 1 * g i + (-1) * u i)
  rw [energy_combo, symmetric_energy c hs g _, energy_combo, hu.2.2, hu.2.2,
    hga, hgb, hu.1, hu.2.1] at hlow
  rw [hw, hga, hgb] at hle
  linarith only [hA, hle, hlow, mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.mpr (hx.trans hy))]

omit [Fintype V] [DecidableEq V] in
private lemma level_paths [Finite V] (G : SimpleGraph V) (w : V → ℝ) (a b x y : V)
    (ha : w a = 0) (hb : w b = 1)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      lane G (fun i => t < w i) x b ∨ lane G (fun i => w i < t) y a) :
    ∃ (t : ℝ) (p : G.Walk x b) (q : G.Walk y a), p.IsPath ∧ q.IsPath ∧
      (∀ i ∈ p.support, t < w i) ∧ (∀ i ∈ q.support, w i < t) := by
  classical
  let U := {t : ℝ | lane G (fun i => t < w i) x b}
  let L := {t : ℝ | lane G (fun i => w i < t) y a}
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨p, hp⟩
    have H : ∀ᶠ d in 𝓝 t, ∀ i : V, i ∈ p.support → d < w i := by
      rw [eventually_all]
      intro i
      by_cases hi : i ∈ p.support
      · exact (gt_mem_nhds (hp i hi) : ∀ᶠ d in 𝓝 t, d < w i).mono fun _ h' _ => h'
      · simp [hi]
    exact H.mono fun _ h' => ⟨p, h'⟩
  have lo : IsOpen L := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨p, hp⟩
    have H : ∀ᶠ d in 𝓝 t, ∀ i : V, i ∈ p.support → w i < d := by
      rw [eventually_all]
      intro i
      by_cases hi : i ∈ p.support
      · exact (lt_mem_nhds (hp i hi) : ∀ᶠ d in 𝓝 t, w i < d).mono fun _ h' _ => h'
      · simp [hi]
    exact H.mono fun _ h' => ⟨p, h'⟩
  have h0 := Set.left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have h1 := Set.right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have hu : (0 : ℝ) ∈ U := (h 0 h0).resolve_right (by
    rintro ⟨p, hp⟩; exact (lt_irrefl _) (ha ▸ hp _ p.end_mem_support))
  have hl : (1 : ℝ) ∈ L := (h 1 h1).resolve_left (by
    rintro ⟨p, hp⟩; exact (lt_irrefl _) (hb ▸ hp _ p.end_mem_support))
  obtain ⟨t, _, ⟨p, hp⟩, q, hq⟩ := isPreconnected_Icc U L ho lo (fun t ht => h t ht)
    ⟨0, h0, hu⟩ ⟨1, h1, hl⟩
  exact ⟨t, p.bypass, q.bypass, p.bypass_isPath, q.bypass_isPath,
    fun i hi => hp i (p.support_bypass_subset_support hi),
    fun i hi => hq i (q.support_bypass_subset_support hi)⟩

private def dip (r s i : V) : ℝ := (if i = r then 1 else 0) - (if i = s then 1 else 0)

-- Solve a dipole problem with additional grounded vertices. Isolated vertices get
-- identity rows too, so there is no nullspace coming from outside the module.
private lemma grounded (G : SimpleGraph V) (c : V → V → ℝ) (r s : V) (D : V → Prop)
    (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (hf : G.Adj r s)
    (reach : ∀ i j, G.Adj i j → ∃ l, D l ∧ Nonempty (G.Walk i l)) :
    ∃ m : V → ℝ, (∀ i, D i → m i = 0) ∧ ∀ i, ¬ D i → current c m i = dip r s i := by
  classical
  let B := fun i => D i ∨ ¬ ∃ j, G.Adj i j
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun m i => if B i then m i else current c m i
      map_add' := by
        intro m n
        funext i
        simp only [Pi.add_apply]
        split
        · rfl
        · simp only [current, Pi.add_apply, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
      map_smul' := by
        intro d m
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split
        · rfl
        · simp only [current, Pi.smul_apply, smul_eq_mul, mul_sum]
          exact sum_congr rfl fun j _ => by ring }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro m hm
    have hb (i) (hi : B i) : m i = 0 := by simpa [L, hi] using congrFun hm i
    have he : energy c m m = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : B i
      · rw [hb i hi, mul_zero]
      · have hz : current c m i = 0 := by simpa [L, hi] using congrFun hm i
        rw [hz, zero_mul]
    have he' := (energy_cross c hs m m).symm.trans (by rw [he, mul_zero] : 2 * energy c m m = 0)
    have hnn (i j : V) : 0 ≤ c i j * (m i - m j) * (m i - m j) := by
      rw [mul_assoc]
      exact mul_nonneg (hn i j) (mul_self_nonneg _)
    have heq (i j) (hij : G.Adj i j) : m i = m j := by
      have row := (sum_eq_zero_iff_of_nonneg (fun l _ => sum_nonneg (fun k _ => hnn l k))).mp
        he' i (mem_univ _)
      have cell := (sum_eq_zero_iff_of_nonneg (fun k _ => hnn i k)).mp row j (mem_univ _)
      simpa [((hg i j).mpr hij).ne', sub_eq_zero] using cell
    have hw {i l} (p : G.Walk i l) : m i = m l := by
      induction p with
      | nil => rfl
      | cons ha _ ih => exact (heq _ _ ha).trans ih
    funext i
    by_cases hi : ∃ j, G.Adj i j
    · obtain ⟨j, hij⟩ := hi
      obtain ⟨l, hl, ⟨p⟩⟩ := reach i j hij
      exact (hw p).trans (hb l (.inl hl))
    · exact hb i (.inr hi)
  obtain ⟨m, hm⟩ := LinearMap.surjective_of_injective inj (fun i => if B i then 0 else dip r s i)
  refine ⟨m, fun i hi => ?_, fun i hi => ?_⟩
  · simpa [L, show B i from Or.inl hi] using congrFun hm i
  · by_cases h : B i
    · have hi' := h.resolve_left hi
      have hi0 (j) : c i j = 0 := le_antisymm
        (not_lt.mp fun hj => hi' ⟨j, (hg i j).mp hj⟩) (hn i j)
      have hir : i ≠ r := by rintro rfl; exact hi' ⟨s, hf⟩
      have his : i ≠ s := by rintro rfl; exact hi' ⟨r, hf.symm⟩
      simp [dip, hir, his, current, hi0]
    · simpa [L, h] using congrFun hm i

omit [DecidableEq V] in
private lemma bigger (G : SimpleGraph V) (c : V → V → ℝ) (m : V → ℝ)
    (hn : ∀ i j, 0 ≤ c i j) (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (i : V)
    (h : current c m i < 0 ∨ current c m i ≤ 0 ∧ ∃ j, G.Adj i j ∧ m j < m i) :
    ∃ j, G.Adj i j ∧ m i < m j := by
  by_contra! hf
  have hnn (j : V) : 0 ≤ c i j * (m i - m j) := by
    rcases (hn i j).eq_or_lt with he | he
    · simp [← he]
    · exact mul_nonneg he.le (sub_nonneg.mpr (hf j ((hg i j).mp he)))
  rcases h with h | ⟨h, j, hj, hj'⟩
  · exact h.not_ge (sum_nonneg fun j _ => hnn j)
  · exact h.not_gt (sum_pos' (fun j _ => hnn j)
      ⟨j, mem_univ _, mul_pos ((hg i j).mpr hj) (sub_pos.mpr hj')⟩)

omit [DecidableEq V] in
private lemma climb (G : SimpleGraph V) (c : V → V → ℝ) (m : V → ℝ)
    (hn : ∀ i j, 0 ≤ c i j) (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (r : V)
    (h : ∀ i, 0 < m i → i ≠ r → current c m i ≤ 0)
    (i j : V) (hi : 0 < m i) (hj : m j < m i) (ha : G.Adj i j) :
    lane G (fun l => 0 < m l) i r := by
  by_cases e : i = r
  · subst i; exact ⟨.nil, by simpa using hi⟩
  obtain ⟨k, hk, hik⟩ := bigger G c m hn hg i (.inr ⟨h i hi e, j, ha, hj⟩)
  exact lane_cons (climb G c m hn hg r h k i (hi.trans hik) hik hk.symm) hk hi
termination_by (univ.filter fun k => m i < m k).card
decreasing_by
  apply card_lt_card
  have sub : (univ.filter fun l => m k < m l) ⊆ univ.filter fun l => m i < m l := by
    intro l hl
    exact mem_filter.mpr ⟨mem_univ _, hik.trans (mem_filter.mp hl).2⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨k, by simp [hik], by simp⟩

private lemma terminal (G : SimpleGraph V) (c : V → V → ℝ) (m : V → ℝ)
    (hn : ∀ i j, 0 ≤ c i j) (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (r s : V)
    (h : ∀ i, m i ≠ 0 → current c m i = dip r s i)
    (i : V) (hi : m i = 0) (hd : 0 < dip r s i - current c m i) :
    lane G (fun l => l = i ∨ 0 < m l) i r := by
  by_cases e : i = r
  · subst i; exact ⟨.nil, by simp⟩
  have h' (l) (hl : l ≠ r) : dip r s l ≤ 0 := by
    simp only [dip, ite_eq_right hl]; split <;> norm_num
  obtain ⟨j, hj, hj'⟩ := bigger G c m hn hg i (Or.inl (by linarith [h' i e]))
  obtain ⟨p, hp⟩ := climb G c m hn hg r
    (fun l hl hl' => by rw [h l hl.ne']; exact h' l hl') j i (hi ▸ hj') hj' hj.symm
  refine ⟨.cons hj p, fun l hl => ?_⟩
  exact (List.mem_cons.mp hl).imp_right (hp l)

private def ordered {G : SimpleGraph V} {x b : V} (p : G.Walk x b) (i j : V) : Prop :=
  ∃ (l : G.Walk x i) (r : G.Walk b j), l.support ⊆ p.support ∧ r.support ⊆ p.support ∧
    ∀ z ∈ l.support, z ∉ r.support

omit [Fintype V] [DecidableEq V] in
private lemma choose_order {G : SimpleGraph V} {x b i j : V} {p : G.Walk x b} (hp : p.IsPath)
    (hi : i ∈ p.support) (hj : j ∈ p.support) (hne : i ≠ j) : ordered p i j ∨ ordered p j i := by
  classical
  let l := p.takeUntil j hj
  let r := p.dropUntil j hj
  have hpath : (l.append r).IsPath := by simpa [l, r] using hp
  have hl : l.support ⊆ p.support := p.support_takeUntil_subset_support hj
  have hr : r.support ⊆ p.support := p.support_dropUntil_subset_support hj
  have hsplit : i ∈ l.support ∨ i ∈ r.support := by
    rw [← Walk.mem_support_append_iff]
    simpa [l, r] using hi
  rcases hsplit with h | h
  · left
    refine ⟨l.takeUntil i h, r.reverse, fun _ hz => hl (l.support_takeUntil_subset_support h hz),
      by simpa using hr, ?_⟩
    intro z hz hz'
    have hzj : z ≠ j := by
      rintro rfl
      exact Walk.endpoint_notMem_support_takeUntil (hp.takeUntil hj) h hne.symm hz
    exact hpath.ne_of_mem_support_of_append hzj (l.support_takeUntil_subset_support h hz)
      (by simpa using hz' : z ∈ r.support) rfl
  · right
    have h' : i ∈ r.reverse.support := by simpa using h
    have hr' : r.reverse.support ⊆ p.support := by simpa using hr
    refine ⟨l, r.reverse.takeUntil i h', hl,
      fun _ hz => hr' (r.reverse.support_takeUntil_subset_support h' hz), ?_⟩
    intro z hz hz'
    have hzj : z ≠ j := by
      rintro rfl
      exact Walk.endpoint_notMem_support_takeUntil (hp.dropUntil hj).reverse h' hne.symm hz'
    exact hpath.ne_of_mem_support_of_append hzj hz
      (by simpa using r.reverse.support_takeUntil_subset_support h' hz' : z ∈ r.support) rfl

omit [Fintype V] [DecidableEq V] in
private lemma bridge {G : SimpleGraph V} {x b i j r s : V} {p : G.Walk x b}
    (ho : ordered p i j) (m : V → ℝ) (hm : ∀ z ∈ p.support, m z = 0)
    (hi : lane G (fun l => l = i ∨ 0 < m l) i r)
    (hj : lane G (fun l => l = j ∨ m l < 0) j s) (hf : G.Adj r s) :
    ∃ l : G.Walk x b, l.IsPath ∧ s(r, s) ∈ l.edges ∧ ∀ z ∈ l.support, m z = 0 → z ∈ p.support := by
  classical
  obtain ⟨a, d, ha, hd, hdis⟩ := ho
  obtain ⟨u, hu⟩ := hi
  obtain ⟨v, hv⟩ := hj
  let A := (a.append u).bypass
  let B := (d.append v).bypass
  have hA (z) (hz : z ∈ A.support) : z ∈ a.support ∨ 0 < m z := by
    rcases (Walk.mem_support_append_iff a u).mp ((a.append u).support_bypass_subset_support hz)
      with h | h
    · exact .inl h
    · exact (hu z h).imp_left fun (e : z = i) => e.symm ▸ a.end_mem_support
  have hB (z) (hz : z ∈ B.reverse.support) : z ∈ d.support ∨ m z < 0 := by
    have ht : z ∈ B.support := by simpa using hz
    rcases (Walk.mem_support_append_iff d v).mp ((d.append v).support_bypass_subset_support ht)
      with h | h
    · exact .inl h
    · exact (hv z h).imp_left fun (e : z = j) => e.symm ▸ d.end_mem_support
  refine ⟨A.append (.cons hf B.reverse), ?_, by simp, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨(a.append u).bypass_isPath.support_nodup,
      (d.append v).bypass_isPath.reverse.support_nodup, ?_⟩
    rintro z hz _ ht rfl
    rcases hA z hz with h | h <;> rcases hB z ht with h' | h'
    · exact hdis z h h'
    · exact h'.ne (hm z (ha h))
    · exact h.ne' (hm z (hd h'))
    · exact h.not_ge h'.le
  · intro z hz he
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hz
    rcases hz with h | h
    · exact ha ((hA z h).resolve_right he.not_gt)
    · exact hd ((hB z h).resolve_right he.not_lt)

omit [Fintype V] [DecidableEq V] in
private lemma detour {G : SimpleGraph V} {x b i j r s : V} {p : G.Walk x b}
    (hp : p.IsPath) (m : V → ℝ) (hm : ∀ z ∈ p.support, m z = 0)
    (hi : i ∈ p.support) (hj : j ∈ p.support) (hne : i ≠ j)
    (hr : lane G (fun l => l = i ∨ 0 < m l) i r)
    (hs : lane G (fun l => l = j ∨ m l < 0) j s) (hf : G.Adj r s) :
    ∃ l : G.Walk x b, l.IsPath ∧ s(r, s) ∈ l.edges ∧ ∀ z ∈ l.support, m z = 0 → z ∈ p.support := by
  rcases choose_order hp hi hj hne with h | h
  · exact bridge h m hm hr hs hf
  · have hm' (z) (hz : z ∈ p.support) : -m z = 0 := by simp [hm z hz]
    rw [Sym2.eq_swap (a := r) (b := s)]
    simpa using bridge h (fun i => -m i) hm' (by simpa using hs) (by simpa using hr) hf.symm

omit [Fintype V] [DecidableEq V] in
private lemma serial_of_detour {G : SimpleGraph V} {a b x y r s : V}
    {p : G.Walk x b} {q : G.Walk y a} {m : V → ℝ} (he : G.Adj x y)
    (hq : q.IsPath) (hm : ∀ z ∈ q.support, m z = 0) (hd : ∀ z ∈ p.support, z ∉ q.support)
    (h : ∃ l : G.Walk x b, l.IsPath ∧ s(r, s) ∈ l.edges ∧
      ∀ z ∈ l.support, m z = 0 → z ∈ p.support) :
    IsSerial G a b s(x, y) s(r, s) := by
  obtain ⟨l, hl, hf, ht⟩ := h
  refine ⟨q.reverse.append (.cons he.symm l), ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hq.reverse.support_nodup, hl.support_nodup, ?_⟩
    rintro z hz _ hz' rfl
    have hzq : z ∈ q.support := by simpa using hz
    exact hd z (ht z hz' (hm z hzq)) hzq
  · simp [Sym2.eq_swap (a := x) (b := y)]
  · simp [hf]

-- Opposite residual signs on one path would give a detour via the second edge. Its
-- two arms have opposite strict signs off the ground, so they cannot intersect.
private lemma no_opposites {G : SimpleGraph V} {a b x y r s : V}
    {p : G.Walk x b} {q : G.Walk y a} {c : V → V → ℝ} {m : V → ℝ}
    (he : G.Adj x y) (hf : G.Adj r s) (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ z ∈ p.support, z ∉ q.support) (hns : ¬ IsSerial G a b s(x, y) s(r, s))
    (hn : ∀ i j, 0 ≤ c i j) (hg : ∀ i j, 0 < c i j ↔ G.Adj i j)
    (hm : ∀ i, i ∈ p.support ∨ i ∈ q.support → m i = 0)
    (hc : ∀ i, ¬ (i ∈ p.support ∨ i ∈ q.support) → current c m i = dip r s i)
    (i j : V) (hi : 0 < dip r s i - current c m i) (hj : dip r s j - current c m j < 0) :
    ¬ (i ∈ p.support ∧ j ∈ p.support) ∧ ¬ (i ∈ q.support ∧ j ∈ q.support) := by
  have hc' (l) (hl : m l ≠ 0) : current c m l = dip r s l := hc l (mt (hm l) hl)
  have hi' : i ∈ p.support ∨ i ∈ q.support := by
    by_contra h
    rw [hc i h, sub_self] at hi
    exact lt_irrefl _ hi
  have hj' : j ∈ p.support ∨ j ∈ q.support := by
    by_contra h
    rw [hc j h, sub_self] at hj
    exact lt_irrefl _ hj
  have hne : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  have hneg (l) : current c (fun k => -m k) l = -current c m l := by
    simp only [current, ← sum_neg_distrib, ← mul_neg, neg_sub_neg, neg_sub]
  have hr := terminal G c m hn hg r s hc' i (hm i hi') hi
  have hrev (l) (hl : -m l ≠ 0) : current c (fun k => -m k) l = dip s r l := by
    rw [hneg, hc' l (by simpa using hl), dip, dip, neg_sub]
  have hs : lane G (fun l => l = j ∨ m l < 0) j s := by
    simpa using terminal G c (fun k => -m k) hn hg s r hrev j (by simp [hm j hj'])
      (by rw [hneg]; unfold dip at hj ⊢; linarith only [hj])
  have hm₁ (z) (hz : z ∈ p.support) := hm z (.inl hz)
  have hm₂ (z) (hz : z ∈ q.support) := hm z (.inr hz)
  constructor
  · rintro ⟨hi₁, hj₁⟩
    exact hns (serial_of_detour he hq hm₂ hd (detour hp m hm₁ hi₁ hj₁ hne hr hs hf))
  · rintro ⟨hi₂, hj₂⟩
    obtain ⟨l, hl, he', hf'⟩ := serial_of_detour he.symm hp hm₁ (fun z hz hz' => hd z hz' hz)
      (detour hq m hm₂ hi₂ hj₂ hne hr hs hf)
    exact hns ⟨l.reverse, hl.reverse, by simpa [Sym2.eq_swap (a := x) (b := y)] using he',
      by simpa using hf'⟩

omit [DecidableEq V] in
private lemma residual_zero (d z : V → ℝ) (hd : ∑ i, d i = 0) (hz : ∑ i, d i * z i = 0)
    (h : ∀ i j, 0 < d i → d j < 0 → (0 < z i ∧ z j < 0) ∨ (z i < 0 ∧ 0 < z j)) :
    ∀ i, d i = 0 := by
  by_cases hp : ∃ i, 0 < d i
  case neg =>
    push Not at hp
    exact fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => hp j)).mp hd i (mem_univ _)
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ : ∃ j, d j < 0 := by
    by_contra! hn
    exact (sum_pos' (fun k _ => hn k) ⟨i, mem_univ _, hi⟩).ne' hd
  rcases h i j hi hj with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
  · have hnn (l) : 0 ≤ d l * z l := by
      rcases lt_trichotomy (d l) 0 with hl | hl | hl
      · exact mul_nonneg_of_nonpos_of_nonpos hl.le
          (((h i l hi hl).resolve_right fun e => hi'.not_ge e.1.le).2.le)
      · simp [hl]
      · exact mul_nonneg hl.le (((h l j hl hj).resolve_right fun e => hj'.not_ge e.2.le).1.le)
    exact ((sum_pos' (fun l _ => hnn l) ⟨i, mem_univ _, mul_pos hi hi'⟩).ne' hz).elim
  · have hnn (l) : d l * z l ≤ 0 := by
      rcases lt_trichotomy (d l) 0 with hl | hl | hl
      · exact mul_nonpos_of_nonpos_of_nonneg hl.le
          (((h i l hi hl).resolve_left fun e => hi'.not_ge e.1.le).2.le)
      · simp [hl]
      · exact mul_nonpos_of_nonneg_of_nonpos hl.le
          (((h l j hl hj).resolve_left fun e => hj'.not_ge e.2.le).1.le)
    have he := (sum_eq_zero_iff_of_nonpos (fun l _ => hnn l)).mp hz i (mem_univ _)
    exact ((mul_neg_of_pos_of_neg hi hi').ne he).elim

-- Ground the two disjoint paths. The residual sums to zero, as does its moment
-- against w. Since each path has a single residual sign and a strict level separates
-- the paths, the residual vanishes. Its moment against u then vanishes as well.
omit [DecidableEq V] in
private lemma separation (G : SimpleGraph V) (c : V → V → ℝ) (a b x y r s : V)
    (u w : V → ℝ) (Y A D : ℝ) (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (hu : drive c a b u Y)
    (ha : w a = 0) (hb : w b = 1) (hA : A < Y) (hD : 0 < D)
    (hw : ∀ z : V → ℝ, energy c w z = A * (z b - z a) + D * (z x - z y))
    (he : G.Adj x y) (hf : G.Adj r s) (hns : ¬ IsSerial G a b s(x, y) s(r, s))
    (reach : ∀ i j, G.Adj i j → i = a ∨ i = b ∨ ∃ p : G.Walk a b, i ∈ p.support)
    (heq : w r = w s) : u r = u s := by
  classical
  obtain ⟨t, p, q, hp, hq, high, low⟩ := level_paths G w a b x y ha hb
    (level_cover G c a b x y u w Y A D hs hn hg hu ha hb hA hD hw)
  let B := fun i => i ∈ p.support ∨ i ∈ q.support
  have hba : B a := .inr q.end_mem_support
  have hbb : B b := .inl p.end_mem_support
  have hreach (i j) (hij : G.Adj i j) : ∃ l, B l ∧ Nonempty (G.Walk i l) := by
    rcases reach i j hij with rfl | rfl | ⟨l, hl⟩
    · exact ⟨_, hba, ⟨.nil⟩⟩
    · exact ⟨_, hbb, ⟨.nil⟩⟩
    · exact ⟨_, hbb, ⟨l.dropUntil i hl⟩⟩
  obtain ⟨m, hm, hc⟩ := grounded G c r s B hs hn hg hf hreach
  let d := fun i => dip r s i - current c m i
  have hsum (z : V → ℝ) : ∑ i, d i * z i = z r - z s - energy c m z := by
    simp [d, dip, sub_mul, sum_sub_distrib, energy, ite_mul]
  have hd : ∑ i, d i = 0 := by simpa [total_current c hs m] using hsum (fun _ => 1)
  have hw' : ∑ i, d i * (w i - t) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, hsum w, symmetric_energy c hs m w, hw,
      hm a hba, hm b hbb, hm x (.inl p.start_mem_support), hm y (.inr q.start_mem_support), heq]
    ring
  have disj (z) (hz : z ∈ p.support) (hz' : z ∈ q.support) : False :=
    (high z hz).not_ge (low z hz').le
  have mem (i) (hi : d i ≠ 0) : B i := by
    by_contra h
    exact hi (sub_eq_zero.mpr (hc i h).symm)
  have hz : ∀ i, d i = 0 := by
    apply residual_zero d (fun i => w i - t) hd hw'
    intro i j hi hj
    have hn' := no_opposites he hf hp hq disj hns hn hg hm hc i j hi hj
    rcases mem i hi.ne' with h | h
    · have h' := (mem j hj.ne).resolve_left fun h' => hn'.1 ⟨h, h'⟩
      exact .inl ⟨sub_pos.mpr (high i h), sub_neg.mpr (low j h')⟩
    · have h' := (mem j hj.ne).resolve_right fun h' => hn'.2 ⟨h, h'⟩
      exact .inr ⟨sub_neg.mpr (low i h), sub_pos.mpr (high j h')⟩
  have he' := hsum u
  rw [symmetric_energy c hs, hu.2.2, hm a hba, hm b hbb] at he'
  simpa [hz, sub_eq_zero, eq_comm] using he'

-- If the sign is wrong, add a multiple of the dipole response to cancel the second
-- drop while reducing the current at the ports. Separation rules this out.
omit [DecidableEq V] in
private lemma parallel_sign (G : SimpleGraph V) (c : V → V → ℝ) (a b x y r s : V)
    (u v : V → ℝ) (Y : ℝ) (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (hu : drive c a b u Y) (hv : response c a b x y v)
    (he : G.Adj x y) (hf : G.Adj r s)
    (reach : ∀ i j, G.Adj i j → i = a ∨ i = b ∨ ∃ p : G.Walk a b, i ∈ p.support)
    (hp : IsStrictlyParallel G a b s(x, y) s(r, s)) :
    0 ≤ (v r - v s) * ((u x - u y) * (u r - u s)) := by
  by_contra! h
  have hq : u r ≠ u s := by intro e; simp [e] at h
  have ht : v r - v s ≠ 0 := by intro e; simp [e] at h
  let D := -(u r - u s) / (v r - v s)
  have hpD : 0 < D * (u x - u y) := by
    unfold D
    rw [div_mul_eq_mul_div, ← mul_div_mul_right _ _ ht]
    apply div_pos _ (mul_self_pos.mpr ht)
    linarith only [h]
  let w := fun i => 1 * u i + D * v i
  have ha : w a = 0 := by simp [w, hu.1, hv.1]
  have hb : w b = 1 := by simp [w, hu.2.1, hv.2.1]
  have heq : w r = w s := by
    have hD : D * (v r - v s) = -(u r - u s) := div_mul_cancel₀ _ ht
    dsimp only [w]
    linarith only [hD]
  let A := Y - D * (u x - u y)
  have hA : A < Y := sub_lt_self _ hpD
  have hw (z : V → ℝ) : energy c w z = A * (z b - z a) + D * (z x - z y) := by
    let g := fun i => z i - z a - u i * (z b - z a)
    have hz := hv.2.2 g (by simp [g, hu.1]) (by simp [g, hu.2.1])
    have h0 : ∑ i, current c v i = 0 := by simpa [energy] using total_current c hs v
    have hvu : energy c v u = 0 := by rw [symmetric_energy c hs, hu.2.2, hv.1, hv.2.1]; ring
    have hg' : energy c v g = energy c v z - (∑ i, current c v i) * z a -
        energy c v u * (z b - z a) := by
      simp only [energy, g, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
    rw [hg', h0, hvu] at hz
    rw [energy_combo, hu.2.2]
    dsimp only [A, g] at hz ⊢
    linear_combination D * hz
  apply hq
  rcases lt_trichotomy D 0 with hD | hD | hD
  · apply separation G c a b y x r s u w Y A (-D) hs hn hg hu ha hb hA (neg_pos.mpr hD)
      _ he.symm hf _ reach heq
    · intro z; rw [hw]; ring
    · rw [Sym2.eq_swap (a := y) (b := x)]; exact hp.2
  · simp [hD] at hpD
  · exact separation G c a b x y r s u w Y A D hs hn hg hu ha hb hA hD hw he hf hp.2 reach heq

-- Delete the first edge. A nonzero drop on the second would force a simple port path
-- avoiding the deleted edge. The resulting zero drop gives the numerator exactly.
omit [DecidableEq V] in
private lemma serial_sign (G : SimpleGraph V) (c : V → V → ℝ) (a b x y r s : V)
    (u v : V → ℝ) (Y : ℝ) (hs : ∀ i j, c i j = c j i) (hn : ∀ i j, 0 ≤ c i j)
    (hg : ∀ i j, 0 < c i j ↔ G.Adj i j) (hu : drive c a b u Y) (hv : response c a b x y v)
    (he : G.Adj x y) (hf : G.Adj r s) (hne : s(x, y) ≠ s(r, s))
    (hp : u x - u y ≠ 0) (hq : u r - u s ≠ 0) (hY : 0 < Y)
    (h : ¬ ∃ p : G.Walk a b, p.IsPath ∧ s(r, s) ∈ p.edges ∧ s(x, y) ∉ p.edges) :
    1 ≤ -(Y * (v r - v s)) / ((u x - u y) * (u r - u s)) := by
  classical
  let C := scaleEdge c s(x, y) (-1)
  have hC : ∀ i j, C i j = C j i := scale_symm hs _ _
  have hCn (i j) : 0 ≤ C i j := by
    unfold C scaleEdge
    split <;> simp [hn]
  have hCg (i j) (hij : 0 < C i j) : G.Adj i j ∧ s(i, j) ≠ s(x, y) := by
    unfold C scaleEdge at hij
    split at hij
    next => simp at hij
    next h' => exact ⟨(hg i j).mp (by simpa using hij), h'⟩
  have hrs : 0 < C r s := by simpa [C, scaleEdge, hne.symm] using (hg r s).mpr hf
  let p := u x - u y
  let q := u r - u s
  let d := c x y
  let R := v x - v y
  have hd : 0 < d := (hg x y).mpr he
  have hR : 0 ≤ R := by
    rw [show R = energy c v v from (hv.2.2 v hv.1 hv.2.1).symm]
    exact energy_nn c hs hn v
  -- The energy of the linear combination with drop p² + YR stays nonnegative after deletion.
  have hbound : d * p ^ 2 ≤ Y * (1 - d * R) := by
    let z := fun i => p * u i + Y * v i
    have hz : 0 ≤ energy C z z := energy_nn C hC hCn z
    rw [scale_energy hs he.ne, energy_combo, hu.2.2, symmetric_energy c hs v z,
      energy_combo, hu.2.2, hv.2.2 v hv.1 hv.2.1] at hz
    have hx : 0 < p ^ 2 + Y * R := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp)
      (mul_nonneg hY.le hR)
    apply le_of_mul_le_mul_right _ hx
    dsimp only [z] at hz
    rw [hu.1, hu.2.1, hv.1, hv.2.1] at hz
    dsimp only [p, d, R] at hz ⊢
    linarith only [hz]
  let U := fun i => (1 - d * R) * u i + d * p * v i
  have hzero (z : V → ℝ) (ha : z a = 0) (hb : z b = 0) : energy C U z = 0 := by
    rw [scale_energy hs he.ne, energy_combo, hu.2.2, hv.2.2 z ha hb, ha, hb]
    dsimp only [U, p, d, R]
    ring
  have hz (i) (ha : i ≠ a) (hb : i ≠ b) : current C U i = 0 := by
    have htest := hzero (fun j => if j = i then 1 else 0) (by simp [ha.symm]) (by simp [hb.symm])
    simpa [energy, mul_ite] using htest
  have heq : U r = U s := by
    rcases lt_trichotomy (U r) (U s) with hlt | heq | hlt
    · apply False.elim
      apply h
      rw [Sym2.eq_swap (a := r) (b := s)]
      exact active_path G C U a b _ hC hCn hCg hz s r (by rwa [hC]) hlt
    · exact heq
    · exact (h (active_path G C U a b _ hC hCn hCg hz r s hrs hlt)).elim
  calc
    _ ≤ Y * (1 - d * R) / (d * p ^ 2) := (one_le_div (mul_pos hd (sq_pos_of_ne_zero hp))).mpr hbound
    _ = _ := by
      have heq' : (1 - d * R) * q + d * p * (v r - v s) = 0 := by
        dsimp only [U] at heq
        dsimp only [q]
        linear_combination heq
      change _ = -(Y * (v r - v s)) / (p * q)
      rw [div_eq_div_iff (mul_ne_zero hd.ne' (pow_ne_zero _ hp)) (mul_ne_zero hp hq)]
      linear_combination (Y * p) * heq'

/-- **Serial and parallel reactions fix the sign of metabolic epistasis.** In a finite network
of first-order reversible reactions, positive equilibrium concentrations `w` satisfy Haldane's
relations `k i j * w i = k j i * w j`. A reaction is one unordered pair of metabolites, with
forward and reverse rates stored in `k`; absent reactions have rate zero. The module has two
distinct ports, no other internal/exterior connections, and every internal metabolite lies on
a simple path between the ports within the module, as in the source's Definition 1.

The focal reactions are distinct positive-rate edges. Mutations multiply both directions of
the first by `1 + d.1` and of the second by `1 + d.2`, preserving equilibrium ratios. The
wild-type internal matrix is nonsingular and its effective forward rate is positive. Nonzero
first derivatives of the effective rate with respect to both relative mutations specify the
nondegenerate domain of the normalized small-effect coefficient.

Write `F d` for the mutated effective rate, `Δ d = (F d - F (0,0)) / F (0,0)` for its relative
effect, and `E d = epistasis (Δ (d.1,0)) (Δ (0,d.2)) (Δ d)`. Along the simultaneous limit
`d → (0,0)` with both coordinates nonzero, the neighborhood filter is nontrivial; eventually
the mutation factors are positive, elimination is nonsingular and the effective rates are
positive for all three mutated genotypes, and both individual relative effects are nonzero.
There is a finite limit `ε` of `E`. Strictly parallel reactions imply `ε ≤ 0`, and strictly
serial reactions imply `1 ≤ ε`. No bound is asserted for serial–parallel reactions.

Source: S. Kryazhimskiy, "Emergence and propagation of epistasis in metabolic networks",
eLife 10 (2021), e60200, Definition 1, the definitions of parallel and serial reactions,
Equation (5), and Theorem 2. https://doi.org/10.7554/eLife.60200 -/
public theorem serial_parallel_epistasis
    {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b : V) (e f : Sym2 V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0)
    (hw : ∀ i, 0 < w i) (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hmodule : IsTwoPortModule k I a b)
    (hpaths : ∀ i ∈ I, ∃ p : (moduleGraph k I a b).Walk a b,
      p.IsPath ∧ i ∈ p.support)
    (he : e ∈ (moduleGraph k I a b).edgeSet)
    (hf : f ∈ (moduleGraph k I a b).edgeSet) (hne : e ≠ f)
    (hI : (internalMatrix k I).det ≠ 0) (hy : 0 < reducedRate k I a b)
    (hA : deriv (fun t => twoReactionRate k I a b e f (t, 0)) 0 ≠ 0)
    (hB : deriv (fun t => twoReactionRate k I a b e f (0, t)) 0 ≠ 0) :
    let F := twoReactionRate k I a b e f
    let Δ := fun d => (F d - F (0, 0)) / F (0, 0)
    let E := fun d : ℝ × ℝ => epistasis (Δ (d.1, 0)) (Δ (0, d.2)) (Δ d)
    let L := 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)
    L.NeBot ∧
    (∀ᶠ d in L, -1 < d.1 ∧ -1 < d.2 ∧
      (∀ t : ℝ × ℝ, t = d ∨ t = (d.1, 0) ∨ t = (0, d.2) →
        (internalMatrix (mutateRates k e f t) I).det ≠ 0 ∧ 0 < F t) ∧
      Δ (d.1, 0) ≠ 0 ∧ Δ (0, d.2) ≠ 0) ∧
    ∃ ε : ℝ, Tendsto E L (𝓝 ε) ∧
      (IsStrictlyParallel (moduleGraph k I a b) a b e f → ε ≤ 0) ∧
      (IsStrictlySerial (moduleGraph k I a b) a b e f → 1 ≤ ε) := by
  induction e using Sym2.inductionOn with | _ x y =>
  induction f using Sym2.inductionOn with | _ r s =>
  let G := moduleGraph k I a b
  change G.Adj x y at he
  change G.Adj r s at hf
  obtain ⟨c, U, v, t, hs, hn, hg, hu, hv, ht, hc, h⟩ :=
    network k w I a b x y r s hk hdiag hw hbalance hmodule he hf hne hI
  let F := twoReactionRate k I a b s(x, y) s(r, s)
  let P := fun z => U z x - U z y
  let Q := fun z => U z r - U z s
  have hy' : 0 < F (0, 0) := by
    have hz : mutateRates k s(x, y) s(r, s) (0, 0) = k := by
      funext i j
      simp [mutateRates]
    simpa only [F, twoReactionRate, hz] using hy
  have hT : t x - t y = v r - v s := by
    rw [← hv.2.2 t ht.1 ht.2.1, symmetric_energy c hs, ht.2.2 v hv.1 hv.2.1]
  let ok := fun z => (internalMatrix (mutateRates k s(x, y) s(r, s) z) I).det ≠ 0
  have hm := small_effect F P Q ok (c x y) (c r s) (v x - v y) (t r - t s) (v r - v s)
    ((hg x y).mpr he) ((hg r s).mpr hf) hy' hA hB ((hc x).sub (hc y)) ((hc r).sub (hc s))
  have eqs : ∀ᶠ z in 𝓝 (0, 0), ok z ∧
      F z - F (0, 0) = z.1 * c x y * P z * P (0, 0) + z.2 * c r s * Q z * Q (0, 0) ∧
      P z - P (0, 0) = -(z.1 * c x y * P z * (v x - v y) + z.2 * c r s * Q z * (v r - v s)) ∧
      Q z - Q (0, 0) = -(z.1 * c x y * P z * (v r - v s) + z.2 * c r s * Q z * (t r - t s)) := by
    filter_upwards [h] with z hz
    obtain ⟨hz, ha, hb, hz'⟩ := hz
    refine ⟨hz, ?_, ?_, ?_⟩
    · have hz₁ := hz' (U (0, 0))
      rw [symmetric_energy c hs, hu.2.2, ha, hb, hu.1, hu.2.1] at hz₁
      dsimp only [P, Q, F]
      linarith only [hz₁]
    · have hz₂ := hz' v
      rw [pair_response hs hu hv ha hb, hv.1, hv.2.1] at hz₂
      dsimp only [P, Q]
      linarith only [hz₂]
    · have hz₃ := hz' t
      rw [pair_response hs hu ht ha hb, ht.1, ht.2.1, hT] at hz₃
      dsimp only [P, Q]
      linarith only [hz₃]
  obtain ⟨hp, hq, hl, hev, hlim⟩ := hm eqs
  refine ⟨hl, hev, _, hlim, ?_, ?_⟩
  · intro hpar
    have reach (i j) (hij : G.Adj i j) : i = a ∨ i = b ∨ ∃ p : G.Walk a b, i ∈ p.support := by
      rw [show G = moduleGraph k I a b from rfl, moduleGraph, fromRel_adj] at hij
      have hi : i ∈ insert a (insert b I) := hij.2.elim (fun h => h.1) (fun h => h.2.1)
      simp only [mem_insert] at hi
      exact hi.imp_right fun h => h.imp_right fun h' =>
        (hpaths i h').imp fun _ hp' => hp'.2
    have hsign := parallel_sign G c a b x y r s _ v _ hs hn hg hu hv he hf reach hpar
    rw [neg_div, neg_nonpos, ← mul_div_mul_right _ _ (mul_ne_zero hp hq), mul_assoc]
    exact div_nonneg (mul_nonneg hy'.le hsign) (mul_self_nonneg _)
  · intro hser
    by_cases hq' : ∃ p : G.Walk a b, p.IsPath ∧ s(r, s) ∈ p.edges ∧ s(x, y) ∉ p.edges
    · have hp' : ¬ ∃ p : G.Walk a b, p.IsPath ∧ s(x, y) ∈ p.edges ∧ s(r, s) ∉ p.edges := by
        rintro ⟨p, hp₁, hp₂, hp₃⟩
        obtain ⟨q, hq₁, hq₂, hq₃⟩ := hq'
        exact hser.2 ⟨p, q, hp₁, hq₁, hp₂, hp₃, hq₂, hq₃⟩
      rw [← hT, mul_comm (P _) (Q _)]
      exact serial_sign G c a b r s x y _ t _ hs hn hg hu ht hf he hne.symm hq hp hy' hp'
    · exact serial_sign G c a b x y r s _ v _ hs hn hg hu hv he hf hne hp hq hy' hq'

end

end WantedExt.Biology.SerialParallelEpistasisWanted
