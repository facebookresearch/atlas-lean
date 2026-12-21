/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTree
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.List.GetD
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forgetting merger times in the multispecies coalescent

We compare the two laws on a state consisting of the current blocks and all clades seen.
On an epoch the ranked integrals solve the backward equation for the eligible pairs.
Independently, the product of the branch laws solves the forward equation for those same
pairs. Evaluating the former under the latter cancels the two derivatives. This comparison
is derived here; it does not assume a conditional independence of the ranked events.

## References

* [T. Stadler and J. H. Degnan, *A polynomial time algorithm for calculating the
  probability of a ranked gene tree given a species tree* (Computing probabilities of
  unranked gene tree topologies)][StadlerDegnan2012] (not read; unverified).
-/

noncomputable section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Finset MeasureTheory

variable {n m : ℕ}

private abbrev Block (n : ℕ) := Finset (Fin n)
private abbrev Family (n : ℕ) := Finset (Block n)
private abbrev Config (n : ℕ) := Family n × Family n
private abbrev Pay (n : ℕ) := Config n → ℝ
private abbrev Epochs (n : ℕ) := List (List (Block n) × ℝ)

private def start (bs : List (Block n)) (A : Family n) : Config n :=
  (bs.toFinset, A ∪ bs.toFinset)

private def jump (s : Config n) (p : Family n) : Config n :=
  let B := insert (p.biUnion id) (s.1 \ p)
  (B, s.2 ∪ B)

private def atStep (bs : List (Block n)) (A : Family n) (h : RankedHistory m) (r : ℕ) :
    Config n := ((mergeAlong bs h r).toFinset, A ∪ cladesAlong bs h r)

private theorem atStep_zero (bs : List (Block n)) (A : Family n) (h : RankedHistory m) :
    atStep bs A h 0 = start bs A := by simp [atStep, start, cladesAlong, mergeAlong_zero]

private theorem atStep_succ (bs : List (Block n)) (A : Family n) (h : RankedHistory (m + 2))
    (r : ℕ) : atStep bs A h (r + 1) = atStep (mergeQ (historyEquiv m h).1 bs)
      (A ∪ bs.toFinset) (historyEquiv m h).2 r := by
  refine Prod.ext (congrArg List.toFinset (mergeAlong_succ bs h r)) ?_
  ext B
  simp only [atStep, mem_union, cladesAlong, mem_biUnion, mem_range, List.mem_toFinset]
  constructor
  · rintro (ha | ⟨i, hi, hb⟩)
    · exact .inl (.inl ha)
    cases i with
    | zero => exact .inl (.inr (by rwa [mergeAlong_zero] at hb))
    | succ i => exact .inr ⟨i, by omega, by rwa [mergeAlong_succ] at hb⟩
  · rintro ((ha | hb) | ⟨i, hi, hb⟩)
    · exact .inl ha
    · exact .inr ⟨0, by omega, by rwa [mergeAlong_zero]⟩
    · exact .inr ⟨i + 1, by omega, by rwa [mergeAlong_succ]⟩

private theorem merge_ok {bs : List (Block n)} (hg : GoodBlocks bs) (hl : bs.length = m)
    (q : LineagePair m) : GoodBlocks (mergeQ q bs) ∧ (mergeQ q bs).length = m - 1 := by
  obtain ⟨x, y, -, -, R, h, h'⟩ := mergeQ_perm q hl
  refine ⟨inv_merge h h' hg, ?_⟩
  have := h.length_eq
  have := h'.length_eq
  simp only [List.length_cons] at *
  omega

-- Reindex the unordered pairs of blocks by the positions used by a ranked history.
private theorem jump_sum {bs : List (Block n)} (hg : GoodBlocks bs) (hl : bs.length = m)
    (A : Family n) (k : Pay n) :
    ∑ p ∈ bs.toFinset.powersetCard 2, k (jump (start bs A) p) =
      ∑ q : LineagePair m, k (start (mergeQ q bs) (A ∪ bs.toFinset)) := by
  let e : Fin m ↪ Block n := ⟨fun i => bs[i.val]'(by omega), fun i j h =>
    Fin.ext ((nodup_of_inv hg).getElem_inj_iff.mp h)⟩
  have he : bs.toFinset = univ.map e := by
    ext B
    simp only [List.mem_toFinset, List.mem_iff_getElem, mem_map, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, by omega⟩, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
  have hp : (univ : Finset (Fin m)).powersetCard 2 =
      (univ : Finset (LineagePair m)).map (Function.Embedding.subtype _) := by
    ext p
    simp [mem_powersetCard]
  rw [he, powersetCard_map, hp, sum_map, sum_map, ← he]
  refine sum_congr rfl fun q _ => congrArg k ?_
  obtain ⟨x, y, -, hq, R, h, h'⟩ := mergeQ_perm q hl
  change jump (start bs A) (q.val.map e) = _
  have eq : q.val.map e = {bs[x.val], bs[y.val]} := by rw [hq, map_insert, map_singleton]; rfl
  have perm {u v : List (Block n)} (p : u.Perm v) : u.toFinset = v.toFinset := by
    ext b; simp only [List.mem_toFinset, p.mem_iff]
  have hd := h.nodup_iff.mp (nodup_of_inv hg)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  rw [eq]
  have diff : bs.toFinset \ {bs[x.val], bs[y.val]} = R.toFinset := by
    rw [perm h]
    ext B
    simp only [mem_sdiff, List.mem_toFinset, List.mem_cons, mem_insert, mem_singleton]
    grind
  simp only [jump, start, diff, perm h', List.toFinset_cons, biUnion_insert,
    singleton_biUnion, id_eq]

-- The same discrete jump chain also describes the root, where there is no time cutoff.
private def sample : ℕ → Pay n → Pay n
  | 0, k => k
  | r + 1, k => fun s => (∑ p ∈ s.1.powersetCard 2, sample r k (jump s p)) /
      (s.1.card.choose 2 : ℝ)

private theorem sample_succ {bs : List (Block n)} (hg : GoodBlocks bs) (hl : bs.length = m)
    (A : Family n) (r : ℕ) (k : Pay n) :
    sample (r + 1) k (start bs A) =
      (∑ q : LineagePair m, sample r k (start (mergeQ q bs) (A ∪ bs.toFinset))) /
        (m.choose 2 : ℝ) := by
  rw [sample, ← jump_sum hg hl]
  simp only [start, List.toFinset_card_of_nodup (nodup_of_inv hg), hl]

private theorem sample_eq {bs : List (Block n)} (hg : GoodBlocks bs) (hl : bs.length = m)
    (A : Family n) (r : ℕ) (hr : r < m) (k : Pay n) :
    sample r k (start bs A) = ∫ h : RankedHistory m, k (atStep bs A h r) ∂randomJoining m := by
  induction r generalizing m bs A with
  | zero => simp [sample, atStep_zero]
  | succ r ih =>
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    rw [sample_succ hg hl, integral_randomJoining, ← Nat.cast_prod, ← card_rankedHistory]
    have hc := Fintype.card_congr (historyEquiv l)
    rw [Fintype.card_prod, card_lineagePair] at hc
    rw [hc, Nat.cast_mul, mul_comm, ← div_div]
    rw [← Equiv.sum_comp (historyEquiv l).symm, Fintype.sum_prod_type]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨hg', hl'⟩ := merge_ok hg hl q
    rw [ih hg' hl' _ (by omega), integral_randomJoining]
    simp only [atStep_succ, Equiv.apply_symm_apply, card_rankedHistory, Nat.cast_prod]
    rfl

/-! ### The forward equation on one branch -/

private def freeGen (k : Pay n) (s : Config n) : ℝ :=
  ∑ p ∈ s.1.powersetCard 2, (k (jump s p) - k s)

-- A uniform prefix of length r followed by one uniform choice is a uniform longer prefix.
private theorem sample_gen {bs : List (Block n)} (hg : GoodBlocks bs) (hl : bs.length = m)
    (A : Family n) (r : ℕ) (hr : r < m) (k : Pay n) :
    sample r (freeGen k) (start bs A) = ((m - r).choose 2 : ℝ) *
      (sample (r + 1) k (start bs A) - sample r k (start bs A)) := by
  induction r generalizing m bs A with
  | zero =>
    simp only [sample, freeGen, sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul,
      start, List.toFinset_card_of_nodup (nodup_of_inv hg), hl, Nat.sub_zero]
    by_cases hm : m < 2
    · rw [powersetCard_eq_empty.mpr (by
        rwa [List.toFinset_card_of_nodup (nodup_of_inv hg), hl]), sum_empty,
        Nat.choose_eq_zero_of_lt hm]
      simp
    · rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos (not_lt.mp hm)).ne')]
  | succ r ih =>
    rw [sample_succ hg hl, sample_succ hg hl A (r + 1), sample_succ hg hl A r]
    rw [← sub_div, ← mul_div_assoc, ← sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨hg', hl'⟩ := merge_ok hg hl q
    rw [ih hg' hl' _ (by omega), show m - 1 - r = m - (r + 1) by omega]

open Matrix in
private theorem generator_row (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (blockCountingGenerator m *ᵥ v) i = (i.val.choose 2 : ℝ) *
      (v ⟨i.val - 1, by omega⟩ - v i) := by
  by_cases hi : i.val = 0
  · simp [mulVec, dotProduct, blockCountingGenerator, hi]
  let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
  have e (l : Fin (m + 1)) : blockCountingGenerator m i l * v l =
      (if l = j then (i.val.choose 2 : ℝ) * v j else 0) -
        (if l = i then (i.val.choose 2 : ℝ) * v i else 0) := by
    have h : l.val + 1 = i.val ↔ l = j := by simp only [j, Fin.ext_iff]; omega
    have hne : i ≠ j := fun h => by have h1 := congrArg Fin.val h; dsimp [j] at h1; omega
    by_cases hl : l = i
    · subst l; simp [blockCountingGenerator, hne]
    simp only [blockCountingGenerator, of_apply, h, ite_eq_right hl, sub_zero]
    split <;> simp_all
  simp only [mulVec, dotProduct, e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, mul_sub, j]

-- A general terminal payoff in place of the constant used in `sum_tavareProb` in
-- `MultispeciesCoalescent`. State zero contributes nothing.
open Matrix in
private theorem tavare_dot (t : ℝ) (g : ℕ → ℝ) (hg : g 0 = 0) :
    (NormedSpace.exp (t • blockCountingGenerator m) *ᵥ fun j => g j.val) (Fin.last m) =
      ∑ j ∈ Icc 1 m, tavareProb m j t * g j := by
  have term (j : Fin (m + 1)) :
      NormedSpace.exp (t • blockCountingGenerator m) (Fin.last m) j * g j.val =
        tavareProb m j t * g j := by
    by_cases h : j.val = 0
    · simp [h, hg]
    rw [exp_blockCountingGenerator_apply _ _ _ _ (by omega) (Fin.le_last _), Fin.val_last]
  simp only [mulVec, dotProduct, term]
  rw [Fin.sum_univ_eq_sum_range (fun j => tavareProb m j t * g j),
    ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
  simp [hg]

private def vec (m : ℕ) (s : Config n) (k : Pay n) (j : ℕ) : ℝ :=
  if j = 0 then 0 else sample (m - j) k s

open Matrix in
private def flow (m : ℕ) (s : Config n) (k : Pay n) (t : ℝ) : ℝ :=
  (NormedSpace.exp (t • blockCountingGenerator m) *ᵥ fun j => vec m s k j.val) (Fin.last m)

private theorem flow_zero (hm : 0 < m) (s : Config n) (k : Pay n) : flow m s k 0 = k s := by
  simp [flow, vec, hm.ne', sample]

open Matrix in
open scoped Matrix.Norms.Operator in
private theorem flow_deriv {bs : List (Block n)} (hg : GoodBlocks bs) (hl : bs.length = m)
    (A : Family n) (k : Pay n) (t : ℝ) :
    HasDerivAt (flow m (start bs A) k) (flow m (start bs A) (freeGen k) t) t := by
  let v := fun j : Fin (m + 1) => vec m (start bs A) k j.val
  have hv : blockCountingGenerator m *ᵥ v = fun j => vec m (start bs A) (freeGen k) j.val := by
    funext j
    rw [generator_row]
    by_cases hj : j.val = 0
    · simp [hj, vec]
    simp only [v, vec, ite_eq_right hj, sample_gen hg hl A (m - j.val) (by omega),
      show m - (m - j.val) = j.val by omega]
    by_cases h : j.val = 1
    · simp [h]
    rw [ite_eq_right (by omega), show m - (j.val - 1) = m - j.val + 1 by omega]
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M *ᵥ v) (Fin.last m)
      map_add' := by intros; simp [add_mulVec]
      map_smul' := by intros; simp [smul_mulVec] }
  have d := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (blockCountingGenerator m) t)
  refine d.congr_deriv ?_
  change ((NormedSpace.exp (t • blockCountingGenerator m) * blockCountingGenerator m) *ᵥ v)
    (Fin.last m) = _
  rw [← mulVec_mulVec, hv]
  rfl

private theorem branch_eq {bs : List (Block n)} (hg : GoodBlocks bs) (hl : bs.length = m)
    (A : Family n) (k : Pay n) (t : ℝ) :
    branchStep t m bs A (fun _ cs C => k (cs.toFinset, C)) = flow m (start bs A) k t := by
  rw [branchStep, flow, tavare_dot t _ (by simp [vec])]
  refine sum_congr rfl fun j hj => ?_
  have := mem_Icc.mp hj
  rw [vec, ite_eq_right (by omega), sample_eq hg hl _ _ (by omega)]
  rfl

/-! ### Backward equation for an ordered epoch -/

private def allowed (P : List (Block n)) (s : Config n) : Prop :=
  ∀ b ∈ s.1, ∃ z ∈ P, b ⊆ z

private def rate (P : List (Block n)) (s : Config n) : ℕ :=
  (P.map fun z => (s.1.filter (· ⊆ z)).card.choose 2).sum

open scoped Classical in
private def gen (P : List (Block n)) (k : Pay n) (s : Config n) : ℝ :=
  (∑ p ∈ s.1.powersetCard 2, if allowed P (jump s p) then k (jump s p) else 0) -
    (rate P s : ℝ) * k s

private def op (P : List (Block n)) : Pay n →L[ℝ] Pay n :=
  LinearMap.toContinuousLinearMap {
    toFun := gen P
    map_add' := by
      intro k l; funext s
      simp only [gen, Pi.add_apply, mul_add]
      rw [← add_sub_add_comm, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun p _ => by split <;> simp
    map_smul' := by
      intro c k; funext s
      simp only [gen, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub, mul_sum,
        mul_ite, mul_zero]
      ring }

private def evolve (P : List (Block n)) (t : ℝ) (k : Pay n) : Pay n :=
  NormedSpace.exp (t • op P) k

private theorem evolve_zero (P : List (Block n)) (k : Pay n) : evolve P 0 k = k := by
  simp [evolve]

private theorem evolve_deriv (P : List (Block n)) (k : Pay n) (s : Config n) (t : ℝ) :
    HasDerivAt (fun u => evolve P u k s) (gen P (evolve P t k) s) t := by
  have h := (hasDerivAt_exp_smul_const' (op P) t).clm_apply (hasDerivAt_const t k)
  simp only [map_zero, add_zero] at h
  exact hasDerivAt_pi.mp h s

private def value (U : Family n) : Epochs n → Pay n
  | [] => fun s => sample (s.1.card - 1) (fun a => if a.2 = U then 1 else 0) s
  | (P, t) :: es => evolve P t (value U es)

private theorem convolution_deriv (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, Real.exp (-a * u) * f (t - u))
      (f t - a * ∫ u in (0 : ℝ)..t, Real.exp (-a * u) * f (t - u)) t := by
  let g := fun u => Real.exp (a * u) * f u
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  have eq (x : ℝ) : (∫ u in (0 : ℝ)..x, Real.exp (-a * u) * f (x - u)) =
      Real.exp (-a * x) * ∫ u in (0 : ℝ)..x, g u := by
    have sub := intervalIntegral.integral_comp_sub_left (a := 0) (b := x) g x
    rw [sub_self, sub_zero] at sub
    rw [← sub, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, show -a * x + a * (x - u) = -a * u by ring]
  simp only [eq]
  have d := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  refine (((hasDerivAt_id' t).const_mul (-a)).exp.mul d).congr_deriv ?_
  dsimp only [g]
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add,
    show -a * t + a * t = 0 by ring, Real.exp_zero]
  ring

private theorem mass_deriv (P : List (Block n)) (G : RankedHistory n) (q r : ℕ) (t : ℝ) :
    HasDerivAt (intervalMass P G q r)
      ((if 0 < r ∧ q < n - 1 ∧ fits P G (q + 1) then intervalMass P G (q + 1) (r - 1) t
        else 0) - (totalRate P G q : ℝ) * intervalMass P G q r t) t := by
  induction r generalizing q t with
  | zero =>
    simp only [intervalMass, lt_self_iff_false, false_and, ite_false]
    refine (((hasDerivAt_id' t).const_mul (-(totalRate P G q : ℝ))).exp).congr_deriv ?_
    ring
  | succ r ih =>
    have cont : Continuous (intervalMass P G (q + 1) r) :=
      continuous_iff_continuousAt.mpr fun u => (ih _ u).continuousAt
    by_cases h : q < n - 1 ∧ fits P G (q + 1)
    · simpa only [intervalMass, h, ite_true, Nat.succ_pos, true_and, Nat.add_sub_cancel] using
        convolution_deriv (totalRate P G q) cont t
    · simp only [intervalMass, h, ite_false, Nat.succ_pos, true_and, mul_zero, sub_zero]
      exact hasDerivAt_const _ _

private theorem path_deriv (P : List (Block n)) (G : RankedHistory n) (es : Epochs n)
    (q : ℕ) (hq : q < n) (t : ℝ) :
    HasDerivAt (fun u => pathSum G (rootSuffix n) ((P, u) :: es) q)
      ((if q < n - 1 ∧ fits P G (q + 1) then
          pathSum G (rootSuffix n) ((P, t) :: es) (q + 1) else 0) -
        (totalRate P G q : ℝ) * pathSum G (rootSuffix n) ((P, t) :: es) q) t := by
  simp only [pathSum]
  refine (HasDerivAt.fun_sum fun i _ => (mass_deriv P G q i t).mul_const
    (pathSum G (rootSuffix n) es (q + i))).congr_deriv ?_
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  congr 1
  rw [show n - q = n - (q + 1) + 1 by omega, sum_range_succ']
  simp only [lt_self_iff_false, false_and, ite_false, zero_mul, add_zero, Nat.succ_pos,
    true_and, Nat.add_sub_cancel, ite_mul, Nat.add_right_comm q 1, ← Nat.add_assoc]
  split <;> simp_all

private theorem path_zero (P : List (Block n)) (G : RankedHistory n) (es : Epochs n)
    (q : ℕ) (hq : q < n) :
    pathSum G (rootSuffix n) ((P, 0) :: es) q = pathSum G (rootSuffix n) es q := by
  rw [pathSum, show n - q = n - (q + 1) + 1 by omega, sum_range_succ']
  simp [intervalMass_zero_time, intervalMass_noJump]

-- Full histories extending a fixed prefix. Only the subsequent blocks and final clades
-- enter the continuation: the actual times of the prefix are immaterial.
private structure Extends (q : ℕ) (bs : List (Block n)) (A : Family n)
    (E : RankedHistory m → RankedHistory n) : Prop where
  size : n - q = m
  pos : 0 < m
  len : bs.length = m
  good : GoodBlocks bs
  blocks : ∀ h i, blocksAfter (E h) (q + i) = mergeAlong bs h i
  tree : ∀ h, topology (E h) = (atStep bs A h (m - 1)).2

variable {q : ℕ} {bs : List (Block n)} {A : Family n}

private theorem Extends.step {E : RankedHistory (m + 2) → RankedHistory n}
    (e : Extends q bs A E) (p : LineagePair (m + 2)) :
    Extends (q + 1) (mergeQ p bs) (A ∪ bs.toFinset)
      (fun h => E ((historyEquiv m).symm (p, h))) := by
  obtain ⟨hg, hl⟩ := merge_ok e.good e.len p
  refine ⟨by have := e.size; omega, by omega, hl, hg, ?_, ?_⟩
  · intro h i
    rw [show q + 1 + i = q + (i + 1) by omega, e.blocks, mergeAlong_succ,
      Equiv.apply_symm_apply]
  · intro h
    rw [e.tree, show m + 2 - 1 = m + 1 by omega, atStep_succ, Equiv.apply_symm_apply]
    rfl

private theorem Extends.rate_eq {E : RankedHistory m → RankedHistory n} (e : Extends q bs A E)
    (P : List (Block n)) (h : RankedHistory m) : totalRate P (E h) q = rate P (start bs A) := by
  have eq := e.blocks h 0
  rw [Nat.add_zero, mergeAlong_zero] at eq
  unfold totalRate rate occupancy
  congr 1
  apply List.map_congr_left
  intro z _
  rw [eq, ← List.toFinset_card_of_nodup ((nodup_of_inv e.good).filter _), List.toFinset_filter]
  simp [start]

private def weight (U : Family n) (es : Epochs n) (q : ℕ) (G : RankedHistory n) : ℝ :=
  pathSum G (rootSuffix n) es q * (if topology G = U then 1 else 0)

private def ranked (U : Family n) (es : Epochs n) (q : ℕ)
    (E : RankedHistory m → RankedHistory n) : ℝ := ∑ h, weight U es q (E h)

private def gains (U : Family n) (P : List (Block n)) (es : Epochs n) (q : ℕ)
    (E : RankedHistory m → RankedHistory n) : ℝ :=
  ∑ h, if q < n - 1 ∧ fits P (E h) (q + 1) then weight U es (q + 1) (E h) else 0

private theorem ranked_deriv (U : Family n) (P : List (Block n)) (es : Epochs n)
    {E : RankedHistory m → RankedHistory n} (e : Extends q bs A E) (t : ℝ) :
    HasDerivAt (fun u => ranked U ((P, u) :: es) q E)
      (gains U P ((P, t) :: es) q E -
        (rate P (start bs A) : ℝ) * ranked U ((P, t) :: es) q E) t := by
  have hq : q < n := by have := e.size; have := e.pos; omega
  unfold ranked gains weight
  refine (HasDerivAt.fun_sum fun h _ => (path_deriv P (E h) es q hq t).mul_const
    (if topology (E h) = U then (1 : ℝ) else 0)).congr_deriv ?_
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, mul_assoc, e.rate_eq, mul_sum]

open scoped Classical in
private theorem gains_eq (U : Family n) (P : List (Block n)) (es : Epochs n)
    {E : RankedHistory m → RankedHistory n} (e : Extends q bs A E)
    (ih : ∀ {l : ℕ}, l < m → ∀ {a : ℕ} {cs : List (Block n)} {C : Family n}
      {F : RankedHistory l → RankedHistory n}, Extends a cs C F →
        ranked U es a F = value U es (start cs C)) :
    gains U P es q E = ∑ p ∈ bs.toFinset.powersetCard 2,
      if allowed P (jump (start bs A) p) then value U es (jump (start bs A) p) else 0 := by
  rw [jump_sum e.good e.len A (fun s => if allowed P s then value U es s else 0)]
  have sz := e.size
  have pos := e.pos
  unfold gains
  match m with
  | 0 => omega
  | 1 =>
    have empty : (univ : Finset (LineagePair 1)) = ∅ :=
      card_eq_zero.mp (by rw [card_univ, card_lineagePair]; decide)
    simp [show ¬ q < n - 1 by omega, empty]
  | l + 2 =>
    rw [← Equiv.sum_comp (historyEquiv l).symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    have hp := e.step p
    have hf (h : RankedHistory (l + 1)) :
        (q < n - 1 ∧ fits P (E ((historyEquiv l).symm (p, h))) (q + 1)) ↔
          allowed P (start (mergeQ p bs) (A ∪ bs.toFinset)) := by
      have b := hp.blocks h 0
      simp only [Nat.add_zero, mergeAlong_zero] at b
      simp only [fits, b, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, allowed,
        start, List.mem_toFinset, show q < n - 1 by omega, true_and]
    rw [← ih (by omega) hp]
    by_cases h : allowed P (start (mergeQ p bs) (A ∪ bs.toFinset))
    · rw [ite_eq_left h]
      exact sum_congr rfl fun i _ => ite_eq_left ((hf i).mpr h)
    · rw [ite_eq_right h]
      exact sum_eq_zero fun i _ => ite_eq_right (mt (hf i).mp h)

private theorem ranked_eq (U : Family n) (es : Epochs n) {E : RankedHistory m → RankedHistory n}
    (e : Extends q bs A E) : ranked U es q E = value U es (start bs A) := by
  induction es generalizing m q bs A E with
  | nil =>
    have card : (start bs A).1.card = m :=
      (List.toFinset_card_of_nodup (nodup_of_inv e.good)).trans e.len
    simp only [value, card]
    rw [sample_eq e.good e.len _ _ (by have := e.pos; omega), integral_randomJoining]
    simp only [ranked, weight, pathSum, rootSuffix, e.size, e.tree, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  | cons x es prev =>
    obtain ⟨P, t⟩ := x
    induction m using Nat.strong_induction_on generalizing q bs A t with
    | ind m ih =>
      let a : ℝ := rate P (start bs A)
      let f := fun u => ranked U ((P, u) :: es) q E - evolve P u (value U es) (start bs A)
      have d (u : ℝ) : HasDerivAt (fun v => Real.exp (a * v) * f v) 0 u := by
        have inc := gains_eq U P ((P, u) :: es) e (by
          intro l h a cs C F e'; exact ih l h e' u)
        refine ((((hasDerivAt_id' u).const_mul a).exp).mul ((ranked_deriv U P es e u).sub
          (evolve_deriv P (value U es) (start bs A) u))).congr_deriv ?_
        rw [inc]
        simp only [gen, value, a, start, Pi.sub_apply]
        ring
      have z : f 0 = 0 := by
        have hq : q < n := by have := e.size; have := e.pos; omega
        simpa only [f, evolve_zero, ranked, weight, path_zero _ _ _ _ hq, sub_eq_zero] using
          (show ranked U es q E = value U es (start bs A) from prev e)
      have h := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
        (fun u => (d u).deriv) t 0
      rw [z, mul_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _))

/-! ### Products of independent branch laws

We keep finite combinations explicit so that the intermediate lineage lists need not
be given a topology or a finite type. The weights can be signed. -/

private abbrev Expect (α : Type) := (α → ℝ) → ℝ

private inductive Combo {α : Type} (P : α → Prop) : Expect α → Prop where
  | pure (x : α) (hx : P x) : Combo P (fun k => k x)
  | sum {ι : Type} (s : Finset ι) (w : ι → ℝ) (f : ι → Expect α)
      (h : ∀ i ∈ s, Combo P (f i)) : Combo P (fun k => ∑ i ∈ s, w i * f i k)

namespace Combo

variable {α β ι : Type} {R : α → Prop} {S : β → Prop} {L : Expect α} {M : Expect β}

private theorem bind (h : Combo R L) {f : α → Expect β} (hf : ∀ a, R a → Combo S (f a)) :
    Combo S (fun k => L fun a => f a k) := by
  induction h with
  | pure a ha => exact hf a ha
  | sum s w g _ ih => exact .sum s w (fun i k => g i fun a => f a k) ih

private theorem congr (h : Combo R L) {f g : α → ℝ} (e : ∀ a, R a → f a = g a) : L f = L g := by
  induction h with
  | pure a ha => exact e a ha
  | sum s w g _ ih => exact sum_congr rfl fun i hi => congrArg (w i * ·) (ih i hi)

private theorem linear (h : Combo R L) (s : Finset ι) (w : ι → ℝ) (f : ι → α → ℝ) :
    L (fun a => ∑ i ∈ s, w i * f i a) = ∑ i ∈ s, w i * L (f i) := by
  induction h with
  | pure => rfl
  | sum t v g _ ih =>
    dsimp only
    simp only [mul_sum]
    rw [sum_comm (s := s) (t := t)]
    exact sum_congr rfl fun i hi => by rw [ih i hi, mul_sum]; simp [mul_left_comm]

private theorem add (h : Combo R L) (f g : α → ℝ) :
    L (fun a => f a + g a) = L f + L g := by
  induction h with
  | pure => rfl
  | sum s w u _ ih =>
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [ih i hi, mul_add]

private theorem swap (h : Combo R L) (h' : Combo S M) (f : α → β → ℝ) :
    L (fun a => M (f a)) = M (fun b => L fun a => f a b) := by
  induction h with
  | pure => rfl
  | sum s w u _ ih =>
    rw [h'.linear s w (fun i b => u i fun a => f a b)]
    exact sum_congr rfl fun i hi => by rw [ih i hi]

private theorem deriv (h : Combo R L) {f : ℝ → α → ℝ} {g : α → ℝ} {t : ℝ}
    (d : ∀ x, R x → HasDerivAt (fun u => f u x) (g x) t) :
    HasDerivAt (fun u => L (f u)) (L g) t := by
  induction h with
  | pure a ha => exact d a ha
  | sum s w u _ ih => exact HasDerivAt.fun_sum fun i hi => (ih i hi).const_mul _

-- Product rule with a time-dependent test function on a finite state space.
private theorem product [Finite α] {F : ℝ → Expect α} (h : ∀ u, Combo R (F u))
    {t : ℝ} (d : ∀ k, HasDerivAt (fun u => F u k) (L k) t)
    {k : ℝ → α → ℝ} {k' : α → ℝ} (dk : ∀ x, HasDerivAt (fun u => k u x) (k' x) t) :
    HasDerivAt (fun u => F u (k u)) (L (k t) + F t k') t := by
  classical
  let instFintype : Fintype α := Fintype.ofFinite α
  let b : α → α → ℝ := fun x y => if x = y then 1 else 0
  have eq {G : Expect α} (hG : Combo R G) (v : α → ℝ) : G v = ∑ x, v x * G (b x) := by
    rw [← hG.linear univ v b]
    simp [b]
  have split (u : ℝ) : F u (k u) = F u (k t) + ∑ x, (k u x - k t x) * F u (b x) := by
    rw [← eq (h u) (fun x => k u x - k t x), ← (h u).add]
    simp
  simp only [split]
  rw [eq (h t) k']
  refine (d (k t)).add (HasDerivAt.fun_sum fun i _ => ?_)
  exact (((dk i).sub_const _).mul (d (b i))).congr_deriv (by simp)

end Combo

private abbrev Out (n : ℕ) := ℕ × List (Block n) × Family n

private def state (x : Out n) : Config n := (x.2.1.toFinset, x.2.2)

private def joinOut (x y : Out n) : Out n :=
  (x.1 + y.1, x.2.1 ++ y.2.1, x.2.2 ∪ y.2.2)

private theorem state_join (x y : Out n) : state (joinOut x y) = state x ⊔ state y := by
  simp [state, joinOut, Prod.mk_sup_mk]

private structure Valid (z : Block n) (x : Out n) : Prop where
  pos : 0 < x.1
  len : x.2.1.length = x.1
  good : GoodBlocks x.2.1
  sub : ∀ b ∈ x.2.1, b ⊆ z
  seen : x.2.1.toFinset ⊆ x.2.2

private theorem Valid.start_eq {z : Block n} {x : Out n} (h : Valid z x) :
    start x.2.1 x.2.2 = state x := by simp only [start, state, union_eq_left.mpr h.seen]

private theorem Valid.join {z w : Block n} {x y : Out n} (hx : Valid z x) (hy : Valid w y)
    (hd : Disjoint z w) : Valid (z ∪ w) (joinOut x y) := by
  refine ⟨Nat.add_pos_left hx.pos _, by simp [joinOut, hx.len, hy.len], ⟨?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_append.mpr ⟨hx.good.1, hy.good.1, fun a ha b hb =>
      hd.mono (hx.sub a ha) (hy.sub b hb)⟩
  · intro b hb
    exact (List.mem_append.mp hb).elim (hx.good.2 b) (hy.good.2 b)
  · intro b hb
    exact (List.mem_append.mp hb).elim (fun h => (hx.sub b h).trans subset_union_left)
      (fun h => (hy.sub b h).trans subset_union_right)
  · simp only [joinOut, List.toFinset_append]
    exact union_subset_union hx.seen hy.seen

private theorem merge_sub {z : Block n} (hg : GoodBlocks bs) (hl : bs.length = m)
    (hz : ∀ b ∈ bs, b ⊆ z) (h : RankedHistory m) {r : ℕ} (hr : r < m) :
    GoodBlocks (mergeAlong bs h r) ∧ (mergeAlong bs h r).length = m - r ∧
      ∀ b ∈ mergeAlong bs h r, b ⊆ z := by
  induction r generalizing bs m with
  | zero => rw [mergeAlong_zero]; exact ⟨hg, hl, hz⟩
  | succ r ih =>
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    rw [mergeAlong_succ, show l + 2 - (r + 1) = l + 1 - r by omega]
    obtain ⟨hg', hl'⟩ := merge_ok hg hl (historyEquiv l h).1
    refine ih hg' hl' ?_ _ (by omega)
    obtain ⟨a, b, -, -, R, p, p'⟩ := mergeQ_perm (historyEquiv l h).1 hl
    intro c hc
    rcases List.mem_cons.mp (p'.subset hc) with rfl | hc
    · exact union_subset (hz _ (by simp)) (hz _ (by simp))
    · exact hz _ (p.symm.subset (by simp [hc]))

private def branch (t : ℝ) (x : Out n) : Expect (Out n) :=
  fun k => branchStep t x.1 x.2.1 x.2.2 fun j bs A => k (j, bs, A)

private theorem branch_combo {z : Block n} {x : Out n} (hx : Valid z x) (t : ℝ) :
    Combo (Valid z) (branch t x) := by
  unfold branch branchStep
  refine .sum _ (fun j => tavareProb x.1 j t) (fun j k => ∫ h, k (j, mergeAlong x.2.1 h
    (x.1 - j), x.2.2 ∪ cladesAlong x.2.1 h (x.1 - j)) ∂randomJoining x.1) ?_
  intro j hj
  have := mem_Icc.mp hj
  let outcome := fun h : RankedHistory x.1 => (j, mergeAlong x.2.1 h (x.1 - j),
    x.2.2 ∪ cladesAlong x.2.1 h (x.1 - j))
  simp only [integral_randomJoining, div_eq_inv_mul, mul_sum]
  refine .sum univ (fun _ => (∏ k ∈ Icc 2 x.1, (k.choose 2 : ℝ))⁻¹)
    (fun h k => k (outcome h)) fun h _ => .pure _ ?_
  obtain ⟨hg, hl, hs⟩ := merge_sub hx.good hx.len hx.sub h (r := x.1 - j) (by omega)
  refine ⟨this.1, hl.trans (Nat.sub_sub_self this.2), hg, hs, ?_⟩
  exact fun b hb => mem_union_right _ (mem_biUnion.mpr ⟨x.1 - j, mem_range.mpr (by omega), hb⟩)

private def Proper : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r _ => Proper l ∧ Proper r ∧ Disjoint l.taxa r.taxa

private def exit (T : SpeciesTree n) : Expect (Out n) :=
  fun k => exitLaw T fun m bs A => k (m, bs, A)

private theorem exit_node (l r : SpeciesTree n) (t : ℝ) (k : Out n → ℝ) :
    exit (.node l r t) k = exit l fun x => exit r fun y => branch t (joinOut x y) k := by
  rw [exit, exitLaw]; rfl

private theorem exit_combo {T : SpeciesTree n} (ht : Proper T) : Combo (Valid T.taxa) (exit T) := by
  induction T with
  | leaf i =>
    rw [show exit (.leaf i) = fun k => k (1, [{i}], {{i}}) by funext; simp [exit, exitLaw]]
    exact .pure _ ⟨Nat.zero_lt_one, rfl, by simp [GoodBlocks], by simp [SpeciesTree.taxa], by simp⟩
  | node l r t il ir =>
    obtain ⟨hl, hr, hd⟩ := ht
    rw [funext (exit_node l r t)]
    exact (il hl).bind fun x hx => (ir hr).bind fun y hy => branch_combo (hx.join hy hd) t

private abbrev Tip (n : ℕ) := SpeciesTree n × ℝ

private def pop (x : Tip n) := x.1.taxa

private def stem (u : ℝ) (x : Tip n) := withStem (u - x.2) x.1

private def single (x : Tip n) (u : ℝ) : Expect (Config n) :=
  fun k => exit (stem u x) fun y => k (state y)

private theorem stem_taxa (u : ℝ) (x : Tip n) : (stem u x).taxa = pop x := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

private theorem stem_proper {x : Tip n} (hx : Proper x.1) (u : ℝ) : Proper (stem u x) := by
  rcases x with ⟨_ | _, _⟩ <;> exact hx

private theorem single_deriv {x : Tip n} (hx : Proper x.1) (k : Pay n) (t : ℝ) :
    HasDerivAt (fun u => single x u k) (single x t (freeGen k)) t := by
  rcases x with ⟨T, b⟩
  cases T with
  | leaf i =>
    simp only [single, stem, withStem, exit, exitLaw, freeGen, state, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, powersetCard_eq_empty.mpr (by simp :
        ({{i}} : Family n).card < 2), sum_empty]
    exact hasDerivAt_const _ _
  | node l r v =>
    obtain ⟨hl, hr, hd⟩ := hx
    simp only [single, stem, withStem, exit_node]
    apply (exit_combo hl).deriv
    intro a ha
    apply (exit_combo hr).deriv
    intro c hc
    have hg := ha.join hc hd
    simp only [branch, state, branch_eq hg.good hg.len]
    exact HasDerivAt.comp_sub_const t b (flow_deriv hg.good hg.len _ k (t - b))

private structure Supported (P : List (Block n)) (s : Config n) : Prop where
  fits : allowed P s
  ne : ∀ b ∈ s.1, b.Nonempty
  seen : s.1 ⊆ s.2

private theorem single_combo {x : Tip n} (hx : Proper x.1) (t : ℝ) :
    Combo (Supported [pop x]) (single x t) := by
  have h := exit_combo (stem_proper hx t)
  rw [stem_taxa] at h
  refine h.bind (f := fun y k => k (state y)) fun y hy => .pure _ ⟨?_, ?_, hy.seen⟩
  · exact fun b hb => ⟨_, List.mem_cons_self, hy.sub b (List.mem_toFinset.mp hb)⟩
  · exact fun b hb => hy.good.2 b (List.mem_toFinset.mp hb)

variable {P : List (Block n)} {z : Block n} {s t : Config n}

private theorem Supported.join (hs : Supported [z] s) (ht : Supported P t) :
    Supported (z :: P) (s ⊔ t) := by
  refine ⟨?_, fun b hb => (mem_union.mp hb).elim (hs.ne b) (ht.ne b),
    union_subset_union hs.seen ht.seen⟩
  intro b hb
  rcases mem_union.mp hb with hb | hb
  · obtain ⟨w, hw, h⟩ := hs.fits _ hb
    exact ⟨w, List.mem_cons.mpr (.inl (List.mem_singleton.mp hw)), h⟩
  · obtain ⟨w, hw, h⟩ := ht.fits _ hb
    exact ⟨w, List.mem_cons_of_mem _ hw, h⟩

private def inside (s : Config n) (w : Block n) := s.1.filter (· ⊆ w)

private theorem split_inside (hs : Supported [z] s) (ht : Supported P t)
    (hd : ∀ w ∈ P, Disjoint z w) :
    inside (s ⊔ t) z = s.1 ∧ (∀ w ∈ P, inside (s ⊔ t) w = inside t w) ∧ Disjoint s.1 t.1 := by
  have hz (b : Block n) (hb : b ∈ s.1) : b ⊆ z := by
    obtain ⟨w, hw, h⟩ := hs.fits b hb
    rwa [List.mem_singleton.mp hw] at h
  have hn (b : Block n) (hb : b ∈ t.1) : ¬b ⊆ z := by
    obtain ⟨w, hw, h⟩ := ht.fits b hb
    obtain ⟨i, hi⟩ := ht.ne b hb
    exact fun he => disjoint_left.mp (hd w hw) (he hi) (h hi)
  refine ⟨?_, ?_, disjoint_left.mpr fun _ hb hb' => hn _ hb' (hz _ hb)⟩
  · ext b
    change b ∈ (s.1 ∪ t.1).filter (· ⊆ z) ↔ _
    rw [mem_filter, mem_union]
    exact ⟨fun ⟨h, he⟩ => h.resolve_right (fun ht => hn b ht he), fun h => ⟨.inl h, hz b h⟩⟩
  · intro w hw
    ext b
    change b ∈ (s.1 ∪ t.1).filter (· ⊆ w) ↔ _
    simp only [inside, mem_filter, mem_union]
    refine ⟨fun ⟨h, he⟩ => ⟨h.resolve_left ?_, he⟩, fun h => ⟨.inr h.1, h.2⟩⟩
    intro hb
    obtain ⟨i, hi⟩ := hs.ne b hb
    exact disjoint_left.mp (hd w hw) (hz b hb hi) (he hi)

open scoped Classical in
private def moves (P : List (Block n)) (s : Config n) :=
  (s.1.powersetCard 2).filter fun p => allowed P (jump s p)

private theorem mem_moves (h : Supported P s) (p : Family n) :
    p ∈ moves P s ↔ p.card = 2 ∧ ∃ w ∈ P, p ⊆ inside s w := by
  simp only [moves, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hp, hc⟩, ha⟩
    obtain ⟨w, hw, hs⟩ := ha _ (mem_insert_self _ _)
    exact ⟨hc, w, hw, fun b hb => mem_filter.mpr ⟨hp hb, biUnion_subset.mp hs b hb⟩⟩
  · rintro ⟨hc, w, hw, hp⟩
    refine ⟨⟨hp.trans (filter_subset _ _), hc⟩, ?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨w, hw, biUnion_subset.mpr fun a ha => (mem_filter.mp (hp ha)).2⟩
    · exact h.fits b (mem_sdiff.mp hb).1

private theorem jump_sup {p : Family n} (hp : p ⊆ s.1) (hd : Disjoint s.1 t.1)
    (ht : t.1 ⊆ t.2) : jump (s ⊔ t) p = jump s p ⊔ t := by
  have h := disjoint_left.mp (hd.mono_left hp)
  apply Prod.ext <;> ext b <;>
    simp only [jump, Prod.fst_sup, Prod.snd_sup, mem_union, mem_insert, mem_sdiff]
  · grind
  · have h' : b ∈ t.1 → b ∈ t.2 := fun hb => ht hb
    grind

private theorem gen_split (hs : Supported [z] s) (ht : Supported P t)
    (hd : ∀ w ∈ P, Disjoint z w) (k : Pay n) :
    gen (z :: P) k (s ⊔ t) = freeGen (fun u => k (u ⊔ t)) s + gen P (fun v => k (s ⊔ v)) t := by
  classical
  obtain ⟨hz, hw, hst⟩ := split_inside hs ht hd
  have eq : moves (z :: P) (s ⊔ t) = s.1.powersetCard 2 ∪ moves P t := by
    ext p
    rw [mem_moves (hs.join ht), mem_union, mem_powersetCard, mem_moves ht]
    simp only [List.mem_cons, exists_eq_or_imp, hz]
    constructor
    · rintro ⟨hc, hp | ⟨w, h, hp⟩⟩
      · exact .inl ⟨hp, hc⟩
      · exact .inr ⟨hc, w, h, by rwa [hw w h] at hp⟩
    · rintro (⟨hp, hc⟩ | ⟨hc, w, h, hp⟩)
      · exact ⟨hc, .inl hp⟩
      · exact ⟨hc, .inr ⟨w, h, by rwa [hw w h]⟩⟩
  have dis : Disjoint (s.1.powersetCard 2) (moves P t) := by
    refine disjoint_left.mpr fun p h h' => ?_
    obtain ⟨hp, hc⟩ := mem_powersetCard.mp h
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < p.card by omega)
    exact disjoint_left.mp hst (hp hb) ((mem_powersetCard.mp (mem_filter.mp h').1).1 hb)
  have r : rate (z :: P) (s ⊔ t) = s.1.card.choose 2 + rate P t := by
    change ((z :: P).map fun w => (inside (s ⊔ t) w).card.choose 2).sum = _
    rw [List.map_cons, List.sum_cons, hz]
    congr 2
    exact List.map_congr_left fun w h => by rw [hw w h]; rfl
  have g (Q : List (Block n)) (u : Config n) (f : Pay n) :
      gen Q f u = (∑ p ∈ moves Q u, f (jump u p)) - (rate Q u : ℝ) * f u := by
    simp only [gen, moves, sum_filter]
  rw [g, g, eq, sum_union dis, r, Nat.cast_add, freeGen, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_powersetCard]
  have l := sum_congr (s₁ := s.1.powersetCard 2) rfl (fun p hp =>
    congrArg k (jump_sup (mem_powersetCard.mp hp).1 hst ht.seen))
  have u := sum_congr (s₁ := moves P t) rfl (fun p hp => congrArg k (show
      jump (s ⊔ t) p = s ⊔ jump t p by
    rw [sup_comm s t, jump_sup (mem_powersetCard.mp (mem_filter.mp hp).1).1 hst.symm hs.seen,
      sup_comm]))
  rw [l, u]
  ring

private def forest : List (Tip n) → ℝ → Expect (Config n)
  | [], _ => fun k => k ⊥
  | x :: xs, u => fun k => single x u fun s => forest xs u fun t => k (s ⊔ t)

private def Sound (xs : List (Tip n)) : Prop :=
  (∀ x ∈ xs, Proper x.1) ∧ (xs.map pop).Pairwise Disjoint

private theorem sound_cons {x : Tip n} {xs : List (Tip n)} :
    Sound (x :: xs) ↔ Proper x.1 ∧ (∀ z ∈ xs.map pop, Disjoint (pop x) z) ∧ Sound xs := by
  simp only [Sound, List.mem_cons, forall_eq_or_imp, List.map_cons, List.pairwise_cons]
  tauto

private theorem forest_combo {xs : List (Tip n)} (h : Sound xs) (u : ℝ) :
    Combo (Supported (xs.map pop)) (forest xs u) := by
  induction xs with
  | nil =>
    rw [forest]
    exact .pure _ ⟨by simp [allowed], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, _, hr⟩ := sound_cons.mp h
    rw [forest]
    exact (single_combo hx u).bind fun s hs => (ih hr).bind fun t ht => .pure _ (hs.join ht)

private theorem free_swap {L : Expect (Config n)} {R : Config n → Prop} (h : Combo R L)
    (s : Config n) (k : Pay n) :
    freeGen (fun a => L fun b => k (a ⊔ b)) s = L fun b => freeGen (fun a => k (a ⊔ b)) s := by
  induction h with
  | pure => rfl
  | sum r w g _ ih =>
    dsimp only
    simp only [freeGen, ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have e := ih i hi
    unfold freeGen at e
    rw [← e, mul_sum]
    simp only [mul_sub]

private theorem forest_deriv {xs : List (Tip n)} (h : Sound xs) (k : Pay n) (u : ℝ) :
    HasDerivAt (fun v => forest xs v k) (forest xs u (gen (xs.map pop) k)) u := by
  induction xs generalizing k with
  | nil =>
    simp only [forest, List.map_nil]
    have empty : ((⊥ : Config n).1.powersetCard 2) = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp only [gen, rate, empty, sum_empty, List.map_nil, List.sum_nil, Nat.cast_zero,
      zero_mul, sub_zero]
    exact hasDerivAt_const _ _
  | cons x xs ih =>
    obtain ⟨hx, hd, hr⟩ := sound_cons.mp h
    let f := fun v s => forest xs v fun b => k (s ⊔ b)
    let g := fun s => forest xs u (gen (xs.map pop) fun b => k (s ⊔ b))
    have d : ∀ s, HasDerivAt (fun v => f v s) (g s) u := fun _ => ih hr _
    have e := Combo.product (single_combo hx) (L := fun l => single x u (freeGen l))
      (fun l => single_deriv hx l u) d
    refine e.congr_deriv ?_
    rw [← (single_combo hx u).add]
    simp only [forest, List.map_cons]
    refine (single_combo hx u).congr fun s hs => ?_
    have hc := forest_combo hr u
    dsimp only [f, g]
    rw [free_swap hc, ← hc.add]
    exact hc.congr fun t ht => (gen_split hs ht hd k).symm

-- Move the cut from the bottom of the epoch to its top. The derivative from the
-- branches cancels the derivative from the remaining time in the backward solution.
private theorem transfer {xs : List (Tip n)} (h : Sound xs) (k : Pay n) (a b : ℝ) :
    forest xs a (evolve (xs.map pop) (b - a) k) = forest xs b k := by
  let P := xs.map pop
  let f := fun u => evolve P (b - u) k
  have d (u : ℝ) : HasDerivAt (fun v => forest xs v (f v)) 0 u := by
    have dd (s) : HasDerivAt (fun v => f v s) ((-gen P (f u)) s) u :=
      HasDerivAt.comp_const_sub b u (evolve_deriv P k s (b - u))
    refine (Combo.product (forest_combo h) (L := fun l => forest xs u (gen P l))
      (fun l => forest_deriv h l u) dd).congr_deriv ?_
    rw [← (forest_combo h u).add]
    have hz : forest xs u (fun _ => 0) = 0 := by
      have hh := (forest_combo h u).add (fun _ => 0) (fun _ => 0)
      simp only [add_zero] at hh
      exact (add_eq_left.mp hh.symm)
    simpa using hz
  have c := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) a b
  simpa only [f, P, sub_self, evolve_zero] using c

private theorem forest_perm {xs ys : List (Tip n)} (e : xs.Perm ys)
    (h : ∀ x ∈ xs, Proper x.1) (u : ℝ) (k : Pay n) : forest xs u k = forest ys u k := by
  induction e generalizing k with
  | nil => rfl
  | cons x e ih =>
    simp only [forest]
    exact congrArg (single x u) (funext fun s => ih (fun y hy => h y (by simp [hy])) _)
  | swap x y l =>
    simp only [forest]
    have hx := single_combo (x := x) (h x (by simp)) u
    have hy := single_combo (x := y) (h y (by simp)) u
    rw [hy.swap hx (fun b a => forest l u fun c => k (b ⊔ (a ⊔ c)))]
    simp only [sup_left_comm]
  | trans e _ i j => exact (i h _).trans (j (fun x hx => h x (e.symm.subset hx)) _)

/-! ### Moving the cut across species divergences -/

private def birth (a : ℝ) (x y : Tip n) : Tip n := (.node (stem a x) (stem a y) 0, a)

private theorem pop_birth (a : ℝ) (x y : Tip n) : pop (birth a x y) = pop x ∪ pop y := by
  change (stem a x).taxa ∪ (stem a y).taxa = _
  rw [stem_taxa, stem_taxa]

private theorem at_birth {x y : Tip n} (hx : Proper x.1) (hy : Proper y.1)
    (hd : Disjoint (pop x) (pop y)) (a : ℝ) (k : Pay n) :
    single (birth a x y) a k = single x a fun s => single y a fun t => k (s ⊔ t) := by
  simp only [single, birth, stem, withStem, sub_self, exit_node]
  have l := exit_combo (stem_proper hx a)
  have r := exit_combo (stem_proper hy a)
  rw [stem_taxa] at l r
  refine l.congr fun b hb => r.congr fun c hc => ?_
  have hj := hb.join hc hd
  change branchStep 0 (joinOut b c).1 (joinOut b c).2.1 (joinOut b c).2.2
    (fun _ bs A => k (bs.toFinset, A)) = _
  rw [branch_eq hj.good hj.len, flow_zero hj.pos, hj.start_eq, state_join]

private theorem Sound.perm {xs ys : List (Tip n)} (h : Sound xs) (e : xs.Perm ys) : Sound ys :=
  ⟨fun _ hy => h.1 _ (e.symm.subset hy), ((e.map pop).pairwise_iff (fun d => d.symm)).mp h.2⟩

private theorem forest_birth {xs ys : List (Tip n)} {x y : Tip n} {R : List (Tip n)}
    {a : ℝ} (hx : Sound xs) (e : xs.Perm (x :: y :: R)) (e' : ys.Perm (birth a x y :: R)) :
    Sound ys ∧ ∀ k, forest ys a k = forest xs a k := by
  obtain ⟨h, d, rest⟩ := sound_cons.mp (hx.perm e)
  obtain ⟨h', d', hr⟩ := sound_cons.mp rest
  have hd := d (pop y) (by simp)
  have hs : Sound (birth a x y :: R) := by
    refine sound_cons.mpr ⟨⟨stem_proper h _, stem_proper h' _, ?_⟩, ?_, hr⟩
    · rwa [stem_taxa, stem_taxa]
    · intro z hz
      rw [pop_birth]
      exact disjoint_union_left.mpr ⟨d _ (List.mem_cons_of_mem _ hz), d' _ hz⟩
  refine ⟨hs.perm e'.symm, fun k => ?_⟩
  rw [forest_perm e hx.1, ← forest_perm e'.symm hs.1]
  simp only [forest, at_birth h h' hd, sup_assoc]

private def initial (n : ℕ) : List (Tip n) :=
  (List.finRange n).map fun i => (.leaf i, 0)

private def dummy (hn : 0 < n) : Tip n := (.leaf ⟨0, hn⟩, 0)

/-- The first `r` species mergers (or all if fewer) in the fold of `DatedTree.toSpeciesTree`,
retaining the whole forest. Adapted from `Domains.Biology.PopulationGenetics.RankedGeneTree`;
`tips_ok` identifies the ordered population list with `blocksAfter` for `r ≤ n - 1`. -/
private def tips (S : DatedTree n) (hn : 0 < n) (r : ℕ) : List (Tip n) :=
  ((List.finRange (n - 1)).take r).foldl (fun xs i =>
    let p := (S.history i).1.map Fin.valEmbedding
    let a := p.min.getD 0
    let b := p.max.getD 0
    (xs.set a (birth (S.age i) (xs.getD a (dummy hn)) (xs.getD b (dummy hn)))).eraseIdx b)
    (initial n)

private theorem tips_step (S : DatedTree n) (hn : 0 < n) (r : ℕ) (hr : r < n - 1)
    (hl : (tips S hn r).length = n - r) :
    (tips S hn (r + 1)).map pop = mergeQ (S.history ⟨r, hr⟩) ((tips S hn r).map pop) ∧
    ∃ x y R, (tips S hn r).Perm (x :: y :: R) ∧
      (tips S hn (r + 1)).Perm (birth (S.age ⟨r, hr⟩) x y :: R) := by
  let i : Fin (n - 1) := ⟨r, hr⟩
  obtain ⟨a, b, hab, -, ha, hb⟩ := pair_min_max (S.history i)
  let xs := tips S hn r
  have ha' : a.val < xs.length := hl.symm ▸ a.isLt
  have hb' : b.val < xs.length := hl.symm ▸ b.isLt
  have step : tips S hn (r + 1) =
      (xs.set a.val (birth (S.age i) xs[a.val] xs[b.val])).eraseIdx b.val := by
    conv_lhs =>
      unfold tips
      rw [List.take_succ_eq_append_getElem (by simpa using hr), List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.getElem_finRange]
    let p := (S.history i).1.map Fin.valEmbedding
    let j := p.min.getD 0
    let k := p.max.getD 0
    change (xs.set j (birth (S.age i) (xs.getD j (dummy hn)) (xs.getD k (dummy hn)))).eraseIdx k = _
    dsimp only [j, k, p]
    rw [ha, hb, List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb']
  rw [step]
  refine ⟨?_, _, _, replacePair_perm (bs := xs) (show a.val < b.val from hab) hb' _⟩
  change _ = mergeQ (S.history i) (xs.map pop)
  rw [mergeQ, ha, hb, mergeBlocks, ← List.eraseIdx_map, List.map_set, pop_birth,
    List.getD_eq_getElem _ _ (by simpa using ha'), List.getD_eq_getElem _ _ (by simpa using hb'),
    List.getElem_map, List.getElem_map]

private theorem tips_ok (S : DatedTree n) (hn : 0 < n) (r : ℕ) (hr : r ≤ n - 1) :
    Sound (tips S hn r) ∧ (tips S hn r).length = n - r ∧
      (tips S hn r).map pop = blocksAfter S.history r := by
  induction r with
  | zero =>
    simp only [tips, List.take_zero, List.foldl_nil, initial, List.length_map, List.length_finRange,
      Nat.sub_zero, blocksAfter, List.map_map, true_and]
    refine ⟨?_, ?_⟩
    · constructor
      · intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        trivial
      · rw [List.pairwise_map, List.pairwise_map]
        exact (List.nodup_finRange n).imp fun hij => disjoint_singleton.mpr hij
    · rfl
  | succ r ih =>
    obtain ⟨h, hl, he⟩ := ih (by omega)
    obtain ⟨hp, x, y, R, e, e'⟩ := tips_step S hn r (by omega) hl
    refine ⟨(forest_birth h e e').1, ?_, ?_⟩
    · have := e.length_eq
      have := e'.length_eq
      simp only [List.length_cons] at *
      omega
    · rw [hp, he, blocksAfter_step S.history r (by omega)]
      rfl

private theorem cut_step (S : DatedTree n) (hn : 0 < n) {r : ℕ} (hr : r < n - 1) (k : Pay n) :
    forest (tips S hn r) (S.age ⟨r, hr⟩) k = forest (tips S hn (r + 1)) (S.age ⟨r, hr⟩) k := by
  obtain ⟨h, hl, _⟩ := tips_ok S hn r hr.le
  obtain ⟨_, x, y, R, e, e'⟩ := tips_step S hn r hr hl
  exact ((forest_birth h e e').2 k).symm

private theorem root_pair {x y : Tip n} (h : Sound [x, y]) (u : ℝ) (U : Family n) :
    forest [x, y] u (value U []) =
      geneTreeProb (.node (stem u x) (stem u y) 0) (· = U) := by
  obtain ⟨hx, hd, h'⟩ := sound_cons.mp h
  have hy := (sound_cons.mp h').1
  have l := exit_combo (stem_proper hx u)
  have r := exit_combo (stem_proper hy u)
  rw [stem_taxa] at l r
  simp only [forest, sup_bot_eq, single, geneTreeProb]
  apply l.congr (g := fun a => exit (stem u y) fun b =>
    ∫ h, (if a.2.2 ∪ b.2.2 ∪ cladesAlong (a.2.1 ++ b.2.1) h (a.1 + b.1 - 1) = U then 1 else 0)
      ∂randomJoining (a.1 + b.1))
  intro a ha
  refine r.congr fun b hb => ?_
  have hj := ha.join hb (hd (pop y) (by simp))
  have size : (state (joinOut a b)).1.card = (joinOut a b).1 :=
    (List.toFinset_card_of_nodup (nodup_of_inv hj.good)).trans hj.len
  simp only [← state_join, value, size]
  rw [← hj.start_eq, sample_eq hj.good hj.len _ _ (by have := hj.pos; omega)]
  rfl

private theorem root_cut (S : DatedTree n) (hn : 2 ≤ n) (U : Family n) (h : 0 < n) :
    forest (tips S h (n - 2)) (S.age ⟨n - 2, by omega⟩) (value U []) =
      geneTreeProb (S.toSpeciesTree h) (· = U) := by
  obtain ⟨hs, hl, _⟩ := tips_ok S h (n - 2) (by omega)
  obtain ⟨_, x, y, R, e, e'⟩ := tips_step S h (n - 2) (by omega) hl
  have nil : R = [] := by
    have := e.length_eq
    simp only [List.length_cons] at this
    exact List.length_eq_zero_iff.mp (by omega)
  subst R
  rw [show n - 2 + 1 = n - 1 by omega] at e'
  have last : tips S h (n - 1) = [birth (S.age ⟨n - 2, by omega⟩) x y] := by simpa using e'
  have eq : S.toSpeciesTree h = ((tips S h (n - 1)).getD 0 (dummy h)).1 := by
    rw [tips, List.take_of_length_le (by simp)]
    rfl
  rw [forest_perm e hs.1, root_pair (hs.perm e), eq, last]
  rfl

private def epochs (S : DatedTree n) := (List.finRange (n - 2)).map (epoch S)

private theorem cut_eq (S : DatedTree n) (hn : 2 ≤ n) (U : Family n) (h : 0 < n)
    (r : ℕ) (hr : r ≤ n - 2) :
    forest (tips S h r) (S.age ⟨r, by omega⟩) (value U ((epochs S).drop r)) =
      geneTreeProb (S.toSpeciesTree h) (· = U) := by
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [List.drop_eq_nil_of_le (by simp [epochs])]
    exact root_cut S hn U h
  | of_succ r hr ih =>
    have he : (epochs S).drop r =
        (blocksAfter S.history (r + 1), S.age ⟨r + 1, by omega⟩ - S.age ⟨r, by omega⟩) ::
          (epochs S).drop (r + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa [epochs] using hr)]
      simp [epochs, epoch]
    obtain ⟨hs, _, hp⟩ := tips_ok S h (r + 1) (by omega)
    rw [cut_step S h (by omega), he, value, ← hp, transfer hs]
    exact ih

private theorem initial_eq (l : List (Fin n)) (u : ℝ) (k : Pay n) :
    forest (l.map fun i => (.leaf i, 0)) u k = k (start (l.map fun i => {i}) ∅) := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, forest, single, exit, stem, withStem, exitLaw, ih]
    simp [state, start, Prod.mk_sup_mk]

private theorem initial_ranked (hn : 0 < n) (U : Family n) (es : Epochs n) :
    value U es (start ((List.finRange n).map fun i => {i}) ∅) =
      ∑ G ∈ rankings n U, pathSum G (rootSuffix n) es 0 := by
  have e : Extends 0 ((List.finRange n).map fun i => {i}) ∅ (id : RankedHistory n → _) := by
    refine ⟨rfl, hn, by simp, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_finRange n).imp fun h => disjoint_singleton.mpr h
    · simp
    · intro G i; rw [Nat.zero_add]; rfl
    · intro G; simp only [id, topology_eq_cladesAlong, atStep, empty_union]
  rw [← ranked_eq U es e, rankings, sum_filter]
  simp [ranked, weight]

/-- For a dated tree on $n\ge2$ leaves and any family $U$ of clades,
the branchwise multispecies-coalescent probability of $U$ is
$\sum_{G:H(G)=U}P(G\mid S)$, summing ranked path probabilities over histories that forget to
exactly $U$ (Remark 6). An unrealized family has an empty sum. -/
public theorem unranked_eq_sum (S : DatedTree n) (hn : 2 ≤ n) (U : Finset (Finset (Fin n))) :
    geneTreeProb (S.toSpeciesTree (Nat.lt_of_lt_of_le Nat.zero_lt_two hn)) (· = U) =
      ∑ G ∈ rankings n U, rankedProbability S G := by
  rw [← cut_eq S hn U _ 0 (by omega), List.drop_zero]
  simp only [tips, List.take_zero, List.foldl_nil, initial, initial_eq]
  rw [initial_ranked (by omega)]
  rfl

end Domains.Biology.PopulationGenetics.RankedGeneTree
