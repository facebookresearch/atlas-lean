/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Combinatorics.Enumerative.PermutationInversions
public import Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLossBasis

/-!
# The number of steps of bounded width

Following M. Bouvel and D. Rossin, Theoretical Computer Science 410 (2009) (arXiv:0801.2524),
Section 3, this file bounds the number of steps of width at most `K` needed to obtain a permutation
of `n` entries from the identity, for `2 ≤ K`.

* **Lower bounds** (Propositions 22 and 23). A step of width `w` creates at most `w ^ 2 / 4`
  inversions, and the permutations of `Fin n` have `n (n - 1) / 4` inversions on average, so on
  average at least `n (n - 1) / K ^ 2` steps are needed. A step of width at most `K` is a
  whole-genome step, so `⌈log₂ (des σ + 1)⌉` steps are needed to obtain `σ`; a permutation and its
  complement have `n - 1` descents together, so on average at least `⌈log₂ (⌊n / 2⌋ + 1)⌉ / 2`
  steps are needed.
* **Upper bound** (Proposition 20). With blocks of `m = ⌊K / 2⌋` positions, a scenario moves the
  genes of the first block of `σ` to the front by sweeping windows of width `2 m` from the right,
  each step carrying them `m` positions to the left, then arranges them by whole-genome steps inside
  the block, and does the same with the remaining genes. This takes at most
  `(⌊n / m⌋ + 1) (⌊n / m⌋ + 1 + ⌈log₂ m⌉)` steps.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)
open Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss
open Excluded

/-- **Number of steps of bounded width.** For a permutation $\sigma$ of $\{0, \dots, n - 1\}$, the
least number of tandem duplication–random loss steps of width at most $K$ that lead from the
identity genome to the one-line notation of $\sigma$.

Allowing every $K$ is introduced here; the page's $K$ is at least $2$. When no number of such
steps leads to $\sigma$, the value is $0$.

Source: as defined on the repository page `tandem-duplication-random-loss-with-bounded-width.md`
in the folder `permutation-classes-from-genome-rearrangement-operations/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`, which credits [M. Bouvel and
D. Rossin, *A variant of the tandem duplication - random loss model of genome
rearrangement*][bouvel2008variant] (Section 2.1 (whole-genome theorem and its pattern class),
Section 2.2 (one-step basis $\{321,3142,2143\}\cup D$), Section 2.3 (finite basis of size bound
$(Kp+2)^2-2$), Section 3 (upper and lower bounds on the number of steps: Algorithm 2 and
Propositions 20 to 23)) (not read; unverified). -/
noncomputable def widthDistance (K : ℕ∞) {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  sInf {k | WidthObtainable K n k (List.ofFn σ)}

namespace Steps

/-! ### Inversions created by a step -/

-- A step of width `w` creates at most `w ^ 2 / 4` inversions.
theorem four_mul_listInv_step (A W B : List ℕ) (keep : ℕ → Bool) :
    4 * listInv (A ++ (W.filter keep ++ W.filter fun x => !keep x) ++ B) ≤
      4 * listInv (A ++ W ++ B) + W.length ^ 2 := by
  set Wk := W.filter keep
  set Wn := W.filter fun x => !keep x
  have hS : (Wk ++ Wn).Perm W := List.filter_append_perm keep W
  have hlen : Wk.length + Wn.length = W.length := by
    rw [← List.length_append, hS.length_eq]
  have e1 := listInv_append (A ++ (Wk ++ Wn)) B
  have e2 := listInv_append A (Wk ++ Wn)
  have e3 := listInv_append (A ++ W) B
  have e4 := listInv_append A W
  have e5 := listInv_append Wk Wn
  have c1 := listCrossInv_perm_right A hS
  have c2 := listCrossInv_perm_left (hS.append_left A) B
  have hf := listInv_filter_add_le W keep
  have hc := listCrossInv_le Wk Wn
  have hsq : 4 * (Wk.length * Wn.length) ≤ W.length ^ 2 := by
    rw [← hlen]
    nlinarith [sq_nonneg ((Wk.length : ℤ) - Wn.length)]
  rw [e1, e2, e5, c1, c2, e3, e4]
  nlinarith

theorem four_mul_listInv_le_of_reach {K : ℕ} :
    ∀ {k : ℕ} {g h : List ℕ}, Reach (K : ℕ∞) k g h → 4 * listInv h ≤ 4 * listInv g + k * K ^ 2
  | 0, _, _, hr => by
    have : _ = _ := hr
    subst this
    simp
  | k + 1, _, _, ⟨m, hr, A, W, B, keep, hm, hw, hh⟩ => by
    have ih := four_mul_listInv_le_of_reach hr
    have hw' : W.length ≤ K := by exact_mod_cast hw
    have hstep := four_mul_listInv_step A W B keep
    rw [← hm, ← hh] at hstep
    have : W.length ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hw' 2
    nlinarith

-- A permutation obtainable in `k` steps of width at most `K` has at most `k K ^ 2 / 4` inversions.
theorem four_mul_permInversionCount_le {K n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : WidthObtainable K n k (List.ofFn σ)) : 4 * permInversionCount σ ≤ k * K ^ 2 := by
  have := four_mul_listInv_le_of_reach ((widthObtainable_iff_reach_vals σ).1 h)
  rwa [show listInv (vals σ) = permInversionCount σ from listInv_map_val_ofFn σ,
    listInv_eq_zero_of_pairwise List.pairwise_lt_range, mul_zero, zero_add] at this

/-! ### A scenario that moves blocks to the front -/

section Scenario

variable {α : Type*}

-- Whole-genome steps on a genome of at most `K` genes are steps of width at most `K`.
theorem reach_of_obtainable {K n : ℕ} (hn : n ≤ K) :
    ∀ {k : ℕ} {h : List (Fin n)}, Obtainable n k h → Reach (K : ℕ∞) k (List.finRange n) h
  | 0, _, ho => ho.symm
  | k + 1, _, ⟨g, ho, hs⟩ => by
    have hr := reach_of_obtainable hn ho
    refine ⟨g, hr, isWindowStep_of_isStep ?_ hs⟩
    rw [hr.perm.length_eq, List.length_finRange]
    exact_mod_cast hn

-- A rearrangement of a list of at most `K` distinct genes takes at most `⌈log₂ (length)⌉` steps of
-- width at most `K`.
theorem exists_reach_arrange {K : ℕ} {l l' : List α} (hnd : l.Nodup) (hp : l'.Perm l)
    (hK : l.length ≤ K) : ∃ k ≤ Nat.clog 2 l.length, Reach (K : ℕ∞) k l l' := by
  classical
  have hlen : l'.length = l.length := hp.length_eq
  have hnd' : l'.Nodup := hp.nodup_iff.2 hnd
  have hmem : ∀ i : Fin l.length, l'[i.val]'(by omega) ∈ l := fun i =>
    hp.subset (List.getElem_mem _)
  let f : Fin l.length → Fin l.length := fun i =>
    ⟨l.idxOf (l'[i.val]'(by omega)), List.idxOf_lt_length_of_mem (hmem i)⟩
  have hf : Function.Injective f := by
    intro i j h
    have h1 : l.idxOf (l'[i.val]'(by omega)) = l.idxOf (l'[j.val]'(by omega)) := congrArg Fin.val h
    have h2 := (List.idxOf_inj (hmem i)).1 h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').1 h2)
  let τ : Equiv.Perm (Fin l.length) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hτ : (List.ofFn τ).map (fun i => l[i.val]) = l' := by
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp [τ, f, List.getElem_idxOf]
  have hd : permDescents τ + 1 ≤ 2 ^ Nat.clog 2 l.length := by
    have h1 := listDescents_le_length_sub_one (List.ofFn τ)
    rw [← permDescents_eq_listDescents, List.length_ofFn] at h1
    have h2 := Nat.le_pow_clog (b := 2) (by decide) l.length
    have h3 : 1 ≤ 2 ^ Nat.clog 2 l.length := Nat.one_le_two_pow
    omega
  refine ⟨Nat.clog 2 l.length, le_rfl, ?_⟩
  have hr := reach_of_obtainable hK ((obtainable_iff τ).2 hd)
  have := hr.map (fun i : Fin l.length => l[i.val]) (fun i _ j _ h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h))
  rwa [hτ, ← List.ofFn_eq_map, List.ofFn_getElem] at this

-- Moving the genes `S` of `l` to the front, keeping their order and that of the others, takes at
-- most `length / m + 1` steps of width at most `2 m` when `l` holds at most `m` of them.
theorem exists_reach_sweep {K m : ℕ} (hm : 1 ≤ m) (hK : 2 * m ≤ K) (S : α → Bool) :
    ∀ (l : List α), (l.filter S).length ≤ m →
      ∃ k ≤ l.length / m + 1, Reach (K : ℕ∞) k l (l.filter S ++ l.filter fun x => !S x) := by
  intro l
  induction hL : l.length using Nat.strong_induction_on generalizing l with
  | _ L ih =>
  intro hS
  by_cases hsmall : L ≤ 2 * m
  · have hlK : l.length ≤ K := by omega
    refine ⟨1, Nat.le_add_left _ _, reach_one ⟨[], l, [], S, by simp, ?_, by simp⟩⟩
    exact_mod_cast hlK
  · set u := l.take m
    set v := l.drop m
    have hlv : v.length = L - m := by simp [v, hL]
    have hvS : (v.filter S).length ≤ m :=
      ((List.drop_sublist m l).filter S).length_le.trans hS
    obtain ⟨k, hk, hr⟩ := ih (L - m) (by omega) v hlv hvS
    have hu : u.length = m := by simp [u, hL]; omega
    have hstep : IsWindowStep (K : ℕ∞) (u ++ (v.filter S ++ v.filter fun x => !S x))
        ((u ++ v).filter S ++ (u ++ v).filter fun x => !S x) := by
      refine ⟨[], u ++ v.filter S, v.filter fun x => !S x, S, by simp, ?_, ?_⟩
      · have : (u ++ v.filter S).length ≤ K := by simp; omega
        exact_mod_cast this
      · simp only [List.filter_append, List.filter_filter, List.nil_append, List.append_assoc]
        have h1 : (v.filter fun x => S x && S x) = v.filter S :=
          List.filter_congr fun x _ => by simp
        have h2 : (v.filter fun x => !S x && S x) = [] :=
          List.filter_eq_nil_iff.2 fun x _ => by simp
        simp only [h1, h2, List.nil_append]
    have hsplit : u ++ v = l := List.take_append_drop m l
    refine ⟨k + 1, ?_, ?_⟩
    · have : (L - m) / m + 1 = L / m := (Nat.div_eq_sub_div (by omega) (by omega)).symm
      omega
    · rw [← hsplit]
      exact ⟨_, hr.append_left u, hstep⟩

-- Any rearrangement of `L` distinct genes takes at most `(L / m + 1) (L / m + 1 + ⌈log₂ m⌉)`
-- steps of width at most `K`, for `1 ≤ m` and `2 m ≤ K`.
theorem exists_reach_blocks {K m : ℕ} (hm : 1 ≤ m) (hK : 2 * m ≤ K) :
    ∀ (L : ℕ) (l l' : List α), l.length = L → l.Nodup → l'.Perm l →
      ∃ k ≤ (L / m + 1) * (L / m + 1 + Nat.clog 2 m), Reach (K : ℕ∞) k l l' := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro l l' hL hnd hp
  by_cases hsmall : L ≤ m
  · obtain ⟨k, hk, hr⟩ := exists_reach_arrange (K := K) hnd hp (by omega)
    refine ⟨k, ?_, hr⟩
    have h1 : Nat.clog 2 L ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hsmall
    rw [hL] at hk
    have h2 : Nat.clog 2 m ≤ (L / m + 1) * (L / m + 1 + Nat.clog 2 m) :=
      calc Nat.clog 2 m ≤ L / m + 1 + Nat.clog 2 m := Nat.le_add_left _ _
        _ ≤ (L / m + 1) * (L / m + 1 + Nat.clog 2 m) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  · have hnd' : l'.Nodup := hp.nodup_iff.2 hnd
    set T := l'.take m
    set S : α → Bool := fun x => decide (x ∈ T)
    have hT : (l.filter S).Perm T := by
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) (hnd'.sublist (List.take_sublist _ _))).2
        fun x => ?_
      simp only [List.mem_filter, S, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hp.subset (List.mem_of_mem_take h), h⟩⟩
    have hTlen : T.length = m := by rw [List.length_take, hp.length_eq, hL]; omega
    have hD : (l.filter fun x => !S x).Perm (l'.drop m) := by
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) (hnd'.sublist (List.drop_sublist _ _))).2
        fun x => ?_
      simp only [List.mem_filter, S, Bool.not_eq_true', decide_eq_false_iff_not]
      have hdisj := List.disjoint_of_nodup_append (by rw [List.take_append_drop]; exact hnd')
        (l₁ := T) (l₂ := l'.drop m)
      constructor
      · rintro ⟨hx, hxT⟩
        have hx' : x ∈ l' := hp.symm.subset hx
        rw [← List.take_append_drop m l', List.mem_append] at hx'
        exact hx'.resolve_left hxT
      · intro hx
        exact ⟨hp.subset (List.mem_of_mem_drop hx), fun hxT => hdisj hxT hx⟩
    obtain ⟨k₁, hk₁, hr₁⟩ := exists_reach_sweep hm hK S l (by rw [hT.length_eq, hTlen])
    obtain ⟨k₂, hk₂, hr₂⟩ := exists_reach_arrange (K := K) (hnd.filter S) hT.symm
      (by rw [hT.length_eq, hTlen]; omega)
    have hlenD : (l.filter fun x => !S x).length = L - m := by
      rw [hD.length_eq]
      simp [hp.length_eq, hL]
    obtain ⟨k₃, hk₃, hr₃⟩ := ih (L - m) (by omega) _ (l'.drop m) hlenD (hnd.filter _) hD.symm
    have hfin : T ++ l'.drop m = l' := List.take_append_drop m l'
    refine ⟨k₁ + k₂ + k₃, ?_, ?_⟩
    · rw [hT.length_eq, hTlen] at hk₂
      have hq : (L - m) / m + 1 = L / m := (Nat.div_eq_sub_div (by omega) (by omega)).symm
      rw [hL] at hk₁
      have hk₃' : k₃ ≤ (L / m) * (L / m + Nat.clog 2 m) := by
        calc k₃ ≤ ((L - m) / m + 1) * ((L - m) / m + 1 + Nat.clog 2 m) := hk₃
          _ = (L / m) * (L / m + Nat.clog 2 m) := by rw [hq]
      have e : (L / m + 1) * (L / m + 1 + Nat.clog 2 m) =
          (L / m) * (L / m + Nat.clog 2 m) + (L / m + 1 + Nat.clog 2 m) + L / m := by ring
      rw [e]
      generalize L / m * (L / m + Nat.clog 2 m) = P at hk₃' ⊢
      generalize L / m = q at hk₁ hk₃' ⊢
      omega
    · have := (hr₁.trans (hr₂.append_right _)).trans (hr₃.append_left T)
      rwa [hfin] at this

end Scenario

-- Every permutation of `Fin n` is obtainable from the identity in at most
-- `(n / ⌊K / 2⌋ + 1) (n / ⌊K / 2⌋ + 1 + ⌈log₂ ⌊K / 2⌋⌉)` steps of width at most `K`, for `K ≥ 2`.
theorem exists_widthObtainable_le {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin n)) :
    ∃ k ≤ (n / (K / 2) + 1) * (n / (K / 2) + 1 + Nat.clog 2 (K / 2)),
      WidthObtainable K n k (List.ofFn σ) :=
  exists_reach_blocks (by omega) (by omega) n (List.finRange n) (List.ofFn σ) (by simp)
    (List.nodup_finRange n) (ofFn_perm_finRange σ)

/-! ### The least number of steps -/

theorem isLeast_widthDistance {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin n)) :
    IsLeast {k | WidthObtainable K n k (List.ofFn σ)} (widthDistance K σ) := by
  obtain ⟨k, -, hk⟩ := exists_widthObtainable_le hK σ
  exact ⟨Nat.sInf_mem ⟨k, hk⟩, fun j hj => Nat.sInf_le hj⟩

theorem widthObtainable_widthDistance {K n : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin n)) :
    WidthObtainable K n (widthDistance K σ) (List.ofFn σ) :=
  (isLeast_widthDistance hK σ).1

-- On average over the permutations of `Fin n`, at least `n (n - 1) / K ^ 2` steps are needed.
theorem factorial_mul_le_sum_widthDistance_mul {K n : ℕ} (hK : 2 ≤ K) :
    n.factorial * (n * (n - 1)) ≤ (∑ σ : Equiv.Perm (Fin n), widthDistance K σ) * K ^ 2 := by
  rw [← four_mul_sum_permInversionCount, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun σ _ =>
    four_mul_permInversionCount_le (widthObtainable_widthDistance hK σ)

-- On average over the permutations of `Fin n`, at least `⌈log₂ (n / 2 + 1)⌉ / 2` steps are needed.
theorem factorial_mul_clog_le_two_mul_sum_widthDistance {K n : ℕ} (hK : 2 ≤ K) :
    n.factorial * Nat.clog 2 (n / 2 + 1) ≤
      2 * ∑ σ : Equiv.Perm (Fin n), widthDistance K σ := by
  set ρ : Equiv.Perm (Fin n) := Fin.revPerm
  have hsum : ∑ σ : Equiv.Perm (Fin n), widthDistance K (ρ * σ) =
      ∑ σ : Equiv.Perm (Fin n), widthDistance K σ :=
    Equiv.sum_comp (Equiv.mulLeft ρ) (fun σ => widthDistance K σ)
  have hpair : ∀ σ : Equiv.Perm (Fin n),
      Nat.clog 2 (n / 2 + 1) ≤ widthDistance K σ + widthDistance K (ρ * σ) := by
    intro σ
    have hd : permDescents σ + permDescents (ρ * σ) = n - 1 :=
      permDescents_add_permDescents_revPerm_mul σ
    have h1 : Nat.clog 2 (permDescents σ + 1) ≤ widthDistance K σ :=
      Nat.clog_le_of_le_pow ((obtainable_iff σ).1 (widthObtainable_widthDistance hK σ).obtainable)
    have h2 : Nat.clog 2 (permDescents (ρ * σ) + 1) ≤ widthDistance K (ρ * σ) :=
      Nat.clog_le_of_le_pow
        ((obtainable_iff (ρ * σ)).1 (widthObtainable_widthDistance hK (ρ * σ)).obtainable)
    rcases le_total (permDescents (ρ * σ)) (permDescents σ) with h | h
    · have := Nat.clog_mono_right 2 (show n / 2 + 1 ≤ permDescents σ + 1 by omega)
      omega
    · have := Nat.clog_mono_right 2 (show n / 2 + 1 ≤ permDescents (ρ * σ) + 1 by omega)
      omega
  calc n.factorial * Nat.clog 2 (n / 2 + 1)
      = ∑ _σ : Equiv.Perm (Fin n), Nat.clog 2 (n / 2 + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), (widthDistance K σ + widthDistance K (ρ * σ)) :=
        Finset.sum_le_sum fun σ _ => hpair σ
    _ = 2 * ∑ σ : Equiv.Perm (Fin n), widthDistance K σ := by
        rw [Finset.sum_add_distrib, hsum]
        ring

/-! ### Real bounds -/

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at this ⊢
  linarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  norm_num at this ⊢
  linarith

theorem log_le_clog_mul_log_two {m : ℕ} (hm : 1 ≤ m) :
    Real.log m ≤ Nat.clog 2 m * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.le_pow_clog (by decide) m)

theorem clog_mul_log_two_le {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) * Real.log 2 ≤ Real.log m + Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp [hl2.le]
  · have hc : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide) hm2
    have h := Nat.pow_pred_clog_lt_self 2 hm2
    have h' : Real.log ((2 : ℝ) ^ (Nat.clog 2 m).pred) < Real.log m :=
      Real.log_lt_log (by positivity) (by exact_mod_cast h)
    rw [Real.log_pow, Nat.pred_eq_sub_one, Nat.cast_sub hc, Nat.cast_one] at h'
    nlinarith

-- The average lower bound, with explicit constants: for `n ≥ 2` and `K ≥ 2`, the permutations of
-- `Fin n` need on average at least `(log n + n ^ 2 / K ^ 2) / 8` steps of width at most `K`.
theorem le_average_widthDistance {K n : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n) :
    (Real.log n + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) / 8 ≤
      (∑ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ)) / n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hK' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set A := (∑ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ)) / n.factorial with hA
  have hsum : ∑ σ : Equiv.Perm (Fin n), (widthDistance K σ : ℝ) = A * n.factorial := by
    rw [hA, div_mul_cancel₀ _ hf.ne']
  -- the inversion bound
  have h1 : (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) ≤ A := by
    have := factorial_mul_le_sum_widthDistance_mul (n := n) hK
    have e : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hc : ((n.factorial * (n * (n - 1)) : ℕ) : ℝ) ≤
        (((∑ σ : Equiv.Perm (Fin n), widthDistance K σ) * K ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_mul, e, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, hsum] at hc
    have h' : (n.factorial : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) ≤ A * n.factorial * (K : ℝ) ^ 2 := hc
    have hn2 : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h'' : (n : ℝ) * ((n : ℝ) - 1) ≤ A * (K : ℝ) ^ 2 := by
      have := h'
      rw [mul_assoc, mul_comm A, mul_assoc] at this
      exact le_of_mul_le_mul_left (by linarith) hf
    nlinarith
  -- the descent bound
  have h2 : Real.log n / 4 ≤ A := by
    have := factorial_mul_clog_le_two_mul_sum_widthDistance (n := n) hK
    have h' : (n.factorial : ℝ) * Nat.clog 2 (n / 2 + 1) ≤ 2 * (A * n.factorial) := by
      rw [← hsum]
      exact_mod_cast this
    have hc : (Nat.clog 2 (n / 2 + 1) : ℝ) ≤ 2 * A := by
      have : (n.factorial : ℝ) * Nat.clog 2 (n / 2 + 1) ≤ (n.factorial : ℝ) * (2 * A) := by
        linarith
      exact le_of_mul_le_mul_left this hf
    have hlog : Real.log n ≤ 2 * Real.log ((n / 2 + 1 : ℕ) : ℝ) := by
      have : n ≤ (n / 2 + 1) ^ 2 := by nlinarith [Nat.div_add_mod n 2, Nat.mod_lt n two_pos]
      calc Real.log n ≤ Real.log (((n / 2 + 1 : ℕ) : ℝ) ^ 2) :=
            Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast this)
        _ = 2 * Real.log ((n / 2 + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    have hl := log_le_clog_mul_log_two (m := n / 2 + 1) (by omega)
    have hl2 := log_two_le_one
    have hpos : 0 ≤ Real.log ((n / 2 + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega))
    have hc0 : (0 : ℝ) ≤ Nat.clog 2 (n / 2 + 1) := Nat.cast_nonneg _
    nlinarith
  have hA0 : 0 ≤ (n : ℝ) ^ 2 / (K : ℝ) ^ 2 := by positivity
  have e : (n : ℝ) ^ 2 / (2 * (K : ℝ) ^ 2) = (n : ℝ) ^ 2 / (K : ℝ) ^ 2 / 2 := by
    field_simp
  rw [e] at h1
  linarith

-- The upper bound, with explicit constants: for `2 ≤ K ≤ n`, every permutation of `Fin n` is
-- obtainable in at most `16 ((n / K) log K + n ^ 2 / K ^ 2)` steps of width at most `K`.
theorem exists_widthObtainable_le_real {K n : ℕ} (hK : 2 ≤ K) (hKn : K ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ∃ k : ℕ, (k : ℝ) ≤ 16 * ((n : ℝ) / K * Real.log K + (n : ℝ) ^ 2 / (K : ℝ) ^ 2) ∧
      WidthObtainable K n k (List.ofFn σ) := by
  obtain ⟨k, hk, ho⟩ := exists_widthObtainable_le hK σ
  refine ⟨k, ?_, ho⟩
  set m := K / 2 with hm
  have hm1 : 1 ≤ m := by omega
  have h3m : K ≤ 3 * m := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast hKn
  set x := (n : ℝ) / K with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hKpos]; linarith
  -- the number of blocks
  have hq : ((n / m + 1 : ℕ) : ℝ) ≤ 4 * x := by
    have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := Nat.cast_div_le
    have h2 : (n : ℝ) / m ≤ 3 * x := by
      rw [hx, div_le_iff₀ (by exact_mod_cast (show 0 < m by omega)), mul_comm 3, mul_assoc,
        div_mul_eq_mul_div, le_div_iff₀ hKpos]
      have : (K : ℝ) ≤ 3 * m := by exact_mod_cast h3m
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    push_cast
    linarith
  -- the steps inside a block
  have hc : (Nat.clog 2 m : ℝ) ≤ 4 * Real.log K := by
    have h1 := clog_mul_log_two_le hm1
    have h2 : Real.log m ≤ Real.log K :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast (show m ≤ K by omega))
    have h3 := half_le_log_two
    have h4 : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hKr
    have hc0 : (0 : ℝ) ≤ Nat.clog 2 m := Nat.cast_nonneg _
    nlinarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hkR : (k : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) * ((n / m + 1 : ℕ) + Nat.clog 2 m : ℝ) := by
    exact_mod_cast hk
  have hsq : (n : ℝ) ^ 2 / (K : ℝ) ^ 2 = x ^ 2 := by rw [hx, div_pow]
  rw [hsq]
  have hq0 : (0 : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (k : ℝ) ≤ ((n / m + 1 : ℕ) : ℝ) * ((n / m + 1 : ℕ) + Nat.clog 2 m : ℝ) := hkR
    _ ≤ (4 * x) * (4 * x + 4 * Real.log K) := by
        apply mul_le_mul hq (by linarith) (by positivity) (by linarith)
    _ = 16 * (x * Real.log K + x ^ 2) := by ring

end Steps

end Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
