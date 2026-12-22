/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.CommaDangerFinal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq

/-!
# Termination from the absence of phase-zero cycles

For `1 ≤ d < b` and sufficiently large `k`, an infinite comma sequence crosses the cutoffs
`d * b ^ k` and `(d + 1) * b ^ k`. Starting at the last term below the first cutoff, each
new term before the second cutoff has leading digit `d`. The increments therefore follow
a repeating block with sum `commaCycleSum b d u`, where `u` is the initial offset below
the first cutoff. Beyond a common threshold, moving to a larger exponent of the same phase
adds whole blocks. Thus the crossings give edges of the reduced graph, and two crossings
at powers of the base with phase zero must repeat a vertex.
-/

namespace MetaMathlibExt
namespace CommaTermination

open Relation

variable {b d u k : ℕ}

-- The cumulative displacement if the next n terms all have leading digit d.
private def travel (b d u n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, (((((m * d : ℕ) : ℤ) - u) % b).toNat * b + d)

private theorem travel_mono : Monotone (travel b d u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [travel, travel, Finset.sum_range_succ]
  exact Nat.le_add_right _ _

private theorem travel_succ {x : ℕ} (hx : b ∣ x + u) (n : ℕ) :
    x + travel b d u (n + 1) = x + travel b d u n + b * ((x + travel b d u n) % b) + d := by
  have hr : (x + travel b d u n + u) % b = n * d % b := by
    rw [Nat.add_right_comm, travel, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hx,
      zero_add, Nat.mod_mod, Nat.add_comm _ (n * d), Nat.add_mul_mod_self_right]
  have he : (((n * d : ℕ) : ℤ) - u) % b = ((x + travel b d u n : ℕ) : ℤ) % b := by
    rw [Int.sub_emod, ← Int.natCast_emod, ← hr, Int.natCast_emod, ← Int.sub_emod,
      Int.natCast_add, add_sub_cancel_right]
  rw [travel, Finset.sum_range_succ, he, ← Int.natCast_emod, Int.toNat_natCast, Nat.mul_comm _ b]
  simp only [travel, Nat.add_assoc]

-- A block of b / gcd(b,d) increments restores the last digit.
private theorem travel_add_cycle (n : ℕ) :
    travel b d u (b / b.gcd d + n) = commaCycleSum b d u + travel b d u n := by
  have hdvd : b ∣ b / b.gcd d * d := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right b d
    refine ⟨t, ?_⟩
    calc
      _ = b / b.gcd d * (b.gcd d * t) := congrArg (b / b.gcd d * ·) ht
      _ = b * t := by rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left b d)]
  rw [travel, Finset.sum_range_add]
  refine congrArg (commaCycleSum b d u + ·) (Finset.sum_congr rfl fun m _ => ?_)
  have hr : (b / b.gcd d + m) * d % b = m * d % b := by
    rw [Nat.add_mul, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  rw [Int.sub_emod, ← Int.natCast_emod, hr, Int.natCast_emod, ← Int.sub_emod]

private theorem extend_travel {n v P Q : ℕ} (hn : travel b d u n + v = P + u)
    (hp : P ≤ Q) (hmod : P ≡ Q [MOD commaCycleSum b d u]) :
    ∃ m, travel b d u m + v = Q + u := by
  obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add hp).mp hmod
  clear hp hmod
  induction t with
  | zero => exact ⟨n, by simpa using hn⟩
  | succ t ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨b / b.gcd d + m, ?_⟩
    rw [travel_add_cycle, Nat.mul_succ]
    omega

private theorem leading (hd : 1 ≤ d) (hdb : d < b) {m : ℕ} (hl : d * b ^ k ≤ m)
    (hh : m < (d + 1) * b ^ k) : commaMsd b m = d := by
  apply commaMsd_eq_of_pow_bounds ((Nat.le_mul_of_pos_left _ hd).trans hl) _ hl hh
  rw [Nat.pow_succ']
  exact hh.trans_le (Nat.mul_le_mul_right _ hdb)

-- Finality at the lower cutoff rules out smaller candidates on the first step.
private theorem step_of_leading (hd : 1 ≤ d) (hdb : d < b) {x : ℕ}
    (hc : ∀ m, IsCommaSucc b x m → d * b ^ k ≤ m)
    (hl : d * b ^ k ≤ x + b * (x % b) + d) (hh : x + b * (x % b) + d < (d + 1) * b ^ k) :
    IsCommaSucc b x (x + b * (x % b) + d) := by
  classical
  let y : Fin b := ⟨d, hdb⟩
  let s := Finset.univ.filter (IsCommaCandidate b x)
  have hy : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by exact ⟨by change 0 < x + b * (x % b) + d; omega, leading hd hdb hl hh⟩⟩
  obtain ⟨z, hz, hmin⟩ := s.exists_min_image Fin.val ⟨y, hy⟩
  have hzd : z.val ≤ d := hmin y hy
  have hs : IsCommaSucc b x (x + b * (x % b) + z.val) :=
    ⟨z, (Finset.mem_filter.mp hz).2, rfl, fun w hw hwc =>
      (hmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩)).not_gt hw⟩
  have he : z.val = d := (Finset.mem_filter.mp hz).2.2.symm.trans
    (leading hd hdb (hc _ hs) (by omega))
  rwa [he] at hs

private theorem path_of_travel (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) (hk : 2 < k)
    (hu : u ∈ commaDangerFinalSet b d) (hfirst : u ≤ travel b d u 1) {n : ℕ}
    (hn : travel b d u n < b ^ k + u) :
    ReflTransGen (IsCommaSucc b) (d * b ^ k - u) (d * b ^ k - u + travel b d u n) := by
  obtain ⟨_, hub, hf⟩ := (commaDanger_final_iff_mem b d k u hb hd hdb hk).mpr hu
  let x := d * b ^ k - u
  have hx : x + u = d * b ^ k := Nat.sub_add_cancel (hub.trans
    ((Nat.pow_le_pow_right (by omega : 0 < b) hk.le).trans (Nat.le_mul_of_pos_left _ hd)))
  have hxmod : b ∣ x + u := hx.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self b (by omega : k ≠ 0)) d
  change ReflTransGen _ x (x + travel b d u n)
  induction n with
  | zero => simpa [travel] using (ReflTransGen.refl : ReflTransGen (IsCommaSucc b) x x)
  | succ n ih =>
    have hle : travel b d u n ≤ travel b d u (n + 1) := travel_mono (Nat.le_succ n)
    refine (ih (hle.trans_lt hn)).tail ?_
    have hlo := hfirst.trans (travel_mono (by omega : 1 ≤ n + 1))
    have hs := travel_succ (d := d) hxmod n
    rw [hs]
    apply step_of_leading (k := k) hd hdb _ (by omega) (by rw [Nat.succ_mul]; omega)
    intro m hm
    by_cases hn : n = 0
    · simp only [hn, travel, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at hm
      exact hf.elim (fun ht => (hm.not_isCommaTerminal ht).elim) (fun h => h m hm)
    · have hlow := hfirst.trans (travel_mono (by omega : 1 ≤ n))
      obtain ⟨y, _, rfl, _⟩ := hm
      omega

-- The graph uses the least positive eventual period for each digit and offset.
private def periods (b d u : ℕ) : Set ℕ :=
  {p | 0 < p ∧ ∃ i, ∀ j ≥ i, b ^ j % commaCycleSum b d u = b ^ (j + p) % commaCycleSum b d u}

private def entries (b : ℕ) :=
  (Finset.Ico 1 b).sigma fun d => insert 0 (commaDangerFinalSet b d)

private noncomputable def phaseLength (b : ℕ) : ℕ :=
  (entries b).lcm fun p => sInf (periods b p.1 p.2)

private theorem repeat_fin {N : ℕ} (f : ℕ → Fin N) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, he⟩
  · exact ⟨j, i, h, he.symm⟩

private theorem least_period (hd : 1 ≤ d) (hdb : d < b) (u : ℕ) :
    sInf (periods b d u) ∈ periods b d u := by
  have hb : 0 < b := by omega
  have hC : 0 < commaCycleSum b d u := by
    rw [commaCycleSum_eq_sum_residues_mul_add]
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.div_pos (Nat.gcd_le_left d hb)
      (Nat.gcd_pos_of_pos_left d hb)) hd)
  obtain ⟨i, j, hij, he⟩ := repeat_fin (N := commaCycleSum b d u)
    (fun i => ⟨b ^ i % _, Nat.mod_lt _ hC⟩)
  have heq : b ^ i ≡ b ^ j [MOD commaCycleSum b d u] := congrArg Fin.val he
  apply Nat.sInf_mem
  refine ⟨j - i, by omega, i, ?_⟩
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show i + t + (j - i) = j + t by omega, pow_add, pow_add]
  exact heq.mul_right _

private theorem advance_period {p K l : ℕ} (h : ∀ j ≥ K,
    b ^ j % commaCycleSum b d u = b ^ (j + p) % commaCycleSum b d u)
    (hk : K ≤ k) (hkl : k ≤ l) (hm : k ≡ l [MOD p]) :
    b ^ k ≡ b ^ l [MOD commaCycleSum b d u] := by
  obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add hkl).mp hm
  clear hkl hm
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (h _ (hk.trans (Nat.le_add_right _ _)))

private theorem entry_bounds (p : Σ _ : ℕ, ℕ) (hp : p ∈ entries b) : 1 ≤ p.1 ∧ p.1 < b := by
  unfold entries at hp
  exact Finset.mem_Ico.mp (Finset.mem_sigma.mp hp).1

private theorem phase_pos (b : ℕ) : 0 < phaseLength b := by
  unfold phaseLength
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro p hp
  obtain ⟨hd, hdb⟩ := entry_bounds p hp
  exact (least_period hd hdb p.2).1.ne'

private theorem mem_entries (hd : 1 ≤ d) (hdb : d < b) (hu : u ∈ commaDangerFinalSet b d) :
    (⟨d, u⟩ : Σ _ : ℕ, ℕ) ∈ entries b := by
  simp [entries, hd, hdb, hu]

private theorem phase_congr (p : Σ _ : ℕ, ℕ) (hp : p ∈ entries b) {l : ℕ}
    (he : k % phaseLength b = l % phaseLength b) : k ≡ l [MOD sInf (periods b p.1 p.2)] := by
  have hv := Finset.dvd_lcm (s := entries b) (b := p)
    (f := fun q : Σ _ : ℕ, ℕ => sInf (periods b q.1 q.2)) hp
  exact Nat.ModEq.of_dvd hv he

private theorem phases (b : ℕ) : ∃ K, ∀ d u k l,
    1 ≤ d → d < b → u ∈ commaDangerFinalSet b d → K ≤ k → k ≤ l →
    k % phaseLength b = l % phaseLength b → b ^ k ≡ b ^ l [MOD commaCycleSum b d u] := by
  classical
  have h (p : Σ _ : ℕ, ℕ) (hp : p ∈ entries b) :=
    (least_period (entry_bounds p hp).1 (entry_bounds p hp).2 p.2).2
  choose! start hs using h
  refine ⟨(entries b).sup start, ?_⟩
  intro d u k l hd hdb hu hk hkl he
  have hp := mem_entries hd hdb hu
  have hm := phase_congr (b := b) ⟨d, u⟩ hp (k := k) (l := l) he
  have ht := Finset.le_sup (s := entries b) (b := ⟨d, u⟩) (f := start) hp
  exact advance_period (b := b) (d := d) (u := u) (p := sInf (periods b d u))
    (hs ⟨d, u⟩ hp) (ht.trans hk) hkl hm

-- Work with the sequence reindexed from zero. A crossing records the last term below T.
private def Crosses (a : ℕ → ℕ) (T i : ℕ) : Prop := a i < T ∧ T ≤ a (i + 1)

variable {a : ℕ → ℕ}

private theorem crossing_exists (ha : StrictMono a) (T : ℕ) :
    ∃ i, a 0 < T → Crosses a T i := by
  have hex : ∃ i, T ≤ a (i + 1) := ⟨T, (Nat.le_succ T).trans (ha.id_le _)⟩
  refine ⟨Nat.find hex, fun h => ⟨?_, Nat.find_spec hex⟩⟩
  cases hi : Nat.find hex with
  | zero => exact h
  | succ i => exact lt_of_not_ge (Nat.find_min hex (by omega : i < Nat.find hex))

private theorem crossing_mem (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) (hk : 2 < k)
    {i : ℕ} (hc : Crosses a (d * b ^ k) i) (hs : IsCommaSucc b (a i) (a (i + 1))) :
    d * b ^ k - a i ∈ commaDangerFinalSet b d := by
  obtain ⟨y, hy, he⟩ := isCommaSucc_iff_isLeast.mp hs
  have hlt : b * (a i % b) + y.val < b ^ 2 := by
    rw [Nat.mul_comm b, Nat.pow_two]
    exact (Nat.mul_add_lt_iff_of_lt y.isLt (by omega : 0 < b)).2 (Or.inl (Nat.mod_lt _ (by omega)))
  obtain ⟨hlo, hhi⟩ := hc
  apply (commaDanger_final_iff_mem b d k _ hb hd hdb hk).mp
  refine ⟨by omega, by omega, Or.inr ?_⟩
  rw [Nat.sub_sub_self hlo.le]
  intro m hm
  obtain ⟨z, hz, rfl⟩ := isCommaSucc_iff_isLeast.mp hm
  rw [hz.unique hy]
  exact he ▸ hhi

private theorem between_crossings (hd : 1 ≤ d) (hdb : d < b) (hk : 2 < k)
    (ha : StrictMono a) (hs : ∀ i, IsCommaSucc b (a i) (a (i + 1))) {i j : ℕ}
    (hi : Crosses a (d * b ^ k) i) (hj : Crosses a ((d + 1) * b ^ k) j)
    {v : ℕ} (hu : a i + u = d * b ^ k) (hv : a j + v = (d + 1) * b ^ k) (hvb : v ≤ b ^ 2) :
    u ≤ travel b d u 1 ∧ ∃ n, travel b d u n + v = b ^ k + u := by
  have hx : b ∣ a i + u := hu.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self b (by omega : k ≠ 0)) d
  have hij : i < j := by
    have hpow := Nat.pow_lt_pow_right (by omega : 1 < b) hk
    have hlt := hi.1
    rw [Nat.succ_mul] at hv
    exact ha.lt_iff_lt.mp (by omega)
  have h (n : ℕ) (hn : i + n ≤ j) : a (i + n) = a i + travel b d u n := by
    induction n with
    | zero => simp [travel]
    | succ n ih =>
      have hl := hi.2.trans (ha.monotone (by omega : i + 1 ≤ i + (n + 1)))
      have hh := (ha.monotone hn).trans_lt hj.1
      obtain ⟨y, hy, he, _⟩ := hs (i + n)
      have hy' : y.val = d := hy.2.symm.trans (by
        rw [← he, Nat.add_assoc]
        exact leading hd hdb hl hh)
      rw [travel_succ hx, ← ih (by omega), ← Nat.add_assoc i n 1, he, hy']
  have h1 := h 1 hij
  have hlast := h (j - i) (by omega)
  rw [Nat.add_sub_of_le hij.le] at hlast
  rw [Nat.succ_mul] at hv
  have hlo := hi.2
  exact ⟨by omega, j - i, by omega⟩

private def nextDigit (b d : ℕ) := if d < b - 1 then d + 1 else 1
private def nextExp (b d k : ℕ) := if d < b - 1 then k else k + 1

private theorem next_cutoff (hdb : d < b) (k : ℕ) :
    nextDigit b d * b ^ nextExp b d k = (d + 1) * b ^ k := by
  unfold nextDigit nextExp
  split
  · rfl
  · rw [one_mul, Nat.pow_succ', show d + 1 = b by omega]

-- With the same endpoint offsets and enough increments, the walk is a comma-map step.
private theorem interval_of_travel (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) (hk : 2 < k)
    {v n : ℕ} (hu : u ∈ commaDangerFinalSet b d) (hv : v ∈ commaDangerFinalSet b (nextDigit b d))
    (hfirst : u ≤ travel b d u 1) (hn : travel b d u n + v = b ^ k + u) :
    commaIntervalStep b d u k v := by
  have hf := (commaDanger_final_iff_mem b (nextDigit b d) (nextExp b d k) v hb
    (by unfold nextDigit; split <;> omega) (by unfold nextDigit; split <;> omega)
    (by unfold nextExp; split <;> omega)).mpr hv
  rw [next_cutoff hdb] at hf
  obtain ⟨hv0, hvb, hfinal⟩ := hf
  have htop : (if d < b - 1 then (d + 1) * b ^ k else b ^ (k + 1)) = (d + 1) * b ^ k := by
    split
    · rfl
    · rw [Nat.pow_succ', show d + 1 = b by omega]
  unfold commaIntervalStep
  dsimp only
  rw [htop]
  refine ⟨hv0, hvb, ?_, hfinal⟩
  have hub := ((commaDanger_final_iff_mem b d k u hb hd hdb hk).mpr hu).2.1
  have hlow := Nat.le_mul_of_pos_left (b ^ k) hd
  have hpow := Nat.pow_lt_pow_right (by omega : 1 < b) hk
  have he : (d + 1) * b ^ k - v = d * b ^ k - u + travel b d u n := by
    rw [Nat.succ_mul]
    omega
  rw [he]
  exact path_of_travel hb hd hdb hk hu hfirst (by omega)

private noncomputable def vertex (b : ℕ) (off : ℕ → ℕ) (d k : ℕ) :=
  (d, off (d * b ^ k), k % phaseLength b)

private theorem crossing_edge (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b) (hk : 2 < k)
    (ha : StrictMono a) (hs : ∀ i, IsCommaSucc b (a i) (a (i + 1)))
    (off : ℕ → ℕ) (hc : ∀ T ≥ b ^ k, ∃ i, Crosses a T i ∧ off T = T - a i)
    (hp : ∀ u ∈ commaDangerFinalSet b d, ∀ l ≥ k, l % phaseLength b = k % phaseLength b →
      b ^ k ≡ b ^ l [MOD commaCycleSum b d u]) :
    commaReducedGraphEdge b (vertex b off d k) (vertex b off (nextDigit b d) (nextExp b d k)) := by
  let e := nextDigit b d
  let r := nextExp b d k
  have he : 1 ≤ e := by unfold e nextDigit; split <;> omega
  have heb : e < b := by unfold e nextDigit; split <;> omega
  have hr : 2 < r := by unfold r nextExp; split <;> omega
  have ht : e * b ^ r = (d + 1) * b ^ k := next_cutoff hdb k
  obtain ⟨i, hi, hui⟩ := hc _ (Nat.le_mul_of_pos_left _ hd)
  obtain ⟨j, hj, hvj⟩ := hc (e * b ^ r) (by rw [ht]; exact Nat.le_mul_of_pos_left _ (by omega))
  have hu : off (d * b ^ k) ∈ commaDangerFinalSet b d :=
    hui.symm ▸ crossing_mem hb hd hdb hk hi (hs i)
  have hv : off (e * b ^ r) ∈ commaDangerFinalSet b e :=
    hvj.symm ▸ crossing_mem hb he heb hr hj (hs j)
  have hvb := ((commaDanger_final_iff_mem b e r _ hb he heb hr).mpr hv).2.1
  have hu' : a i + off (d * b ^ k) = d * b ^ k := by rw [hui, Nat.add_sub_of_le hi.1.le]
  have hv' : a j + off (e * b ^ r) = (d + 1) * b ^ k := by rw [hvj, Nat.add_sub_of_le hj.1.le, ht]
  rw [ht] at hj
  obtain ⟨hf, n, hn⟩ := between_crossings hd hdb hk ha hs hi hj hu' hv' hvb
  have hres : r % phaseLength b = if d < b - 1 then k % phaseLength b
      else (k % phaseLength b + 1) % phaseLength b := by
    unfold r nextExp
    split <;> simp [Nat.mod_add_mod]
  refine ⟨⟨hd, hdb, hu, Nat.mod_lt _ (phase_pos b)⟩, ⟨he, heb, hv, Nat.mod_lt _ (phase_pos b)⟩,
    rfl, hres, k, ?_⟩
  intro l hl hlr
  obtain ⟨m, hm⟩ := extend_travel hn (Nat.pow_le_pow_right (by omega) hl) (hp _ hu l hl hlr)
  exact interval_of_travel hb hd hdb (hk.trans_le hl) hu hv hf hm

-- Concatenate the edges for one exponent, including the wrap from b - 1 to 1.
private theorem digit_path (hb : 2 ≤ b) (off : ℕ → ℕ)
    (hedge : ∀ d, 1 ≤ d → d < b → commaReducedGraphEdge b (vertex b off d k)
      (vertex b off (nextDigit b d) (nextExp b d k))) :
    TransGen (commaReducedGraphEdge b) (vertex b off 1 k) (vertex b off 1 (k + 1)) := by
  have h (d : ℕ) (hdb : d ≤ b - 1) (hd : 1 ≤ d) :
      TransGen (commaReducedGraphEdge b) (vertex b off d k) (vertex b off 1 (k + 1)) := by
    induction hdb using Nat.decreasingInduction with
    | self =>
      apply TransGen.single
      simpa [nextDigit, nextExp] using hedge (b - 1) hd (by omega)
    | of_succ d hlt ih =>
      apply TransGen.head _ (ih (by omega))
      simpa [nextDigit, nextExp, hlt] using hedge d hd (by omega)
  exact h 1 (by omega) le_rfl

private theorem cycle_of_edges (hb : 2 ≤ b) (off : ℕ → ℕ) (K : ℕ)
    (hbound : ∀ k ≥ K, off (b ^ k) ≤ b ^ 2)
    (hedge : ∀ k ≥ K, ∀ d, 1 ≤ d → d < b → commaReducedGraphEdge b (vertex b off d k)
      (vertex b off (nextDigit b d) (nextExp b d k))) :
    ∃ u, TransGen (commaReducedGraphEdge b) (1, u, 0) (1, u, 0) := by
  have hpath (i j : ℕ) (hi : K ≤ i) (hij : i < j) :
      TransGen (commaReducedGraphEdge b) (vertex b off 1 i) (vertex b off 1 j) := by
    induction j, hij using Nat.le_induction with
    | base => exact digit_path hb off (hedge i hi)
    | succ j hj ih => exact ih.trans (digit_path hb off (hedge j (by omega)))
  let exp := fun n => (K + n) * phaseLength b
  have hK (n) : K ≤ exp n :=
    (Nat.le_add_right K n).trans (Nat.le_mul_of_pos_right _ (phase_pos b))
  obtain ⟨i, j, hij, he⟩ := repeat_fin (N := b ^ 2 + 1)
    (fun n => ⟨off (b ^ exp n), Nat.lt_succ_of_le (hbound _ (hK n))⟩)
  have heq : off (b ^ exp i) = off (b ^ exp j) := congrArg Fin.val he
  have hp := hpath (exp i) (exp j) (hK i) (Nat.mul_lt_mul_of_pos_right
    (Nat.add_lt_add_left hij K) (phase_pos b))
  have hz (n) : exp n % phaseLength b = 0 := Nat.mul_mod_left _ _
  simp only [vertex, one_mul, hz, heq] at hp
  exact ⟨_, hp⟩

private theorem cycle_of_sequence (hb : 2 ≤ b) (hs : ∀ i, IsCommaSucc b (a i) (a (i + 1))) :
    ∃ u, TransGen (commaReducedGraphEdge b) (1, u, 0) (1, u, 0) := by
  have ha : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨y, hy, he, _⟩ := hs i
    have hy0 : 0 < y.val := hy.2 ▸ Nat.div_pos (Nat.pow_log_le_self b hy.1.ne')
      (Nat.pow_pos (by omega))
    omega
  choose index hi using crossing_exists ha
  let off := fun T => T - a (index T)
  obtain ⟨K, hK⟩ := phases b
  have hlarge (k : ℕ) (hk : K + a 0 + 3 ≤ k) : a 0 < b ^ k :=
    lt_trans (by omega) (Nat.lt_pow_self hb)
  apply cycle_of_edges hb off (K + a 0 + 3)
  · intro k hk
    have hc := hi _ (hlarge k hk)
    have hu := crossing_mem (d := 1) hb le_rfl hb (by omega : 2 < k)
      (by simpa only [one_mul] using hc) (hs (index (b ^ k)))
    simpa only [one_mul, off] using
      ((commaDanger_final_iff_mem b 1 k _ hb le_rfl hb (by omega)).mpr hu).2.1
  · intro k hk d hd hdb
    apply crossing_edge hb hd hdb (by omega) ha hs off
    · exact fun T hT => ⟨index T, hi T ((hlarge k hk).trans_le hT), rfl⟩
    · exact fun u hu l hl he => hK d u k l hd hdb hu (by omega) hl he.symm

end CommaTermination

/-- For `b ≥ 2`, if no vertex `(d, u, 0)` of `G_b'` lies on a cycle, all base-`b` comma sequences
with positive initial values terminate.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Proposition 12 (`jis-2025-25.5.5-prop-12`). -/
public theorem commaTerminating_of_no_cycle_through_zero (b : ℕ) (hb : 2 ≤ b)
    (h : ∀ d u, ¬ Relation.TransGen (commaReducedGraphEdge b) (d, u, 0) (d, u, 0)) :
    ∀ v, 0 < v → IsCommaTerminating b v := by
  intro v hv
  refine ⟨hb, hv, ?_⟩
  rintro ⟨a, _, _, _, hs⟩
  obtain ⟨u, hu⟩ := CommaTermination.cycle_of_sequence (a := fun i => a (i + 1)) hb
    (fun i => hs (i + 1) (by omega))
  exact h 1 u hu

end MetaMathlibExt
