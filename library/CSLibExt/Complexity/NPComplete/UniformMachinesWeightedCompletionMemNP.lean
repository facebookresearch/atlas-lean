/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UniformMachinesWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatMagnitude
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time, belongs to NP

* `uniformMachinesWeightedCompletion_mem_NP_of_any`: for every number `m` of machines, the
  decision problem `uniformMachinesWeightedCompletionDec m` belongs to `Cslib.Complexity.NP`.
* `uniformMachinesWeightedCompletion_mem_NP`: the same for every `m ≥ 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity PolyTimeKit PolynomialEncoding FrameLoop
open MultiprocessorScheduling (Task taskLength)
open MultiprocessorSchedulingSpeedFactors (toMultiprocessorScheduling speed)
open UniformMachinesReleaseMakespan (completion IsNonOverlapping)

/-! ### Schedules in processing units -/

-- The scale factor of machine `k`: the denominator of its speed times the quotient of `L` by the
-- numerator of its speed, where `L` is the product of the numerators of all speeds in `sp`. When
-- `sp` lists no machine `k`, its speed is read as `1 / 1`.
private def scale (sp : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  (sp.getD k (1, 1)).2 * ((sp.map Prod.fst).prod / (sp.getD k (1, 1)).1)

section
variable {i : UniformMachinesWeightedCompletionInstance}

private theorem speed_pos (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2) (k : Fin i.1.2.1.length) :
    0 < speed i.1 k := by
  obtain ⟨ha, hb⟩ := hsp _ (List.get_mem _ k)
  unfold speed
  positivity

-- If every job `t` starts at time `P t / s`, where `s` is the speed of its machine, then it
-- completes at time `(P t + p) / s`, where `p` is its length.
private theorem completion_eq (μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length)
    (P : Task (toMultiprocessorScheduling i.1) → ℕ) (t : Task (toMultiprocessorScheduling i.1)) :
    completion i.1 μ (fun t => P t / speed i.1 (μ t)) t =
      ((P t + taskLength (toMultiprocessorScheduling i.1) t : ℕ) : ℚ) / speed i.1 (μ t) := by
  rw [completion, ← add_div, Nat.cast_add]

private theorem prod_pos (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2) :
    0 < (i.1.2.1.map Prod.fst).prod :=
  List.prod_pos fun a ha => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact (hsp s hs).1

-- Suppose that the speeds have positive numerators and denominators, and that every job `t` starts
-- at time `P t / s`, where `s` is the speed of its machine. Then the total weighted completion time
-- is a natural number over the product `L` of the numerators: job `t` adds the product of its
-- weight, the sum of `P t` and its length, and the scale factor of its machine.
private theorem total_eq (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2)
    (μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length)
    (P : Task (toMultiprocessorScheduling i.1) → ℕ) :
    ∑ t, (weight i t : ℚ) * completion i.1 μ (fun t => P t / speed i.1 (μ t)) t =
      ((∑ t, weight i t * (P t + taskLength (toMultiprocessorScheduling i.1) t) *
        scale i.1.2.1 (μ t) : ℕ) : ℚ) / (i.1.2.1.map Prod.fst).prod := by
  have hL : ((i.1.2.1.map Prod.fst).prod : ℚ) ≠ 0 := by exact_mod_cast (prod_pos hsp).ne'
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨ha, hb⟩ := hsp _ (List.get_mem _ (μ t))
  have hd : (i.1.2.1.get (μ t)).1 ∣ (i.1.2.1.map Prod.fst).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  have ha' : ((i.1.2.1.get (μ t)).1 : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : scale i.1.2.1 (μ t) =
      (i.1.2.1.get (μ t)).2 * ((i.1.2.1.map Prod.fst).prod / (i.1.2.1.get (μ t)).1) := by
    rw [scale, List.getD_eq_getElem _ _ (μ t).2, List.get_eq_getElem]
  rw [completion_eq, hs, speed, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_div hd ha']
  field_simp

end

/-! ### Schedules with no idle time -/

section
variable {i : UniformMachinesWeightedCompletionInstance}
  {μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length}
  {S : Task (toMultiprocessorScheduling i.1) → ℚ}

/-- The jobs that start before `t` on the machine of `t`. -/
private def before (μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length)
    (S : Task (toMultiprocessorScheduling i.1) → ℚ) (t : Task (toMultiprocessorScheduling i.1)) :
    Finset (Task (toMultiprocessorScheduling i.1)) :=
  Finset.univ.filter fun u => μ u = μ t ∧ S u < S t

/-- The total processing time of the jobs before `t` on its machine. -/
private def packed (μ : Task (toMultiprocessorScheduling i.1) → Fin i.1.2.1.length)
    (S : Task (toMultiprocessorScheduling i.1) → ℚ) (t : Task (toMultiprocessorScheduling i.1)) :
    ℕ :=
  ∑ u ∈ before μ S t, taskLength (toMultiprocessorScheduling i.1) u

private theorem lt_completion (hpp : ∀ p ∈ i.1.1, 0 < p) (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2)
    (t : Task (toMultiprocessorScheduling i.1)) : S t < completion i.1 μ S t := by
  unfold completion
  have : 0 < taskLength (toMultiprocessorScheduling i.1) t := hpp _ (List.get_mem _ _)
  have := speed_pos hsp (μ t)
  have : (0 : ℚ) < (taskLength (toMultiprocessorScheduling i.1) t : ℚ) / speed i.1 (μ t) := by
    positivity
  linarith

private theorem start_ne (hno : IsNonOverlapping i.1 μ S) (hpp : ∀ p ∈ i.1.1, 0 < p)
    (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2) {t u : Task (toMultiprocessorScheduling i.1)}
    (htu : t ≠ u) (hμ : μ t = μ u) : S t ≠ S u := by
  intro he
  rcases hno t u htu hμ with h | h
  · have := lt_completion (μ := μ) (S := S) hpp hsp t
    linarith
  · have := lt_completion (μ := μ) (S := S) hpp hsp u
    linarith

private theorem packed_add_le {t u : Task (toMultiprocessorScheduling i.1)}
    (hμ : μ u = μ t) (hS : S u < S t) :
    packed μ S u + taskLength (toMultiprocessorScheduling i.1) u ≤ packed μ S t := by
  have hsub : insert u (before μ S u) ⊆ before μ S t := by
    intro v hv
    simp only [Finset.mem_insert, before, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨h1, h2⟩
    · exact ⟨hμ, hS⟩
    · exact ⟨h1.trans hμ, h2.trans hS⟩
  have hnot : u ∉ before μ S u := by simp [before]
  unfold packed
  rw [add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset hsub

private theorem packed_div_le (hno : IsNonOverlapping i.1 μ S) (hpp : ∀ p ∈ i.1.1, 0 < p)
    (hsp : ∀ s ∈ i.1.2.1, 0 < s.1 ∧ 0 < s.2) (hS0 : ∀ t, 0 ≤ S t) :
    ∀ t, (packed μ S t : ℚ) / speed i.1 (μ t) ≤ S t := by
  intro t
  induction h : (before μ S t).card using Nat.strong_induction_on generalizing t with
  | _ c ih =>
  rcases (before μ S t).eq_empty_or_nonempty with he | hne
  · simp [packed, he, hS0 t]
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (before μ S t) S hne
  have hu' := hu
  simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
  obtain ⟨hμ, hSu⟩ := hu'
  have hut : u ≠ t := fun e => by rw [e] at hSu; exact lt_irrefl _ hSu
  have heq : before μ S t = insert u (before μ S u) := by
    ext v
    simp only [Finset.mem_insert, before, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hv : v = u
      · exact Or.inl hv
      · right
        have hle := hmax v (by simp [before, h1, h2])
        have hne' := start_ne hno hpp hsp hv (h1.trans hμ.symm)
        exact ⟨h1.trans hμ.symm, lt_of_le_of_ne hle hne'⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hμ, hSu⟩
      · exact ⟨h1.trans hμ, h2.trans hSu⟩
  have hnot : u ∉ before μ S u := by simp [before]
  have hcard : (before μ S u).card < c := by
    rw [← h, heq, Finset.card_insert_of_notMem hnot]
    omega
  have ih' := ih _ hcard u rfl
  have hpk : packed μ S t = taskLength (toMultiprocessorScheduling i.1) u + packed μ S u := by
    unfold packed
    rw [heq, Finset.sum_insert hnot]
  -- `u` ends before `t` starts
  have hend : completion i.1 μ S u ≤ S t := by
    rcases hno u t hut hμ with h' | h'
    · exact h'
    · have := lt_completion (μ := μ) (S := S) hpp hsp t
      linarith
  rw [hpk, Nat.cast_add, add_div, ← hμ]
  unfold completion at hend
  linarith
end

/-! ### The check on decoded data -/

-- The check of a certificate, a list that gives each job its machine and its start in processing
-- units; a missing entry is read as `(0, 0)`. The instance must be well formed for `m` machines,
-- and the machine of each job must exist. Jobs on one machine must not overlap, but idle time
-- between them is allowed; the certificate built by `exists_cert` runs the jobs of each machine
-- back to back. The total weighted completion time, over the product `L` of the numerators of the
-- speeds, must fit the budget.
private def check (m : ℕ) : UniformMachinesWeightedCompletionInstance × List (ℕ × ℕ) → Bool
  | (((ps, sp, K), ws), c) =>
    (ps.all fun p => decide (0 < p)) && decide (sp.length = m) &&
    (sp.all fun s => decide (0 < s.1) && decide (0 < s.2)) && decide (ws.length = ps.length) &&
    (ws.all fun w => decide (0 < w)) && decide (0 < K) &&
    ((List.range ps.length).all fun t => decide ((c.getD t (0, 0)).1 < sp.length)) &&
    ((List.range ps.length).all fun t => (List.range ps.length).all fun u =>
      decide (t = u) || !decide ((c.getD t (0, 0)).1 = (c.getD u (0, 0)).1) ||
      !decide ((c.getD u (0, 0)).2 < (c.getD t (0, 0)).2 + ps.getD t 0) ||
      !decide ((c.getD t (0, 0)).2 < (c.getD u (0, 0)).2 + ps.getD u 0)) &&
    !decide (K * (sp.map Prod.fst).prod < ((List.range ps.length).map fun t =>
      ws.getD t 0 * ((c.getD t (0, 0)).2 + ps.getD t 0) * scale sp (c.getD t (0, 0)).1).sum)

attribute [local fun_prop] PolyRaw.listSum PolyRaw.listProd in
private theorem polyRaw_check (m : ℕ) : PolyRaw (check m) := by
  unfold check scale
  fun_prop

private theorem check_sound {m : ℕ} (i : UniformMachinesWeightedCompletionInstance)
    (c : List (ℕ × ℕ)) (h : check m (i, c) = true) :
    WellFormed m i ∧ UniformMachinesWeightedCompletionFeasible i := by
  obtain ⟨⟨ps, sp, K⟩, ws⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hps, hm⟩, hsp⟩, hwl⟩, hws⟩, hK⟩, hk⟩, hno⟩, hsum⟩ := h
  let μ (t : Task (toMultiprocessorScheduling (ps, sp, K))) : Fin sp.length := ⟨_, hk t t.2⟩
  let P (t : Task (toMultiprocessorScheduling (ps, sp, K))) : ℕ := (c.getD t (0, 0)).2
  have hlen (t : Task (toMultiprocessorScheduling (ps, sp, K))) :
      ps.getD t 0 = taskLength (toMultiprocessorScheduling (ps, sp, K)) t :=
    List.getD_eq_getElem _ _ t.2
  have hspeed := speed_pos (i := ((ps, sp, K), ws)) hsp
  refine ⟨⟨⟨hps, hm, hsp, hwl⟩, hws, hK⟩, μ, fun t => P t / speed (ps, sp, K) (μ t),
    fun t u htu hμ => ?_, fun t => div_nonneg (Nat.cast_nonneg _) (hspeed _).le, ?_⟩
  · have h := hno t t.2 u u.2
    rw [hlen, hlen] at h
    simp only [completion_eq (i := ((ps, sp, K), ws)), hμ, Nat.cast_le,
      div_le_div_iff_of_pos_right (hspeed _)]
    rcases h with ((h | h) | h) | h
    · exact absurd (Fin.ext h) htu
    · exact absurd (congrArg Fin.val hμ) h
    · exact Or.inl h
    · exact Or.inr h
  · rw [total_eq (i := ((ps, sp, K), ws)) hsp, div_le_iff₀ (by exact_mod_cast prod_pos hsp)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr hsum |>.trans_eq (Nat.cast_mul _ _))
    rw [Nat.cast_inj]
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_range _).symm
    rw [hlen]
    rfl

/-! ### Certificates of feasible instances -/

-- A well-formed feasible instance with an encoding of length `n` has a certificate that passes the
-- check and has an encoding of length at most `n (6 n + 3)`.
private theorem exists_cert {m : ℕ} (i : UniformMachinesWeightedCompletionInstance)
    (h : WellFormed m i ∧ UniformMachinesWeightedCompletionFeasible i) :
    ∃ c, check m (i, c) = true ∧ (bitEncode c).length ≤
      (Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)).eval
        (bitEncode i).length := by
  obtain ⟨⟨⟨hpp, hm, hsp, hwl⟩, hwp, hK⟩, μ, S, hno, hS, hsum⟩ := h
  have hget (t : Task (toMultiprocessorScheduling i.1)) :
      (List.ofFn fun t => ((μ t : ℕ), packed μ S t)).getD t (0, 0) =
        ((μ t : ℕ), packed μ S t) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hlen (t : Task (toMultiprocessorScheduling i.1)) :
      i.1.1.getD t 0 = taskLength (toMultiprocessorScheduling i.1) t :=
    List.getD_eq_getElem _ _ t.2
  refine ⟨List.ofFn fun t => (μ t, packed μ S t), ?_, ?_⟩
  · have htotal : ∑ t, weight i t *
        (packed μ S t + taskLength (toMultiprocessorScheduling i.1) t) * scale i.1.2.1 (μ t) ≤
          i.1.2.2 * (i.1.2.1.map Prod.fst).prod := by
      rw [← Nat.cast_le (α := ℚ), Nat.cast_mul,
        ← div_le_iff₀ (by exact_mod_cast prod_pos hsp), ← total_eq hsp]
      refine (Finset.sum_le_sum fun t _ => ?_).trans hsum
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (packed_div_le hno hpp hsp hS t) _) (Nat.cast_nonneg _)
    obtain ⟨⟨ps, sp, K⟩, ws⟩ := i
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hpp, hm⟩, hsp⟩, hwl⟩, hwp⟩, hK⟩, fun t ht => ?_⟩, fun t ht u hu => ?_⟩, ?_⟩
    · rw [hget ⟨t, ht⟩]
      exact (μ _).2
    · rw [hget ⟨t, ht⟩, hget ⟨u, hu⟩, hlen ⟨t, ht⟩, hlen ⟨u, hu⟩]
      by_cases htu : t = u
      · exact Or.inl (Or.inl (Or.inl htu))
      by_cases hμ : μ ⟨t, ht⟩ = μ ⟨u, hu⟩
      · have hS' := start_ne hno hpp hsp (fun h => htu (congrArg Fin.val h)) hμ
        rcases lt_or_gt_of_ne hS' with h | h
        · exact Or.inl (Or.inr (packed_add_le hμ h))
        · exact Or.inr (packed_add_le hμ.symm h)
      · exact Or.inl (Or.inl (Or.inr fun h => hμ (Fin.ext h)))
    · refine le_of_eq_of_le ((Finset.sum_range _).trans (Finset.sum_congr rfl fun t _ => ?_)) htotal
      rw [hget t, hlen t]
      rfl
  · set n := (bitEncode i).length with hn
    simp only [length_bitEncode_prod] at hn
    have hjobs := length_le_length_bitEncode i.1.1
    have hmach := length_le_length_bitEncode i.1.2.1
    -- the total processing time has at most `n` bits
    have hbits : i.1.1.sum.size ≤ n := by
      refine (Nat.size_le.mpr ?_).trans (by omega : 2 * (bitEncode i.1.1).length ≤ n)
      rw [two_mul, pow_add]
      refine (List.sum_le_length_nsmul _ _ fun p hp => ((lt_two_pow_length_bitEncode p).trans_le
        (Nat.pow_le_pow_right two_pos (j := (bitEncode i.1.1).length) ?_)).le).trans_lt ?_
      · have := length_bitEncode_le_of_mem hp
        omega
      · exact Nat.mul_lt_mul_of_pos_right (hjobs.trans_lt Nat.lt_two_pow_self) (by positivity)
    have hrow : ∀ r ∈ List.ofFn fun t => ((μ t : ℕ), packed μ S t),
        (bitEncode r).length ≤ 3 * n + 1 := by
      intro r hr
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
      have hk := (size_le_self (μ t)).trans (μ t).2.le
      have hP : (packed μ S t).size ≤ n := (Nat.size_le_size
        ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
          (Fin.sum_univ_getElem i.1.1))).trans hbits
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    refine (length_bitEncode_list_le hrow).trans ?_
    simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    have hlen : (toMultiprocessorScheduling i.1).1.length ≤ n := by
      change i.1.1.length ≤ n
      omega
    exact Nat.mul_le_mul hlen (by omega)

/-- **UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time, belongs to NP for every
number of machines.** Fix a number $m$ of machines. An instance lists the processing times
$p_1, \dots, p_n$ of $n$ jobs, $m$ speeds $s_k = a_k / b_k$ given as pairs $(a_k, b_k)$ of natural
numbers, a budget $K$ and weights $w_1, \dots, w_n$. It is well formed when every $p_i$, $a_k$,
$b_k$ and $w_i$ is positive, exactly $m$ speeds and one weight per job are listed, and $K$ is
positive. It is feasible when each job $i$ can be given a machine $\mu(i)$ and a rational start
time $S_i \ge 0$ such that two different jobs on the same machine occupy disjoint intervals
$[S_i, C_i)$, where $C_i = S_i + p_i / s_{\mu(i)}$ is the completion time of job $i$, and such that
$\sum_i w_i C_i \le K$. The decision problem accepts a bit string exactly when it decodes, under
the canonical bit-string encoding, to a well-formed feasible instance. It belongs to the class NP:
there are a polynomial $q$ and a polynomial-time check of pairs of bit strings such that a bit
string $x$ is accepted exactly when some certificate $y$ with $|y| \le q(|x|)$ passes the check
together with $x$.

The problem statement fixes $m \ge 2$, as in the notation $Qm \| \sum w_i C_i$; this theorem holds
for every $m$. For $m = 0$ no job can be given a machine, so only instances without jobs are
accepted; for $m = 1$ all jobs run on one machine.

Source: derived here. -/
public theorem uniformMachinesWeightedCompletion_mem_NP_of_any (m : ℕ) :
    uniformMachinesWeightedCompletionDec m ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed m i ∧ UniformMachinesWeightedCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) cn)) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) dn)) (polyDecodable_list dn))
    (polyCanonical_list (polyCanonical_prod cn cn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) (polyRaw_check m) check_sound _ exists_cert
  unfold uniformMachinesWeightedCompletionDec
  cases bitDecode (α := UniformMachinesWeightedCompletionInstance) x <;> simp

-- `uniformMachinesWeightedCompletion_mem_NP_of_any` holds without the bound `2 ≤ m`.
set_option linter.unusedVariables false in
/-- **UNIFORM PARALLEL MACHINE SCHEDULING, total weighted completion time (`Qm||Σw_iC_i`), belongs
to NP for every fixed number `m ≥ 2` of machines.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
@[nolint unusedArguments]
public theorem uniformMachinesWeightedCompletion_mem_NP (m : ℕ) (hm : 2 ≤ m) :
    uniformMachinesWeightedCompletionDec m ∈ Cslib.Complexity.NP :=
  uniformMachinesWeightedCompletion_mem_NP_of_any m

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesWeightedCompletion
