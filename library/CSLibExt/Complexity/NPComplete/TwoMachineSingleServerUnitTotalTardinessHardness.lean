/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to total tardiness on two machines with a single server

The reduction to `P2;S1|p_i=1|ΣT_i` starts from binary PARTITION. Entries `a_0, …, a_{n-1}` with
sum `h` give `2 n + 1` jobs: `(j, 0)` and `(j, 2 a_j)` for each `j < n`, and one more copy of
`(0, 0)`. With `g = h + 1`, the job `(j, e)` has setup time `s(j, e) = g (6 n² + 12 (j + 1)) + 2 e`
and due date `D + 1 - 6 g j² - (2 j + 1) e`, where `D = s(0, 0) + ∑_{j < n} s(j, 0) + 2 h`. The
bound on the total tardiness is `g (3 n⁴ + 7 n³ + 3 n² + 5 n) + (2 n + 1) h`. A bit string that
decodes to no list is treated as the list `(1)`, a no-instance of PARTITION.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

open TwoMachineSingleServerUnitWeightedTardiness (IsSingleServerSchedule)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Schedules and job orders -/

-- The total tardiness of the jobs `(s, d)` in `l`, set up one after another from time `c` on.
private def tardiness : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | c, x :: l => c + x.1 + 1 - x.2 + tardiness (c + x.1) l

private theorem tardiness_append (c : ℕ) (l l' : List (ℕ × ℕ)) :
    tardiness c (l ++ l') = tardiness c l + tardiness (c + (l.map Prod.fst).sum) l' := by
  induction l generalizing c <;> simp_all [tardiness, Nat.add_assoc]

private theorem tardiness_eq_zero {l : List (ℕ × ℕ)} {c : ℕ}
    (hl : ∀ x ∈ l, c + (l.map Prod.fst).sum < x.2) : tardiness c l = 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ← add_assoc, List.mem_cons, forall_eq_or_imp] at hl
    rw [tardiness, ih hl.2]
    omega

-- Set the jobs up in the order of `L`, without idle time and on alternating machines, from time `c`
-- on and starting with machine `m`; the other machine is busy until time `c + 1`.
private theorem exists_schedule {N : ℕ} (f : Fin N → ℕ × ℕ) (hf : ∀ j, 0 < (f j).1)
    (L : List (Fin N)) (hL : L.Nodup) (c : ℕ) (m : Fin 2) :
    ∃ (μ : Fin N → Fin 2) (t : Fin N → ℕ),
      (∀ j ∈ L, c ≤ t j ∧ (μ j ≠ m → c < t j)) ∧
      L.Pairwise (fun j k => t j + (f j).1 ≤ t k ∧ (μ j = μ k → t j + (f j).1 < t k)) ∧
      (L.map fun j => t j + (f j).1 + 1 - (f j).2).sum = tardiness c (L.map f) := by
  induction L generalizing c m with
  | nil => exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, rfl⟩
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨μ, t, hstart, hsep, hsum⟩ := ih hL (c + (f a).1) (m + 1)
    have hne : ∀ j ∈ L, j ≠ a := fun j hj he => ha (he ▸ hj)
    have hm : ∀ m : Fin 2, m ≠ m + 1 := by decide
    refine ⟨Function.update μ a m, Function.update t a c, fun j hj => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · simp
      · have := (hstart j hj).1
        have := hf a
        simp only [Function.update_of_ne (hne j hj)]
        omega
    · refine List.pairwise_cons.mpr ⟨fun k hk => ?_, hsep.imp_of_mem fun {j k} hj hk h => ?_⟩
      · simp only [Function.update_self, Function.update_of_ne (hne k hk)]
        exact ⟨(hstart k hk).1, fun he => (hstart k hk).2 (he ▸ hm m)⟩
      · simpa only [Function.update_of_ne (hne j hj), Function.update_of_ne (hne k hk)] using h
    · rw [List.map_cons, List.map_cons, List.sum_cons, tardiness, ← hsum]
      congr 1
      · simp
      · refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        simp only [Function.update_of_ne (hne j hj)]

-- Removing the idle time between setups makes no job later.
private theorem tardiness_le {N : ℕ} (f : Fin N → ℕ × ℕ) (t : Fin N → ℕ) (L : List (Fin N))
    (hL : L.Pairwise fun j k => t j + (f j).1 ≤ t k) (c : ℕ) (hc : ∀ j ∈ L, c ≤ t j) :
    tardiness c (L.map f) ≤ (L.map fun j => t j + (f j).1 + 1 - (f j).2).sum := by
  induction L generalizing c with
  | nil => simp [tardiness]
  | cons a L ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hL
    have ha := hc a List.mem_cons_self
    have := ih h₂ (c + (f a).1) fun j hj => by have := h₁ j hj; omega
    simp only [List.map_cons, List.sum_cons, tardiness]
    omega

-- With positive setup times, only the order of the setups matters.
private theorem feasible_iff {J : List (ℕ × ℕ)} (hJ : ∀ x ∈ J, 0 < x.1) (K : ℕ) :
    TwoMachineSingleServerUnitTotalTardinessFeasible (J, K) ↔
      ∃ l : List (ℕ × ℕ), l.Perm J ∧ tardiness 0 l ≤ K := by
  have hpos (j : Fin J.length) : 0 < (J.get j).1 := hJ _ (J.get_mem j)
  have hsum {L : List (Fin J.length)} (hL : L.Perm (List.finRange J.length))
      (T : Fin J.length → ℕ) : (L.map T).sum = ∑ j, T j := by
    rw [(hL.map T).sum_eq, Fin.sum_univ_def]
  simp only [TwoMachineSingleServerUnitTotalTardinessFeasible, IsSingleServerSchedule,
    ← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  constructor
  · rintro ⟨μ, t, ⟨hs, -⟩, hK⟩
    let L := (List.finRange J.length).mergeSort fun j k => decide (t j ≤ t k)
    have hperm : L.Perm (List.finRange J.length) := List.mergeSort_perm _ _
    have hsort : L.Pairwise fun j k => t j ≤ t k := by
      simpa using List.pairwise_mergeSort (le := fun j k : Fin J.length => decide (t j ≤ t k))
        (fun a b c => by simpa using le_trans) (fun a b => by simpa using le_total _ _)
        (List.finRange J.length)
    have hnd : L.Pairwise (· ≠ ·) := hperm.nodup_iff.mpr (List.nodup_finRange _)
    have hsep : L.Pairwise fun j k => t j + (J.get j).1 ≤ t k :=
      (hsort.and hnd).imp fun {j k} h => by have := hs j k h.2; have := hpos k; omega
    refine ⟨L.map J.get, by simpa [List.map_get_finRange] using hperm.map J.get,
      (tardiness_le J.get t L hsep 0 fun _ _ => Nat.zero_le _).trans ?_⟩
    exact (hsum hperm _).trans_le hK
  · rintro ⟨l, hl, hK⟩
    obtain ⟨L, rfl, hperm⟩ := (congrFun₂ (List.eq_map_comp_perm J.get) l
      (List.finRange J.length)).mpr (by rwa [List.map_get_finRange])
    obtain ⟨μ, t, -, hsep, hcost⟩ := exists_schedule J.get hpos L
      (hperm.nodup_iff.mpr (List.nodup_finRange _)) 0 0
    let R (j k : Fin J.length) := (t j + (J.get j).1 ≤ t k ∨ t k + (J.get k).1 ≤ t j) ∧
      (μ j = μ k → t j + (J.get j).1 < t k ∨ t k + (J.get k).1 < t j)
    have : Std.Symm R := ⟨fun _ _ h => ⟨h.1.symm, fun he => (h.2 he.symm).symm⟩⟩
    have hR (j k : Fin J.length) : j ≠ k → R j k :=
      (hsep.imp (S := R) fun h => ⟨.inl h.1, fun he => .inl (h.2 he)⟩).forall
        (hperm.mem_iff.mpr (List.mem_finRange j)) (hperm.mem_iff.mpr (List.mem_finRange k))
    refine ⟨μ, t, ⟨fun j k hne => ?_, fun j k hne hm => ?_⟩, (hsum hperm _ ▸ hcost).trans_le hK⟩
    · have := (hR j k hne).1
      omega
    · have := (hR j k hne).2 hm
      omega

/-! ### The jobs of a PARTITION instance -/

-- The number `n` and the sum `h` of the entries of the PARTITION instance.
variable (n h : ℕ)

-- The setup time of the job `(j, e)`.
private def setup (j e : ℕ) : ℕ := (h + 1) * (6 * (n * n) + 12 * (j + 1)) + 2 * e

-- The sum of the setup times of the jobs `(j, 0)` with `j < r`.
private def load (r : ℕ) : ℕ := (h + 1) * (6 * (n * n * r) + 6 * (r * (r + 1)))

-- The number `D` of the module docstring.
private def horizon : ℕ := setup n h 0 0 + load n h n + 2 * h

-- The due date of the job `(j, e)` is `horizon n h + 1 - lead h j e`.
private def lead (j e : ℕ) : ℕ := (h + 1) * (6 * (j * j)) + (2 * j + 1) * e

private def job (j e : ℕ) : ℕ × ℕ := (setup n h j e, horizon n h + 1 - lead h j e)

-- The two jobs of each entry of `as`, whose positions are counted from `r`.
private def twins (as : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  (as.zipIdx r).flatMap fun p => [job n h p.2 0, job n h p.2 (2 * p.1)]

private def jobs (as : List ℕ) : List (ℕ × ℕ) := job n h 0 0 :: twins n h as 0

private def budget : ℕ :=
  (h + 1) * (3 * (n * n * (n * n)) + 7 * (n * n * n) + 3 * (n * n) + 5 * n) + (2 * n + 1) * h

private def instanceOf (as : List ℕ) : TwoMachineSingleServerUnitTotalTardinessInstance :=
  (jobs as.length as.sum as, budget as.length as.sum)

variable {n h}

private theorem fst_job (j e : ℕ) : (job n h j e).1 = setup n h j e := rfl

private theorem setup_add_load (r e : ℕ) :
    setup n h r e + load n h r = load n h (r + 1) + 2 * e := by
  unfold setup load
  ring

private theorem twins_cons (a : ℕ) (as : List ℕ) (r : ℕ) :
    twins n h (a :: as) r = job n h r 0 :: job n h r (2 * a) :: twins n h as (r + 1) := rfl

private theorem length_twins (as : List ℕ) (r : ℕ) : (twins n h as r).length = 2 * as.length := by
  simp [twins, List.length_flatMap, Nat.mul_comm]

private theorem sum_twins (as : List ℕ) (r : ℕ) :
    ((twins n h as r).map Prod.fst).sum + 2 * load n h r =
      2 * load n h (r + as.length) + 4 * as.sum := by
  induction as generalizing r with
  | nil => simp [twins]
  | cons a as ih =>
    have h₁ := ih (r + 1)
    have h₂ := setup_add_load (n := n) (h := h) r 0
    have h₃ := setup_add_load (n := n) (h := h) r (2 * a)
    rw [Nat.add_right_comm] at h₁
    simp only [twins_cons, List.map_cons, List.sum_cons, fst_job, List.length_cons, ← add_assoc]
    omega

private theorem lead_le {j e : ℕ} (hj : j < n) (he : e ≤ 2 * h) : lead h j e ≤ setup n h 0 0 := by
  have h₁ : (j + 1) * (j + 1) ≤ n * n := Nat.mul_self_le_mul_self hj
  have h₂ : (2 * j + 1) * e ≤ (2 * j + 1) * (2 * h) := Nat.mul_le_mul_left _ he
  unfold lead setup
  nlinarith

private theorem setup_le_horizon : setup n h 0 0 ≤ horizon n h := by
  unfold horizon
  omega

-- `x` is a job `(j, 0)`, or the job `(j, 2 a)` for the entry `a` of `as` at position `j`.
private def IsJob (n h : ℕ) (as : List ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ j e, x = job n h j e ∧ (e = 0 ∨ ∃ a, as[j]? = some a ∧ e = 2 * a) ∧
    e ≤ 2 * h ∧ lead h j e ≤ horizon n h

private theorem isJob_of_mem {as : List ℕ} {x : ℕ × ℕ} (hx : x ∈ jobs as.length as.sum as) :
    IsJob as.length as.sum as x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨0, 0, rfl, .inl rfl, Nat.zero_le _, by simp [lead]⟩
  obtain ⟨⟨a, j⟩, hp, hx⟩ := List.mem_flatMap.mp hx
  have ha := List.mk_mem_zipIdx_iff_getElem?.mp hp
  obtain ⟨hj, hja⟩ := List.getElem?_eq_some_iff.mp ha
  have he : 2 * a ≤ 2 * as.sum :=
    Nat.mul_le_mul_left 2 (List.le_sum_of_mem (hja ▸ List.getElem_mem hj))
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨j, 0, rfl, .inl rfl, Nat.zero_le _, (lead_le hj (Nat.zero_le _)).trans setup_le_horizon⟩
  · rw [List.mem_singleton.mp hx]
    exact ⟨j, 2 * a, rfl, .inr ⟨a, ha, rfl⟩, he, (lead_le hj he).trans setup_le_horizon⟩

/-! ### The potential -/

-- By `potential_le`, `r` of the jobs, set up without idle time from time `c` to time `A`, have a
-- total tardiness of at least `(potential n h r A - c) / 2`.
private def potential (n h : ℕ) (r A : ℤ) : ℤ :=
  (2 * r + 1) * A - (h + 1) * (6 * n ^ 2 * r ^ 2 + 4 * (r ^ 3 + 3 * r ^ 2 - r)) -
    2 * r * horizon n h

-- What the job `(j, e)` adds to this bound in position `r`, counted from `0`.
private def gap (h : ℕ) (r j e : ℤ) : ℤ := (r - j) * (6 * (h + 1) * (r - j + 1) - 2 * e)

private theorem gap_cases {r j e : ℕ} (he : e ≤ 2 * h) :
    j = r ∨ j = r + 1 ∧ e = 0 ∨ 0 < gap h r j e := by
  have he' : (e : ℤ) ≤ 2 * h := by exact_mod_cast he
  rcases lt_trichotomy r j with hlt | rfl | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    by_cases hk : k = 0 ∧ e = 0
    · exact .inr (.inl ⟨by omega, hk.2⟩)
    · have hk' : (0 : ℤ) < k + e := by omega
      refine .inr (.inr (mul_pos_of_neg_of_neg (by push_cast; linarith) ?_))
      push_cast
      nlinarith
  · exact .inl rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine .inr (.inr (mul_pos (by push_cast; linarith) ?_))
    push_cast
    nlinarith

private theorem gap_nonneg {r j e : ℕ} (he : e ≤ 2 * h) : 0 ≤ gap h r j e := by
  rcases gap_cases (r := r) (j := j) he with rfl | ⟨rfl, rfl⟩ | h
  · simp [gap]
  · simp [gap]
  · exact h.le

private theorem potential_cons (r A : ℕ) {j e : ℕ} (hl : lead h j e ≤ horizon n h)
    (l : List (ℕ × ℕ)) :
    potential n h r A + 2 * tardiness A (job n h j e :: l) =
      potential n h (r + 1) (A + setup n h j e) + 2 * tardiness (A + setup n h j e) l +
        2 * gap h r j e + 2 * (horizon n h - (A + setup n h j e + lead h j e) : ℕ) := by
  have h₁ : potential n h (r + 1) (A + setup n h j e) + 2 * gap h r j e =
      potential n h r A + 2 * (A + setup n h j e - horizon n h + lead h j e) := by
    simp only [potential, gap, setup, lead]
    push_cast
    ring
  simp only [tardiness, job]
  omega

private theorem potential_le {as : List ℕ} {l : List (ℕ × ℕ)} (hl : ∀ x ∈ l, IsJob n h as x)
    (r A : ℕ) : potential n h (r + l.length : ℕ) (A + (l.map Prod.fst).sum : ℕ) ≤
      potential n h r A + 2 * tardiness A l := by
  induction l generalizing r A with
  | nil => simp [tardiness]
  | cons x l ih =>
    obtain ⟨j, e, rfl, -, he, hlead⟩ := hl x List.mem_cons_self
    have h₁ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (r + 1) (A + setup n h j e)
    have h₂ := potential_cons r A hlead l
    have h₃ := gap_nonneg (r := r) (j := j) he
    rw [List.length_cons, ← Nat.add_assoc r, Nat.add_right_comm r, List.map_cons, List.sum_cons,
      fst_job, ← Nat.add_assoc A]
    push_cast at h₁ ⊢
    omega

private theorem two_mul_budget (n h : ℕ) :
    (2 * budget n h : ℤ) =
      potential n h n (horizon n h + load n h n + 2 * h : ℕ) - horizon n h := by
  simp only [budget, potential, load]
  push_cast
  ring

/-! ### From a job order to a partition -/

-- Count the positions in `l` from `r`. If `potential_le` is an equality, then each position `i`
-- holds a job `(i, e)` or `(i + 1, 0)`. The total setup time exceeds that of the jobs `(i, 0)` by
-- `2 w`, and every `(i + 1, 0)` contributes `6 (h + 1)` to `w`.
private theorem exists_sublist_of_tight {as : List ℕ} {l : List (ℕ × ℕ)}
    (hl : ∀ x ∈ l, IsJob n h as x) (r A : ℕ)
    (ht : potential n h r A + 2 * tardiness A l ≤
      potential n h (r + l.length : ℕ) (A + (l.map Prod.fst).sum : ℕ)) :
    ∃ w : ℕ, (l.map Prod.fst).sum + load n h r = load n h (r + l.length) + 2 * w ∧
      (w < 6 * (h + 1) → ∃ s : List ℕ, s.Sublist (as.drop r) ∧ 2 * s.sum = w) := by
  induction l generalizing r A with
  | nil => exact ⟨0, by simp, fun _ => ⟨[], List.nil_sublist _, rfl⟩⟩
  | cons x l ih =>
    obtain ⟨j, e, rfl, hje, he, hlead⟩ := hl x List.mem_cons_self
    have hl' : ∀ y ∈ l, IsJob n h as y := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have h₁ := potential_le hl' (r + 1) (A + setup n h j e)
    have h₂ := potential_cons r A hlead l
    have h₃ := gap_nonneg (r := r) (j := j) he
    rw [List.length_cons, ← Nat.add_assoc r, Nat.add_right_comm r, List.map_cons, List.sum_cons,
      fst_job] at ht ⊢
    rw [← Nat.add_assoc A] at ht
    rw [Nat.cast_succ, Nat.cast_add A] at h₁
    obtain ⟨w, hw, hs⟩ := ih hl' (r + 1) (A + setup n h j e) (by
      rw [Nat.cast_succ, Nat.cast_add A]
      omega)
    have h₄ := setup_add_load (n := n) (h := h) j e
    rcases gap_cases (r := r) (j := j) he with rfl | ⟨rfl, rfl⟩ | h₅
    · refine ⟨w + e, by omega, fun hwe => ?_⟩
      obtain ⟨s, hsub, hsum⟩ := hs (by omega)
      rcases hje with rfl | ⟨a, ha, rfl⟩
      · exact ⟨s, hsub.trans (List.drop_sublist_drop_left as j.le_succ), hsum⟩
      · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
        rw [List.drop_eq_getElem_cons hj]
        exact ⟨as[j] :: s, hsub.cons_cons _, by rw [List.sum_cons]; omega⟩
    · refine ⟨w + 6 * (h + 1), ?_, fun hwe => by omega⟩
      have : setup n h (r + 1) 0 + load n h r = load n h (r + 1) + 12 * (h + 1) := by
        unfold setup load
        ring
      omega
    · omega

private theorem sum_jobs (as : List ℕ) (hn : as.length = n) (hh : as.sum = h) :
    ((jobs n h as).map Prod.fst).sum = horizon n h + load n h n + 2 * h := by
  have h₁ := sum_twins (n := n) (h := h) as 0
  have h₂ : load n h 0 = 0 := by simp [load]
  rw [Nat.zero_add, hn, hh, h₂] at h₁
  rw [jobs, List.map_cons, List.sum_cons, fst_job, horizon]
  omega

private theorem partition_of_tardiness_le {as : List ℕ} {l : List (ℕ × ℕ)}
    (hl : l.Perm (jobs as.length as.sum as)) (hK : tardiness 0 l ≤ budget as.length as.sum) :
    Partition.PartitionFeasible as := by
  have hjobs : ∀ x ∈ l, IsJob as.length as.sum as x := fun x hx =>
    isJob_of_mem (hl.mem_iff.mp hx)
  have hsum := (hl.map Prod.fst).sum_eq
  have hlen := hl.length_eq
  rw [sum_jobs as rfl rfl] at hsum
  rw [jobs, List.length_cons, length_twins] at hlen
  -- Before the last `n` jobs `suf` comes a job `x`, whose setup ends at time `A`.
  obtain ⟨pre, x, suf, rfl, hsuf⟩ : ∃ pre x suf, l = pre ++ x :: suf ∧ suf.length = as.length :=
    ⟨l.take as.length, l[as.length], l.drop (as.length + 1), by
      rw [← List.drop_eq_getElem_cons, List.take_append_drop], by
      rw [List.length_drop]; omega⟩
  obtain ⟨j, e, rfl, -, -, hlead⟩ := hjobs x (by simp)
  have hjobs' : ∀ y ∈ suf, IsJob as.length as.sum as y := fun y hy => hjobs y (by simp [hy])
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons, fst_job,
    ← Nat.add_assoc] at hsum
  rw [tardiness_append, Nat.zero_add, tardiness, fst_job] at hK
  dsimp only [job] at hK
  generalize (pre.map Prod.fst).sum + setup as.length as.sum j e = A at hsum hK
  have hb := two_mul_budget as.length as.sum
  have hle := potential_le hjobs' 0 A
  have hA : potential as.length as.sum (0 : ℕ) A = A := by simp [potential]
  rw [Nat.zero_add, hsuf, hsum, hA] at hle
  obtain ⟨w, hw, hs⟩ := exists_sublist_of_tight hjobs' 0 A (by
    rw [Nat.zero_add, hsuf, hsum, hA]
    omega)
  have h₀ : load as.length as.sum 0 = 0 := by simp [load]
  rw [Nat.zero_add, hsuf, h₀] at hw
  obtain ⟨s, hsub, hss⟩ := hs (by omega)
  exact ⟨s, hsub, by omega⟩

/-! ### From a partition to a job order -/

-- Of the two jobs of each entry, `suf` has the longer one exactly for the entries of `s`.
private theorem exists_split {s as : List ℕ} (hs : s.Sublist as) (ha : ∀ a ∈ as, a ≤ h) (r : ℕ)
    (hr : r + as.length = n) :
    ∃ pre suf : List (ℕ × ℕ), (pre ++ suf).Perm (twins n h as r) ∧
      (suf.map Prod.fst).sum + load n h r = load n h n + 4 * s.sum ∧
      (∀ x ∈ pre, horizon n h < setup n h 0 0 + x.2) ∧
      ∀ A : ℕ, horizon n h ≤ A →
        potential n h r A + 2 * tardiness A suf =
          potential n h n (A + (suf.map Prod.fst).sum : ℕ) := by
  induction as generalizing s r with
  | nil =>
    obtain rfl := List.sublist_nil.mp hs
    obtain rfl : r = n := hr
    exact ⟨[], [], .refl _, by simp, by simp, fun A _ => by simp [tardiness]⟩
  | cons a as ih =>
    rw [List.length_cons] at hr
    obtain ⟨ha', has⟩ := List.forall_mem_cons.mp ha
    obtain ⟨e, e', s', he, hs', hss⟩ : ∃ (e e' : ℕ) (s' : List ℕ),
        (e = 0 ∧ e' = 2 * a ∨ e = 2 * a ∧ e' = 0) ∧ s'.Sublist as ∧ 2 * s.sum = 2 * s'.sum + e := by
      rcases List.sublist_cons_iff.mp hs with hs' | ⟨s', rfl, hs'⟩
      · exact ⟨0, 2 * a, s, .inl ⟨rfl, rfl⟩, hs', rfl⟩
      · exact ⟨2 * a, 0, s', .inr ⟨rfl, rfl⟩, hs', by rw [List.sum_cons]; ring⟩
    obtain ⟨pre, suf, h₁, h₂, h₃, h₄⟩ := ih hs' has (r + 1) (by omega)
    have hlead : ∀ {e}, e ≤ 2 * h → lead h r e ≤ setup n h 0 0 := lead_le (by omega)
    refine ⟨job n h r e' :: pre, job n h r e :: suf, ?_, ?_, ?_, fun A hA => ?_⟩
    · rw [twins_cons]
      refine List.perm_middle.trans (((h₁.cons _).cons _).trans ?_)
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.refl _, .swap _ _ _]
    · have := setup_add_load (n := n) (h := h) r e
      rw [List.map_cons, List.sum_cons, fst_job]
      omega
    · refine List.forall_mem_cons.mpr ⟨?_, h₃⟩
      have := hlead (e := e') (by omega)
      dsimp only [job]
      omega
    · have h₅ := hlead (e := e) (by omega)
      have h₆ := potential_cons r A (h₅.trans setup_le_horizon) suf
      have h₇ := h₄ (A + setup n h r e) (by omega)
      have h₈ : gap h r r e = 0 := by simp [gap]
      rw [Nat.sub_eq_zero_of_le (by omega), h₈] at h₆
      rw [List.map_cons, List.sum_cons, fst_job, ← Nat.add_assoc, ← h₇, h₆]
      push_cast
      ring

private theorem tardiness_le_of_partition {as : List ℕ} (h : Partition.PartitionFeasible as) :
    ∃ l : List (ℕ × ℕ), l.Perm (jobs as.length as.sum as) ∧
      tardiness 0 l ≤ budget as.length as.sum := by
  obtain ⟨s, hs, hss⟩ := h
  obtain ⟨pre, suf, hperm, hload, hdue, hcost⟩ := exists_split (n := as.length) (h := as.sum) hs
    (fun a ha => List.le_sum_of_mem ha) 0 (Nat.zero_add _)
  have hl : (pre ++ job as.length as.sum 0 0 :: suf).Perm (jobs as.length as.sum as) :=
    List.perm_middle.trans (hperm.cons _)
  have hsum := (hl.map Prod.fst).sum_eq
  rw [sum_jobs as rfl rfl, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    fst_job, ← Nat.add_assoc] at hsum
  have h₀ : load as.length as.sum 0 = 0 := by simp [load]
  have hpre : (pre.map Prod.fst).sum + setup as.length as.sum 0 0 = horizon as.length as.sum := by
    omega
  have hsuf : (suf.map Prod.fst).sum = load as.length as.sum as.length + 2 * as.sum := by omega
  have hA (A : ℤ) : potential as.length as.sum (0 : ℕ) A = A := by simp [potential]
  have hb := two_mul_budget as.length as.sum
  have hcost := hcost _ le_rfl
  rw [hsuf, hA, ← Nat.add_assoc] at hcost
  refine ⟨_, hl, ?_⟩
  rw [tardiness_append, tardiness_eq_zero fun x hx => by have := hdue x hx; omega, tardiness,
    fst_job, Nat.zero_add, Nat.zero_add, hpre]
  have hlead : lead as.sum 0 0 = 0 := by simp [lead]
  dsimp only [job]
  omega

private theorem feasible_instanceOf_iff (as : List ℕ) :
    TwoMachineSingleServerUnitTotalTardinessFeasible (instanceOf as) ↔
      Partition.PartitionFeasible as := by
  refine (feasible_iff (fun x hx => ?_) _).trans
    ⟨fun ⟨_, hl, hK⟩ => partition_of_tardiness_le hl hK, tardiness_le_of_partition⟩
  obtain ⟨j, e, rfl, -⟩ := isJob_of_mem hx
  rw [fst_job, setup]
  positivity

/-! ### Polynomial time -/

open PolyRaw (pair fst snd_fst snd_snd natAdd natMul natSub const singleton cons listFlatMapIdx)

private theorem polySum : PolyRaw (fun as : List ℕ => as.sum) :=
  ⟨fun x => firstFrame (Partition.reduceToSubsetSum x),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, fun as => by
      simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]⟩

private theorem polyJob {α : Type} [BitstringEncoding α] {n h j e : α → ℕ} (hn : PolyRaw n)
    (hh : PolyRaw h) (hj : PolyRaw j) (he : PolyRaw e) :
    PolyRaw fun a => job (n a) (h a) (j a) (e a) := by
  have hg := natAdd hh (const 1)
  have hn₂ := natMul hn hn
  have hsetup {j e : α → ℕ} (hj : PolyRaw j) (he : PolyRaw e) :
      PolyRaw fun a => setup (n a) (h a) (j a) (e a) :=
    natAdd (natMul hg (natAdd (natMul (const 6) hn₂) (natMul (const 12) (natAdd hj (const 1)))))
      (natMul (const 2) he)
  have hload : PolyRaw fun a => load (n a) (h a) (n a) :=
    natMul hg (natAdd (natMul (const 6) (natMul hn₂ hn))
      (natMul (const 6) (natMul hn (natAdd hn (const 1)))))
  have hlead : PolyRaw fun a => lead (h a) (j a) (e a) :=
    natAdd (natMul hg (natMul (const 6) (natMul hj hj)))
      (natMul (natAdd (natMul (const 2) hj) (const 1)) he)
  exact pair (hsetup hj he) (natSub (natAdd (natAdd (natAdd (hsetup (const 0) (const 0)) hload)
    (natMul (const 2) hh)) (const 1)) hlead)

private theorem polyInstanceOf : PolyRaw instanceOf := by
  have hn : PolyRaw (fun as : List ℕ => as.length) := PolyRaw.length
  have hn₂ := natMul hn hn
  have hn' : PolyRaw (fun p : List ℕ × (ℕ × ℕ) => p.1.length) := fst.comp hn
  have hh' : PolyRaw (fun p : List ℕ × (ℕ × ℕ) => p.1.sum) := fst.comp polySum
  have h₁ : PolyRaw fun p : List ℕ × (ℕ × ℕ) => [job p.1.length p.1.sum p.2.2 0,
      job p.1.length p.1.sum p.2.2 (2 * p.2.1)] :=
    cons (polyJob hn' hh' snd_snd (const 0))
      (singleton (polyJob hn' hh' snd_snd (natMul (const 2) snd_fst)))
  have h₂ : PolyRaw fun as : List ℕ => twins as.length as.sum as 0 := by
    unfold twins
    exact listFlatMapIdx (h := fun as : List ℕ => as) (f := fun as p =>
      [job as.length as.sum p.2 0, job as.length as.sum p.2 (2 * p.1)]) PolyRaw.id h₁
  have h₃ : PolyRaw fun as : List ℕ => budget as.length as.sum :=
    natAdd (natMul (natAdd polySum (const 1)) (natAdd (natAdd (natAdd
      (natMul (const 3) (natMul hn₂ hn₂)) (natMul (const 7) (natMul hn₂ hn)))
      (natMul (const 3) hn₂)) (natMul (const 5) hn)))
      (natMul (natAdd (natMul (const 2) hn) (const 1)) polySum)
  exact pair (cons (polyJob hn polySum (const 0) (const 0)) h₂) h₃

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total
tardiness (`P2;S1|p_i=1|ΣT_i`).** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Hall, Potts and Sriskandarajah (2000), as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_twoMachineSingleServerUnitTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineSingleServerUnitTotalTardinessDec := by
  have h (as : List ℕ) : twoMachineSingleServerUnitTotalTardinessDec (bitEncode (instanceOf as)) =
      true ↔ Partition.PartitionFeasible as := by
    simp only [twoMachineSingleServerUnitTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq,
      feasible_instanceOf_iff]
  refine Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := List ℕ) x).elim (instanceOf [1]) instanceOf),
      (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
        (polyDecodable_list polyDecodable_nat) polyInstanceOf _).comp
          Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, hx, Option.elim_none, h, Bool.false_eq_true, false_iff]
    rintro ⟨s, -, hs⟩
    rw [List.sum_singleton] at hs
    omega
  | some as => simp only [Partition.partitionDec, hx, Option.elim_some, h, decide_eq_true_eq]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
