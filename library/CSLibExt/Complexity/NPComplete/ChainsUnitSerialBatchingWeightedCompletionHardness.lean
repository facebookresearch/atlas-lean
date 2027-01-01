/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SAT reduces to serial batching with chains, unit times and weighted completion time

This module proves `satDec_polyManyOneRed_chainsUnitSerialBatchingWeightedCompletion`: SAT reduces
in polynomial time to SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL
WEIGHTED COMPLETION TIME (`1|chains; pⱼ = 1; s-batch|∑ wⱼCⱼ`). The reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion

open Finset

/-! ### The cost of a sequence of batches -/

-- The total size of the pieces in batch `i`, when piece `c` has size `l c` and is in batch `y c`.
private def load {ι : Type*} [Fintype ι] (l y : ι → ℕ) (i : ℕ) : ℕ := ∑ c with y c = i, l c

-- The total weighted completion time for the set-up time `s`, when the processing time and the
-- weight of piece `c` are both its size.
private def cost {ι : Type*} [Fintype ι] (s : ℕ) (l y : ι → ℕ) : ℕ :=
  ∑ c, l c * (s * (y c + 1) + ∑ d with y d ≤ y c, l d)

-- The cost of `n` batches of total sizes `n * s, …, 2 * s, s` for the set-up time `s = 24 * e`.
private def budget (e n : ℕ) : ℕ := 24 * e ^ 2 * (n * (n + 1) * (n + 2) * (3 * n + 5))

section Cost

variable {ι : Type*} [Fintype ι] {l y : ι → ℕ} {e n M : ℕ}

private theorem le_load (l y : ι → ℕ) (c : ι) : l c ≤ load l y (y c) :=
  single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ c, rfl⟩)

private theorem sum_load (hM : ∀ c, y c < M) (F : ℕ → ℕ) :
    ∑ i ∈ range M, load l y i * F i = ∑ c, l c * F (y c) := by
  rw [← sum_fiberwise_of_maps_to (t := range M) (g := y) fun c _ => mem_range.2 (hM c)]
  refine sum_congr rfl fun i _ => ?_
  rw [load, sum_mul]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2]

private theorem two_mul_cost (s : ℕ) (hM : ∀ c, y c < M) :
    2 * cost s l y =
      (∑ c, l c) ^ 2 + ∑ i ∈ range M, load l y i * (load l y i + 2 * s * (i + 1)) := by
  have hswap : ∑ c, l c * ∑ d with y d ≤ y c, l d = ∑ c, l c * ∑ d with y c ≤ y d, l d := by
    simp only [mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    split_ifs <;> simp [mul_comm]
  have hpair : ∑ c, l c * ∑ d with y d ≤ y c, l d + ∑ c, l c * ∑ d with y c ≤ y d, l d =
      (∑ c, l c) ^ 2 + ∑ c, l c * load l y (y c) := by
    rw [← sum_add_distrib, sq, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [← mul_add, load, sum_filter, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun d _ => ?_)
    rcases lt_trichotomy (y d) (y c) with h | h | h
    · simp [h.le, h.not_ge, h.ne]
    · simp [h]
    · simp [h.le, h.not_ge, h.ne']
  rw [sum_load hM fun i => load l y i + 2 * s * (i + 1), cost]
  rw [← hswap] at hpair
  simp only [mul_add, sum_add_distrib] at hpair ⊢
  have h (f : ι → ℕ) : ∑ c, l c * (2 * s * f c) = 2 * ∑ c, l c * (s * f c) := by
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring
  have h₁ := h y
  have h₂ := h fun _ => 1
  omega

private theorem sum_steps (n : ℕ) : 2 * ∑ i ∈ range n, (n - i) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum_range_succ', mul_add, Nat.succ_sub_succ_eq_sub, ih, Nat.sub_zero]
    ring

private theorem sum_steps_sq (n : ℕ) :
    6 * ∑ i ∈ range n, (n - i) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum_range_succ', mul_add, Nat.succ_sub_succ_eq_sub, ih, Nat.sub_zero]
    ring

private theorem two_mul_cost_eq (hsum : ∑ c, l c = 12 * e * (n * (n + 1)))
    (hM : ∀ c, y c < M) (hn : n ≤ M) :
    (2 * cost (24 * e) l y : ℤ) = 2 * budget e n +
      ∑ i ∈ range M, (((load l y i : ℤ) - ((n - i) * (24 * e) : ℕ)) ^ 2 +
        2 * (24 * e) * (i - n : ℕ) * load l y i) := by
  have hcost := congrArg (Nat.cast (R := ℤ)) (two_mul_cost (l := l) (24 * e) hM)
  have htot := congrArg (Nat.cast (R := ℤ)) (sum_load (l := l) hM fun _ => 1)
  have hsq : ∑ i ∈ range M, (n - i) ^ 2 = ∑ i ∈ range n, (n - i) ^ 2 := by
    refine (sum_subset (range_mono hn) fun i _ hi => ?_).symm
    simp [Nat.sub_eq_zero_of_le (not_lt.1 (mt mem_range.2 hi))]
  have hsq' : 6 * ∑ i ∈ range M, ((n - i : ℕ) : ℤ) ^ 2 = n * (n + 1) * (2 * n + 1) := by
    exact_mod_cast hsq ▸ sum_steps_sq n
  have hs : ∑ c, (l c : ℤ) = 12 * e * (n * (n + 1)) := by exact_mod_cast hsum
  have hi (i : ℕ) : (load l y i : ℤ) * (load l y i + 2 * (24 * e) * (i + 1)) =
      (((load l y i : ℤ) - (n - i : ℕ) * (24 * e)) ^ 2 +
        2 * (24 * e) * (i - n : ℕ) * load l y i) +
      (2 * (24 * e) * (n + 1) * load l y i - (24 * e) ^ 2 * ((n - i : ℕ) : ℤ) ^ 2) := by
    have : ((n - i : ℕ) : ℤ) = n - i + (i - n : ℕ) := by omega
    linear_combination (2 * (24 * e) * (load l y i : ℤ)) * this
  push_cast at hcost htot ⊢
  simp only [mul_one] at htot
  rw [hcost, sum_congr rfl fun i _ => hi i, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, htot, budget]
  push_cast
  linear_combination (∑ c, (l c : ℤ) + 12 * e * (n * (n + 1)) + 48 * e * (n + 1)) * hs -
    96 * (e : ℤ) ^ 2 * hsq'

-- The budget is met only by batches of total sizes `n * s, …, 2 * s, s`.
private theorem cost_le_budget_iff (hsum : ∑ c, l c = 12 * e * (n * (n + 1))) :
    cost (24 * e) l y ≤ budget e n ↔ ∀ i, load l y i = (n - i) * (24 * e) := by
  obtain ⟨M, hM, hn⟩ : ∃ M, (∀ c, y c < M) ∧ n ≤ M :=
    ⟨max n (univ.sup y + 1), fun c => lt_max_of_lt_right
      (Nat.lt_succ_of_le (le_sup (f := y) (mem_univ c))), le_max_left _ _⟩
  have h := two_mul_cost_eq hsum hM hn
  constructor
  · intro hc i
    by_cases hi : i < M
    · have h₀ (i) (_ : i ∈ range M) :
          0 ≤ ((load l y i : ℤ) - ((n - i) * (24 * e) : ℕ)) ^ 2 +
            2 * (24 * e) * (i - n : ℕ) * load l y i := by positivity
      have h₁ : (cost (24 * e) l y : ℤ) ≤ budget e n := by exact_mod_cast hc
      have h₂ := (sum_eq_zero_iff_of_nonneg h₀).1
        (le_antisymm (by linarith) (sum_nonneg h₀)) i (mem_range.2 hi)
      have h₃ : 0 ≤ 2 * (24 * e : ℤ) * (i - n : ℕ) * load l y i := by positivity
      have h₄ := sq_nonneg ((load l y i : ℤ) - ((n - i) * (24 * e) : ℕ))
      exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) h₄))
    · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul, load,
        filter_eq_empty_iff.2 fun c _ (hc : y c = i) => hi (hc ▸ hM c), sum_empty]
  · intro hl
    rw [sum_eq_zero fun i _ => ?_, add_zero] at h
    · have : cost (24 * e) l y = budget e n := by exact_mod_cast mul_left_cancel₀ two_ne_zero h
      exact this.le
    · rw [hl i]
      rcases le_total n i with hi | hi <;> simp [Nat.sub_eq_zero_of_le hi]

end Cost

/-! ### Packings that fill every bin -/

-- The pieces of sizes `a` can be packed into bins so that bin `i` gets the total size `r i`.
private def Fills {ι κ : Type*} [Fintype ι] [DecidableEq κ] (a : ι → ℕ) (r : κ → ℕ) : Prop :=
  ∃ x : ι → κ, ∀ i, ∑ c with x c = i, a c = r i

section Fills

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq μ]

private theorem fills_comp [Fintype κ] (ε : κ ≃ ι) {a : ι → ℕ} {r : μ → ℕ} :
    Fills (a ∘ ε) r ↔ Fills a r := by
  refine (ε.arrowCongr (Equiv.refl μ)).exists_congr fun x => forall_congr' fun i => ?_
  simp only [sum_filter, ← ε.sum_comp fun d => if _ = i then a d else 0]
  simp

private theorem fills_bins [DecidableEq κ] (β : κ ≃ μ) {a : ι → ℕ} {r : μ → ℕ} :
    Fills a (r ∘ β) ↔ Fills a r :=
  ((Equiv.refl ι).arrowCongr β).exists_congr fun x => β.forall_congr fun i => by simp

private theorem fills_of_load {n s : ℕ} {a y : ι → ℕ} (ha : ∀ c, 1 ≤ a c)
    (hy : ∀ i, load a y i = (n - i) * s) : Fills a fun i : Fin n => (n - i) * s := by
  have lt (c : ι) : y c < n := by
    by_contra h
    have h₁ := (le_load a y c).trans (hy _).le
    rw [Nat.sub_eq_zero_of_le (not_lt.1 h), zero_mul] at h₁
    exact absurd (ha c) (by omega)
  refine ⟨fun c => ⟨y c, lt c⟩, fun i => ?_⟩
  simp only [Fin.ext_iff]
  exact hy i

private theorem load_of_fills {n s : ℕ} {a : ι → ℕ} {x : ι → Fin n}
    (hx : ∀ i, ∑ c with x c = i, a c = (n - i) * s) (i : ℕ) :
    load a (fun c => x c) i = (n - i) * s := by
  by_cases hi : i < n
  · rw [load, ← hx ⟨i, hi⟩]
    simp only [Fin.ext_iff]
  · rw [Nat.sub_eq_zero_of_le (not_lt.1 hi), zero_mul]
    exact sum_eq_zero fun c hc => absurd ((mem_filter.1 hc).2 ▸ (x c).isLt) hi

-- With one filler per batch, filling batches of sizes `n * s, …, 2 * s, s` amounts to filling
-- the room that the fillers leave.
private theorem fillers_iff {n s : ℕ} {a : ι → ℕ} {r : Fin n → ℕ} (hr : ∀ i, 2 * r i < s) :
    Fills (Sum.elim (fun i : Fin n => (n - i) * s - r i) a) (fun i : Fin n => (n - i) * s) ↔
      Fills a r := by
  have hs (i : Fin n) : r i ≤ (n - i) * s ∧ s ≤ (n - i) * s := by
    have := Nat.le_mul_of_pos_left s (show 0 < n - i by omega)
    have := hr i
    omega
  have split (y : Fin n ⊕ ι → Fin n) (i : Fin n) :
      ∑ c with y c = i, Sum.elim (fun i : Fin n => (n - i) * s - r i) a c =
        ∑ j with y (.inl j) = i, ((n - j) * s - r j) + ∑ c with y (.inr c) = i, a c := by
    simp [sum_filter, Fintype.sum_sum_type]
  have own {y : Fin n → Fin n} (hy : ∀ j, y j = j) (i : Fin n) :
      ∑ j with y j = i, ((n - j) * s - r j) = (n - i) * s - r i := by
    simp [hy, filter_eq']
  constructor
  · rintro ⟨y, hy⟩
    simp only [split] at hy
    have fill (i : Fin n) : y (.inl i) = i := by
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        have hi := hs i
        have hri := hr i
        have h (j) (hj : j ∈ univ.filter fun j => y (.inl j) = y (.inl i)) :=
          (single_le_sum (f := fun j : Fin n => (n - j) * s - r j) (fun _ _ => Nat.zero_le _)
            hj).trans ((Nat.le_add_right _ _).trans (hy _).le)
        rcases lt_trichotomy (y (.inl i)) i with hlt | heq | hgt
        · have hb := hs (y (.inl i))
          have hrb := hr (y (.inl i))
          have hsub : ({y (.inl i), i} : Finset (Fin n)) ⊆
              univ.filter fun j => y (.inl j) = y (.inl i) := by
            simp [insert_subset_iff, ih _ hlt]
          have h := (sum_le_sum_of_subset (f := fun j : Fin n => (n - j) * s - r j) hsub).trans
            ((Nat.le_add_right _ _).trans (hy _).le)
          rw [sum_pair hlt.ne] at h
          omega
        · exact heq
        · have h := h i (by simp)
          have : (n - y (.inl i)) * s + s ≤ (n - i) * s := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right s (by omega)
          omega
    refine ⟨fun c => y (.inr c), fun i => ?_⟩
    have h := hy i
    have hi := hs i
    rw [own fill] at h
    beta_reduce
    omega
  · rintro ⟨x, hx⟩
    refine ⟨Sum.elim id x, fun i => ?_⟩
    have hi := hs i
    rw [split]
    change ∑ j with id j = i, ((n - j) * s - r j) + ∑ c with x c = i, a c = (n - i) * s
    rw [own (y := id) fun _ => rfl, hx]
    omega

end Fills

/-! ### The scheduling instance -/

open ChainsSerialBatchingCompletionTime (Job Prec ImmediatePredecessor completionTime
  processingTime)

-- Chain `c` consists of the jobs `c * L, …, c * L + L - 1`. Its only job of positive weight is
-- the one that completes the first `l c` units of the chain; the weight is `l c`.
private def gadget (C L e n : ℕ) (l : ℕ → ℕ) : ChainsUnitSerialBatchingWeightedCompletionInstance :=
  (((List.range (C * L)).map fun _ => 1,
    (List.range (C * L)).flatMap fun j => (List.range (C * L)).flatMap fun k =>
      if j < k ∧ j / L = k / L then [(j, k)] else [],
    24 * e, budget e n),
   (List.range (C * L)).map fun j => if j % L + 1 = l (j / L) then l (j / L) else 0)

section Gadget

variable {C L e n : ℕ} {l : ℕ → ℕ}

private theorem job_lt (j : Job (gadget C L e n l).1) : (j : ℕ) < C * L := by
  simpa [gadget] using j.isLt

private theorem mem_pairs {p : ℕ × ℕ} : p ∈ (gadget C L e n l).1.2.1 ↔
    p.1 < C * L ∧ p.2 < C * L ∧ p.1 < p.2 ∧ p.1 / L = p.2 / L := by
  obtain ⟨j, k⟩ := p
  change _ ∈ (List.range (C * L)).flatMap _ ↔ _
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split_ifs at h with hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 h)
      exact ⟨ha, hb, hab⟩
    · simp at h
  · rintro ⟨hj, hk, h⟩
    exact ⟨j, hj, k, hk, by simp [h]⟩

private theorem prec_iff (j k : Job (gadget C L e n l).1) :
    Prec (gadget C L e n l).1 j k ↔ (j : ℕ) < k ∧ (j : ℕ) / L = k / L :=
  mem_pairs.trans ⟨fun h => h.2.2, fun h => ⟨job_lt j, job_lt k, h⟩⟩

private theorem gadget_wellFormed (C L e n : ℕ) (l : ℕ → ℕ) : WellFormed (gadget C L e n l) := by
  refine ⟨⟨fun p hp => ?_, { irrefl := fun j h => ?_, trans := fun a b c h₁ h₂ => ?_ },
    fun j a b ha hb => ?_, fun j a b ha hb => ?_⟩, fun p hp => ?_, by simp [gadget]⟩
  · have h := mem_pairs.1 hp
    simpa [gadget] using And.intro h.1 h.2.1
  · exact absurd ((prec_iff _ _).1 h).1 (lt_irrefl _)
  · rw [prec_iff] at h₁ h₂ ⊢
    exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  · have h₁ := ((prec_iff _ _).1 ha.1).2.trans ((prec_iff _ _).1 hb.1).2.symm
    rcases lt_trichotomy (a : ℕ) b with h | h | h
    · exact absurd ⟨(prec_iff _ _).2 ⟨h, h₁⟩, hb.1⟩ (ha.2 b)
    · exact Fin.ext h
    · exact absurd ⟨(prec_iff _ _).2 ⟨h, h₁.symm⟩, ha.1⟩ (hb.2 a)
  · have h₁ := ((prec_iff _ _).1 ha.1).2.symm.trans ((prec_iff _ _).1 hb.1).2
    rcases lt_trichotomy (a : ℕ) b with h | h | h
    · exact absurd ⟨ha.1, (prec_iff _ _).2 ⟨h, h₁⟩⟩ (hb.2 a)
    · exact Fin.ext h
    · exact absurd ⟨hb.1, (prec_iff _ _).2 ⟨h, h₁.symm⟩⟩ (ha.2 b)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
    rfl

private theorem completion_eq (β : Job (gadget C L e n l).1 → ℕ) (j : Job (gadget C L e n l).1) :
    completionTime (gadget C L e n l).1 β j =
      24 * e * #{b ∈ univ.image β | b ≤ β j} + #{k | β k ≤ β j} := by
  have h (k) : processingTime (gadget C L e n l).1 k = 1 := by
    obtain ⟨_, _, h⟩ := List.mem_map.1 (List.get_mem (gadget C L e n l).1.1 k)
    exact h.symm
  simp only [completionTime, h, sum_const, smul_eq_mul, mul_one]
  rfl

private theorem weight_eq (j : Job (gadget C L e n l).1) :
    weight (gadget C L e n l) j = if (j : ℕ) % L + 1 = l (j / L) then l (j / L) else 0 := by
  simp [weight, gadget, List.getD_eq_getElem?_getD, job_lt j]

private def chain (j : Job (gadget C L e n l).1) : Fin C :=
  ⟨j / L, Nat.div_lt_of_lt_mul (mul_comm C L ▸ job_lt j)⟩

private def job (c : Fin C) (k : Fin L) : Job (gadget C L e n l).1 :=
  ⟨c * L + k, by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt c.isLt)
    rw [Nat.succ_mul] at h
    simp only [gadget, List.length_map, List.length_range]
    omega⟩

private theorem job_div (c : Fin C) (k : Fin L) :
    ((job c k : Job (gadget C L e n l).1) : ℕ) / L = c := by
  change (c * L + k) / L = _
  rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt), Nat.div_eq_of_lt k.isLt, add_zero]

private theorem job_mod (c : Fin C) (k : Fin L) :
    ((job c k : Job (gadget C L e n l).1) : ℕ) % L = k := by
  change (c * L + k) % L = _
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

private theorem job_ext {j k : Job (gadget C L e n l).1} (h₁ : (j : ℕ) / L = k / L)
    (h₂ : (j : ℕ) % L = k % L) : j = k :=
  Fin.ext (by rw [← Nat.div_add_mod (j : ℕ) L, h₁, h₂, Nat.div_add_mod])

-- The job of chain `c` that has positive weight.
private def last (hl : ∀ c : Fin C, 1 ≤ l c ∧ l c ≤ L) (c : Fin C) : Job (gadget C L e n l).1 :=
  job c ⟨l c - 1, by have := hl c; omega⟩

private theorem objective_eq (hl : ∀ c : Fin C, 1 ≤ l c ∧ l c ≤ L)
    (F : Job (gadget C L e n l).1 → ℕ) :
    ∑ j, weight (gadget C L e n l) j * F j = ∑ c : Fin C, l c * F (last hl c) := by
  symm
  refine Fintype.sum_of_injective (last hl) (fun a b h => ?_) _ _ (fun j hj => ?_) fun c => ?_
  · have h := congrArg (fun j : Job (gadget C L e n l).1 => (j : ℕ) / L) h
    simp only [last, job_div] at h
    exact Fin.ext h
  · rw [weight_eq, ite_eq_right fun h => ?_, zero_mul]
    exact hj ⟨chain j, job_ext (job_div _ _) (by rw [last, job_mod]; simp only [chain]; omega)⟩
  · have := (hl c).1
    rw [weight_eq, last, job_div, job_mod, ite_eq_left (by simp only; omega)]

-- The gadget is feasible when the first `l c` units of all chains fill batches of total sizes
-- `n * s, …, 2 * s, s` for the set-up time `s = 24 * e`.
private theorem gadget_feasible_iff (hl : ∀ c : Fin C, 1 ≤ l c ∧ l c ≤ L)
    (hsum : ∑ c : Fin C, l c = 12 * e * (n * (n + 1))) :
    ChainsUnitSerialBatchingWeightedCompletionFeasible (gadget C L e n l) ↔
      Fills (fun c : Fin C => l c) fun i : Fin n => (n - i) * (24 * e) := by
  constructor
  · rintro ⟨β, hβ, hcost⟩
    -- Number the batches by the distinct values of `β`.
    let y (c : Fin C) : ℕ := #{b ∈ univ.image β | b < β (last hl c)}
    refine fills_of_load (y := y) (fun c => (hl c).1)
      ((cost_le_budget_iff hsum).1 (le_trans ?_ hcost))
    have hy {c d : Fin C} (h : y d ≤ y c) : β (last hl d) ≤ β (last hl c) := by
      by_contra! hlt
      refine h.not_gt (card_lt_card ((ssubset_iff_of_subset fun b hb => ?_).2
        ⟨β (last hl c), by simp [hlt], by simp⟩))
      rw [mem_filter] at hb ⊢
      exact ⟨hb.1, hb.2.trans hlt⟩
    rw [objective_eq hl]
    refine sum_le_sum fun c _ => Nat.mul_le_mul_left _ ?_
    rw [completion_eq]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (card_lt_card ?_)) ?_
    · refine (ssubset_iff_of_subset fun b hb => ?_).2 ⟨β (last hl c), by simp, by simp⟩
      rw [mem_filter] at hb ⊢
      exact ⟨hb.1, hb.2.le⟩
    · have hcard : ∑ d with y d ≤ y c, l d =
          #((univ.filter fun d => y d ≤ y c).sigma fun d => (univ : Finset (Fin (l d)))) := by simp
      rw [hcard]
      refine card_le_card_of_injOn (fun p => job p.1 ⟨p.2, p.2.isLt.trans_le (hl p.1).2⟩)
        (fun p hp => ?_) fun p _ q _ h => ?_
      · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, le_trans ?_
          (hy (mem_filter.1 (mem_sigma.1 hp).1).2)⟩)
        rcases Nat.lt_or_ge p.2 (l p.1 - 1) with hlt | hge
        · refine hβ _ _ ((prec_iff _ _).2 ⟨?_, by rw [last, job_div, job_div]⟩)
          exact Nat.add_lt_add_left hlt _
        · have : (p.2 : ℕ) = l p.1 - 1 := by omega
          simp only [last, this, le_refl]
      · have h₁ := congrArg (fun j : Job (gadget C L e n l).1 => (j : ℕ) / L) h
        have h₂ := congrArg (fun j : Job (gadget C L e n l).1 => (j : ℕ) % L) h
        simp only [job_div, job_mod] at h₁ h₂
        obtain ⟨d, k⟩ := p
        obtain ⟨d', k'⟩ := q
        obtain rfl : d = d' := Fin.ext h₁
        exact congrArg _ (Fin.ext h₂)
  · rintro ⟨x, hx⟩
    -- The weightless ends of the chains go to one more batch, the last one.
    let β (j : Job (gadget C L e n l).1) : ℕ := if (j : ℕ) % L < l (j / L) then x (chain j) else n
    have hlast (c : Fin C) : β (last hl c) = x c := by
      have h : chain (last (e := e) (n := n) hl c) = c := Fin.ext (job_div _ _)
      have := (hl c).1
      simp only [β, h]
      rw [last, job_div, job_mod, ite_eq_left (by simp only; omega)]
    refine ⟨β, fun j k h => ?_, le_trans ?_ ((cost_le_budget_iff hsum).2 (load_of_fills hx))⟩
    · obtain ⟨h₁, h₂⟩ := (prec_iff _ _).1 h
      have h₃ : (j : ℕ) % L < k % L := by
        have hj := Nat.div_add_mod (j : ℕ) L
        have hk := Nat.div_add_mod (k : ℕ) L
        rw [h₂] at hj
        omega
      simp only [β, h₂, show chain j = chain k from Fin.ext h₂]
      split_ifs <;> omega
    · rw [objective_eq hl]
      refine sum_le_sum fun c _ => Nat.mul_le_mul_left _ ?_
      rw [completion_eq, hlast]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_
      · rw [← card_range ((x c : ℕ) + 1)]
        exact card_le_card fun b hb => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hb).2)
      · have hmem {k : Job (gadget C L e n l).1} (hk : β k ≤ x c) :
            (k : ℕ) % L < l (k / L) ∧ (x (chain k) : ℕ) ≤ x c := by
          simp only [β] at hk
          split_ifs at hk with h
          · exact ⟨h, hk⟩
          · omega
        rw [card_eq_sum_card_fiberwise (f := chain) (t := univ.filter fun d => (x d : ℕ) ≤ x c)
          fun k hk => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hmem (mem_filter.1 hk).2).2⟩)]
        refine sum_le_sum fun d _ => ?_
        rw [← card_range (l d)]
        refine card_le_card_of_injOn (fun k => (k : ℕ) % L) (fun k hk => ?_) fun j hj k hk h => ?_
        · obtain ⟨hβ, hd⟩ := mem_filter.1 (mem_coe.1 hk)
          exact mem_coe.2 (mem_range.2 (hd ▸ (hmem (mem_filter.1 hβ).2).1))
        · exact job_ext (congrArg Fin.val ((mem_filter.1 (mem_coe.1 hj)).2.trans
            (mem_filter.1 (mem_coe.1 hk)).2.symm)) h

end Gadget

/-! ### Exact cover by 3-sets as a packing -/

-- The size of a token of element `v`: digits `0, 1, v, v ^ 2, v ^ 3` in base `B`, units first.
private def token (B v : ℕ) : ℕ := B * (1 + B * (v + B * (v ^ 2 + B * v ^ 3)))

-- One token of size `token B v + 1` for each entry `v` of each triple, one token of size
-- `token B v` for each element `v`, and `q` pieces of size `3`.
private abbrev Items (m q : ℕ) := (Fin m × Fin 3) ⊕ (Fin (3 * q) ⊕ Fin q)

private def size {m q : ℕ} (B : ℕ) (t : Fin m → Fin 3 → Fin (3 * q)) : Items m q → ℕ :=
  Sum.elim (fun p => token B (t p.1 p.2) + 1) (Sum.elim (fun v => token B v) fun _ => 3)

-- One bin for each triple and one for each element.
private abbrev Bins (m q : ℕ) := Fin m ⊕ Fin (3 * q)

private def room {m q : ℕ} (B : ℕ) (t : Fin m → Fin 3 → Fin (3 * q)) : Bins m q → ℕ :=
  Sum.elim (fun g => ∑ j, (token B (t g j) + 1)) fun v => token B v + 1

-- The triples `sel v` form an exact cover in which `sel v` covers `v`.
private def Selects {m q : ℕ} (t : Fin m → Fin 3 → Fin (3 * q)) (sel : Fin (3 * q) → Fin m) :
    Prop :=
  (∀ v, ∃ j, t (sel v) j = v) ∧ ∀ v j, sel (t (sel v) j) = sel v

private theorem peel {B a b x y : ℕ} (ha : a < B) (hb : b < B) (h : a + B * x = b + B * y) :
    a = b ∧ x = y := by
  have h₁ : a = b := by
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg (· % B) h
  exact ⟨h₁, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel (h₁ ▸ h))⟩

private theorem sum_token {α : Type*} (B : ℕ) (s : Finset α) (f : α → ℕ) :
    ∑ a ∈ s, token B (f a) =
      B * (#s + B * (∑ a ∈ s, f a + B * (∑ a ∈ s, f a ^ 2 + B * ∑ a ∈ s, f a ^ 3))) := by
  simp only [token, ← mul_sum, sum_add_distrib, card_eq_sum_ones]

-- Three numbers are determined by their first three power sums.
private theorem mem_of_power_sums {a b c x y z : ℕ} (h₁ : a + b + c = x + y + z)
    (h₂ : a ^ 2 + b ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (h₃ : a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) : a = x ∨ a = y ∨ a = z := by
  zify at h₁ h₂ h₃ ⊢
  have h : (6 : ℤ) * ((a - x) * ((a - y) * (a - z))) = 0 := by
    linear_combination (6 * (a : ℤ) ^ 2 - 3 * a * ((a + b + c) + (x + y + z)) +
      ((a + b + c) ^ 2 + (a + b + c) * (x + y + z) + (x + y + z) ^ 2) -
      3 * (a ^ 2 + b ^ 2 + c ^ 2)) * h₁ + (3 * (a : ℤ) - 3 * (x + y + z)) * h₂ + 2 * h₃
  simpa [sub_eq_zero] using h

private theorem image_of_power_sums {n : ℕ} {s : Finset (Fin n)} {f : Fin 3 → Fin n}
    (hf : Function.Injective f) (hs : #s = 3) (h₁ : ∑ v ∈ s, (v : ℕ) = ∑ j, (f j : ℕ))
    (h₂ : ∑ v ∈ s, (v : ℕ) ^ 2 = ∑ j, (f j : ℕ) ^ 2)
    (h₃ : ∑ v ∈ s, (v : ℕ) ^ 3 = ∑ j, (f j : ℕ) ^ 3) : s = univ.image f := by
  refine eq_of_subset_of_card_le (fun u hu => ?_) (by simp [card_image_of_injective _ hf, hs])
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hs
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc, Fin.sum_univ_three, ← add_assoc]
    at h₁ h₂ h₃
  have h : (u : ℕ) = f 0 ∨ (u : ℕ) = f 1 ∨ (u : ℕ) = f 2 := by
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_of_power_sums h₁ h₂ h₃
    · exact mem_of_power_sums (b := a) (c := c) (by omega) (by omega) (by omega)
    · exact mem_of_power_sums (b := a) (c := b) (by omega) (by omega) (by omega)
  simp only [mem_image, mem_univ, true_and]
  rcases h with h | h | h
  exacts [⟨0, Fin.ext h.symm⟩, ⟨1, Fin.ext h.symm⟩, ⟨2, Fin.ext h.symm⟩]

section Packing

variable {m q B : ℕ} {t : Fin m → Fin 3 → Fin (3 * q)}

private theorem sum_size (x : Items m q → Bins m q) (i : Bins m q) :
    ∑ c with x c = i, size B t c =
      ∑ p with x (.inl p) = i, (token B (t p.1 p.2) + 1) +
        (∑ v with x (.inr (.inl v)) = i, token B v + 3 * #{k | x (.inr (.inr k)) = i}) := by
  simp only [sum_filter, Fintype.sum_sum_type, size, Sum.elim_inl, Sum.elim_inr, card_filter,
    mul_sum]
  simp

private theorem selects_of_fills (ht : ∀ g, Function.Injective (t g)) (hq : q ≤ m)
    (hB : 60 * (m + 1) ^ 3 ≤ B) (h : Fills (size B t) (room B t)) : ∃ sel, Selects t sel := by
  obtain ⟨x, hx⟩ := h
  let A (i : Bins m q) : Finset (Fin m × Fin 3) := {p | x (.inl p) = i}
  let R (i : Bins m q) : Finset (Fin (3 * q)) := {v | x (.inr (.inl v)) = i}
  let Z (i : Bins m q) : Finset (Fin q) := {k | x (.inr (.inr k)) = i}
  have hB₁ : 9 * m + 3 < B := lt_of_lt_of_le (by ring_nf; omega) hB
  have hB₂ : 3 * (3 * m) ^ 2 < B := lt_of_lt_of_le (by ring_nf; omega) hB
  have hA (i) : #(A i) ≤ 3 * m := (card_le_univ _).trans (by simp [mul_comm])
  have hR (i) : #(R i) ≤ 3 * m := (card_le_univ _).trans (by simpa using hq)
  have hZ (i) : #(Z i) ≤ m := (card_le_univ _).trans (by simpa using hq)
  -- The digits of the total size of the pieces in a bin.
  have digits (i : Bins m q) :
      (#(A i) + 3 * #(Z i)) + B * ((#(A i) + #(R i)) + B * (
        (∑ p ∈ A i, (t p.1 p.2 : ℕ) + ∑ v ∈ R i, (v : ℕ)) + B * (
          (∑ p ∈ A i, (t p.1 p.2 : ℕ) ^ 2 + ∑ v ∈ R i, (v : ℕ) ^ 2) + B * (
            ∑ p ∈ A i, (t p.1 p.2 : ℕ) ^ 3 + ∑ v ∈ R i, (v : ℕ) ^ 3)))) = room B t i := by
    rw [← hx, sum_size, sum_add_distrib, sum_token B _ fun p : Fin m × Fin 3 => (t p.1 p.2 : ℕ),
      sum_token B _ fun v : Fin (3 * q) => (v : ℕ), ← card_eq_sum_ones]
    ring
  -- The bin of an element holds one token, and that token belongs to a triple.
  have hsel (v : Fin (3 * q)) : ∃ g, x (.inr (.inl v)) = .inl g := by
    cases hv : x (.inr (.inl v)) with
    | inl g => exact ⟨g, rfl⟩
    | inr u =>
      have h := digits (.inr u)
      have hA := hA (.inr u)
      have hR := hR (.inr u)
      have hZ := hZ (.inr u)
      have hv : 1 ≤ #(R (.inr u)) := card_pos.2 ⟨v, by simp [R, hv]⟩
      rw [room, Sum.elim_inr, token, add_comm _ 1] at h
      obtain ⟨h₀, h⟩ := peel (by omega) (by omega) h
      have := (peel (by omega) (by omega) h).1
      omega
  choose sel hsel using hsel
  -- The bin of a triple holds the elements of the triple if it holds a token of an element.
  have image (v : Fin (3 * q)) : R (.inl (sel v)) = univ.image (t (sel v)) := by
    have h := digits (.inl (sel v))
    have hA := hA (.inl (sel v))
    have hR := hR (.inl (sel v))
    have hZ := hZ (.inl (sel v))
    have hv : 1 ≤ #(R (.inl (sel v))) := card_pos.2 ⟨v, by simp [R, hsel]⟩
    rw [room, Sum.elim_inl, sum_add_distrib, sum_token B _ fun j => (t (sel v) j : ℕ),
      ← card_eq_sum_ones, card_univ, Fintype.card_fin, add_comm _ 3] at h
    obtain ⟨h₀, h⟩ := peel (by omega) (by omega) h
    obtain ⟨h₁, h⟩ := peel (by omega) (by omega) h
    have hA₀ : A (.inl (sel v)) = ∅ := card_eq_zero.1 (by omega)
    have hR₃ : #(R (.inl (sel v))) = 3 := by omega
    simp only [hA₀, sum_empty, zero_add] at h
    have bound {ι : Type} (s : Finset ι) (f : ι → Fin (3 * q)) (hs : #s = 3) :
        ∑ a ∈ s, (f a : ℕ) < B ∧ ∑ a ∈ s, (f a : ℕ) ^ 2 < B := by
      have hf (a) (_ : a ∈ s) : (f a : ℕ) ≤ 3 * m := by omega
      have h₁ := sum_le_card_nsmul s (fun a => (f a : ℕ)) (3 * m) hf
      have h₂ := sum_le_card_nsmul s (fun a => (f a : ℕ) ^ 2) ((3 * m) ^ 2)
        fun a ha => Nat.pow_le_pow_left (hf a ha) 2
      rw [hs, smul_eq_mul] at h₁ h₂
      exact ⟨by omega, h₂.trans_lt hB₂⟩
    have b₁ := bound (R (.inl (sel v))) id hR₃
    have b₂ := bound univ (t (sel v)) (by simp)
    obtain ⟨h₂, h⟩ := peel b₁.1 b₂.1 h
    obtain ⟨h₃, h⟩ := peel b₁.2 b₂.2 h
    exact image_of_power_sums (ht _) hR₃ h₂ h₃ h
  refine ⟨sel, fun v => ?_, fun v j => ?_⟩
  · have : v ∈ R (.inl (sel v)) := by simp [R, hsel]
    simpa [image] using this
  · have : t (sel v) j ∈ R (.inl (sel v)) := by simp [image]
    simpa [R, hsel] using this

private theorem fills_of_selects (ht : ∀ g, Function.Injective (t g)) {sel : Fin (3 * q) → Fin m}
    (h : Selects t sel) : Fills (size B t) (room B t) := by
  classical
  obtain ⟨hcov, hsel⟩ := h
  let S : Finset (Fin m) := univ.image sel
  have hS (v : Fin (3 * q)) : sel v ∈ S := mem_image_of_mem _ (mem_univ v)
  -- The elements covered by a triple of the cover are its three entries.
  have fiber {g : Fin m} (hg : g ∈ S) (v : Fin (3 * q)) : sel v = g ↔ ∃ j, t g j = v := by
    obtain ⟨u, -, rfl⟩ := mem_image.1 hg
    exact ⟨fun h => h ▸ hcov v, fun ⟨j, hj⟩ => hj ▸ hsel u j⟩
  have card : #S = q := by
    have h := card_eq_sum_card_fiberwise (f := sel) (s := univ) (t := S) fun v _ => hS v
    have h₃ (g) (hg : g ∈ S) : #{v | sel v = g} = 3 := by
      rw [show ({v | sel v = g} : Finset _) = univ.image (t g) by ext v; simp [fiber hg],
        card_image_of_injective _ (ht g), card_univ, Fintype.card_fin]
    rw [sum_congr rfl h₃, card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at h
    omega
  let e : S ≃ Fin q := S.equivFinOfCardEq card
  let x : Items m q → Bins m q :=
    Sum.elim (fun p => if p.1 ∈ S then .inr (t p.1 p.2) else .inl p.1)
      (Sum.elim (fun v => .inl (sel v)) fun k => .inl (e.symm k))
  have hx₁ (p) : x (.inl p) = if p.1 ∈ S then .inr (t p.1 p.2) else .inl p.1 := rfl
  have hx₂ (v) : x (.inr (.inl v)) = .inl (sel v) := rfl
  have hx₃ (k) : x (.inr (.inr k)) = .inl (e.symm k : Fin m) := rfl
  refine ⟨x, fun i => ?_⟩
  rw [sum_size]
  rcases i with g | v
  · by_cases hg : g ∈ S
    · have h₁ : ({p | x (.inl p) = .inl g} : Finset (Fin m × Fin 3)) = ∅ := by
        refine filter_eq_empty_iff.2 fun p _ h => ?_
        rw [hx₁] at h
        split_ifs at h with hp
        exact hp (Sum.inl_injective h ▸ hg)
      have h₂ : ({v | x (.inr (.inl v)) = .inl g} : Finset (Fin (3 * q))) =
          univ.image (t g) := by
        ext v
        simp [hx₂, fiber hg]
      have h₃ : ({k | x (.inr (.inr k)) = .inl g} : Finset (Fin q)) = {e ⟨g, hg⟩} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hx₃, Sum.inl.injEq]
        rw [← Equiv.symm_apply_eq, Subtype.ext_iff]
      rw [h₁, h₂, h₃, sum_empty, zero_add, sum_image (ht g).injOn, card_singleton]
      simp [room, sum_add_distrib]
    · have h₁ : ({p | x (.inl p) = .inl g} : Finset (Fin m × Fin 3)) =
          univ.image fun j => (g, j) := by
        ext ⟨g', j⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, hx₁]
        constructor
        · intro h
          split_ifs at h with hp
          exact ⟨j, (Sum.inl_injective h).symm, rfl⟩
        · rintro ⟨j, rfl, rfl⟩
          simp [hg]
      have h₂ : ({v | x (.inr (.inl v)) = .inl g} : Finset (Fin (3 * q))) = ∅ :=
        filter_eq_empty_iff.2 fun v _ h => hg (Sum.inl_injective h ▸ hS v)
      have h₃ : ({k | x (.inr (.inr k)) = .inl g} : Finset (Fin q)) = ∅ :=
        filter_eq_empty_iff.2 fun k _ h => hg (Sum.inl_injective h ▸ (e.symm k).2)
      rw [h₁, h₂, h₃, sum_image fun a _ b _ h => (Prod.mk.inj h).2]
      simp [room]
  · obtain ⟨j, hj⟩ := hcov v
    have h₁ : ({p | x (.inl p) = .inr v} : Finset (Fin m × Fin 3)) = {(sel v, j)} := by
      ext ⟨g, k⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq, hx₁]
      constructor
      · intro h
        split_ifs at h with hp
        obtain rfl := (fiber hp v).2 ⟨k, Sum.inr_injective h⟩
        exact ⟨rfl, ht _ ((Sum.inr_injective h).trans hj.symm)⟩
      · rintro ⟨rfl, rfl⟩
        rw [ite_eq_left (hS v), hj]
    have h₂ : ({u | x (.inr (.inl u)) = .inr v} : Finset (Fin (3 * q))) = ∅ :=
      filter_eq_empty_iff.2 fun u _ h => Sum.inl_ne_inr h
    have h₃ : ({k | x (.inr (.inr k)) = .inr v} : Finset (Fin q)) = ∅ :=
      filter_eq_empty_iff.2 fun k _ h => Sum.inl_ne_inr h
    rw [h₁, h₂, h₃, sum_singleton, hj]
    simp [room]

private theorem le_of_selects {sel : Fin (3 * q) → Fin m} (h : Selects t sel) : q ≤ m := by
  choose j hj using h.1
  have := Fintype.card_le_of_injective (fun v => (sel v, j v)) fun u v huv => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj huv
    rw [← hj u, ← hj v, h₁, h₂]
  simp only [Fintype.card_fin, Fintype.card_prod] at this
  omega

end Packing

open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

-- Entry `j` of the triple `g`.
private def entry (C : List (List ℕ)) (g j : ℕ) : ℕ := (C.getD g []).getD j 0

private theorem entry_eq {C : List (List ℕ)} (g : Fin C.length) {j : ℕ} (hj : j < C[g].length) :
    entry C g j = C[g][j] := by
  rw [entry, List.getD_eq_getElem _ _ g.isLt]
  exact List.getD_eq_getElem _ _ hj

private theorem exists_table {q : ℕ} {C : List (List ℕ)}
    (h : ExactCoverBy3Sets.WellFormed (q, C)) :
    ∃ t : Fin C.length → Fin 3 → Fin (3 * q), (∀ g, Function.Injective (t g)) ∧
      ∀ g j, (t g j : ℕ) = entry C g j := by
  have hC (g : Fin C.length) := h C[g] (List.getElem_mem g.isLt)
  have he (g : Fin C.length) (j : Fin 3) := entry_eq g (j.isLt.trans_eq (hC g).1.symm)
  refine ⟨fun g j => ⟨entry C g j, ?_⟩, fun g i j hij => ?_, fun _ _ => rfl⟩
  · rw [he]
    exact (hC g).2.2 _ (List.getElem_mem _)
  · have h := congrArg Fin.val hij
    simp only [he] at h
    exact Fin.ext ((hC g).2.1.getElem_inj_iff.1 h)

private theorem cover_iff {q : ℕ} {C : List (List ℕ)}
    (h : ExactCoverBy3Sets.WellFormed (q, C)) {t : Fin C.length → Fin 3 → Fin (3 * q)}
    (ht : ∀ g j, (t g j : ℕ) = entry C g j) :
    ExactCoverBy3SetsFeasible (q, C) ↔ ∃ sel, Selects t sel := by
  classical
  have mem (g : Fin C.length) (v : Fin (3 * q)) : (v : ℕ) ∈ C[g] ↔ ∃ j, t g j = v := by
    have hlen : C[g].length = 3 := (h C[g] (List.getElem_mem g.isLt)).1
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, hv⟩
      exact ⟨⟨j, by omega⟩, Fin.ext (by rw [ht, entry_eq g hj, hv])⟩
    · rintro ⟨j, rfl⟩
      have hj := j.isLt.trans_eq hlen.symm
      exact ⟨j, hj, by rw [ht, entry_eq g hj]⟩
  constructor
  · rintro ⟨sub, hsub, hcov⟩
    choose s hs hu using fun v : Fin (3 * q) => hcov v v.isLt
    let sel (v : Fin (3 * q)) : Fin C.length :=
      ⟨C.idxOf (s v), List.idxOf_lt_length_iff.2 (hsub.subset (hs v).1)⟩
    have hget (v) : C[sel v] = s v := List.getElem_idxOf (sel v).isLt
    refine ⟨sel, fun v => (mem _ v).1 ((hget v).symm ▸ (hs v).2), fun v j => ?_⟩
    have hm := (mem (sel v) _).2 ⟨j, rfl⟩
    rw [hget] at hm
    simp only [sel, ← hu _ _ ⟨(hs v).1, hm⟩]
  · rintro ⟨sel, hcov, hsel⟩
    refine ⟨C.filter fun s => ∃ v, C[sel v] = s, List.filter_sublist, fun x hx => ?_⟩
    refine ⟨C[sel ⟨x, hx⟩], ⟨List.mem_filter.2 ⟨List.getElem_mem _, by simp⟩,
      (mem (sel ⟨x, hx⟩) ⟨x, hx⟩).2 (hcov _)⟩, ?_⟩
    rintro s ⟨hs, hxs⟩
    obtain ⟨v, rfl⟩ := of_decide_eq_true (List.mem_filter.1 hs).2
    obtain ⟨j, hj⟩ := (mem (sel v) ⟨x, hx⟩).1 hxs
    exact congrArg (fun g : Fin C.length => C[g]) (hj ▸ hsel v j).symm

/-! ### The instance built from a list of triples -/

-- The base of the digits for `m` triples.
private def base (m : ℕ) : ℕ := 60 * (m + 1) ^ 3

private def scale (m : ℕ) : ℕ := base m ^ 5

private def bins (q : ℕ) (C : List (List ℕ)) : ℕ := C.length + 3 * q

private def chains (q : ℕ) (C : List (List ℕ)) : ℕ := bins q C + (C.length * 3 + (3 * q + q))

-- The room in bin `i`: first the bins of the triples, then those of the elements.
private def space (C : List (List ℕ)) (i : ℕ) : ℕ :=
  if i < C.length then
    token (base C.length) (entry C i 0) + token (base C.length) (entry C i 1) +
      token (base C.length) (entry C i 2) + 3
  else token (base C.length) (i - C.length) + 1

-- The length of the weighted part of chain `c`: first the fillers, then the items.
private def len (q : ℕ) (C : List (List ℕ)) (c : ℕ) : ℕ :=
  if c < bins q C then (bins q C - c) * (24 * scale C.length) - space C c
  else if c - bins q C < C.length * 3 then
    token (base C.length) (entry C ((c - bins q C) / 3) ((c - bins q C) % 3)) + 1
  else if c - bins q C - C.length * 3 < 3 * q then
    token (base C.length) (c - bins q C - C.length * 3)
  else 3

private def build (q : ℕ) (C : List (List ℕ)) :
    ChainsUnitSerialBatchingWeightedCompletionInstance :=
  gadget (chains q C) (bins q C * (24 * scale C.length)) (scale C.length) (bins q C) (len q C)

private def binEquiv (q : ℕ) (C : List (List ℕ)) : Fin (bins q C) ≃ Bins C.length q :=
  finSumFinEquiv.symm

private def chainEquiv (q : ℕ) (C : List (List ℕ)) :
    Fin (chains q C) ≃ Fin (bins q C) ⊕ Items C.length q :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finSumFinEquiv.symm)))

section Build

variable {q : ℕ} {C : List (List ℕ)} {t : Fin C.length → Fin 3 → Fin (3 * q)}

private theorem space_eq (ht : ∀ g j, (t g j : ℕ) = entry C g j) (i : Fin (bins q C)) :
    space C i = room (base C.length) t (binEquiv q C i) := by
  obtain ⟨i, rfl⟩ := (binEquiv q C).symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases i with g | v
  · have hg : ((binEquiv q C).symm (.inl g) : ℕ) = g := rfl
    simp only [space, hg, g.isLt, ↓reduceIte, room, Sum.elim_inl, Fin.sum_univ_three, ht,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  · have hv : ((binEquiv q C).symm (.inr v) : ℕ) = C.length + v := rfl
    simp [space, hv, room]

private theorem len_eq (ht : ∀ g j, (t g j : ℕ) = entry C g j) (c : Fin (chains q C)) :
    len q C c = Sum.elim (fun i : Fin (bins q C) => (bins q C - i) * (24 * scale C.length) -
      room (base C.length) t (binEquiv q C i)) (size (base C.length) t) (chainEquiv q C c) := by
  obtain ⟨x, rfl⟩ := (chainEquiv q C).symm.surjective c
  rw [Equiv.apply_symm_apply]
  rcases x with i | ⟨g, j⟩ | v | k
  · have hi : ((chainEquiv q C).symm (.inl i) : ℕ) = i := rfl
    rw [Sum.elim_inl, ← space_eq ht, len, hi, ite_eq_left i.isLt]
  · have hp : ((chainEquiv q C).symm (.inr (.inl (g, j))) : ℕ) =
        bins q C + (j + 3 * g) := rfl
    have h₁ : (j : ℕ) + 3 * g < C.length * 3 := by omega
    have h₂ : ((j : ℕ) + 3 * g) / 3 = g := by omega
    have h₃ : ((j : ℕ) + 3 * g) % 3 = j := by omega
    simp [len, hp, h₁, h₂, h₃, size, ht]
  · have hv : ((chainEquiv q C).symm (.inr (.inr (.inl v))) : ℕ) =
        bins q C + (C.length * 3 + v) := rfl
    simp [len, hv, size]
  · have hk : ((chainEquiv q C).symm (.inr (.inr (.inr k))) : ℕ) =
        bins q C + (C.length * 3 + (3 * q + k)) := rfl
    simp [len, hk, size]

private theorem digit_lt {B k a x : ℕ} (ha : a < B) (hx : x < B ^ k) : a + B * x < B ^ (k + 1) :=
  calc a + B * x < B + B * x := Nat.add_lt_add_right ha _
    _ = B * (x + 1) := by ring
    _ ≤ B * B ^ k := Nat.mul_le_mul_left B hx
    _ = B ^ (k + 1) := by ring

private theorem token_lt {m v : ℕ} (hv : v ≤ 3 * m) : token (base m) v < scale m := by
  have h₃ : v ^ 3 < base m := (Nat.pow_le_pow_left hv 3).trans_lt (by unfold base; ring_nf; omega)
  have h₂ : v ^ 2 < base m := (Nat.pow_le_pow_left hv 2).trans_lt (by unfold base; ring_nf; omega)
  have h₁ : v < base m := hv.trans_lt (by unfold base; ring_nf; omega)
  have h₀ : 1 < base m := by unfold base; ring_nf; omega
  have := digit_lt (k := 4) (by omega : 0 < base m) (digit_lt h₀ (digit_lt h₁ (digit_lt h₂
    (k := 1) (by simpa using h₃))))
  simpa [token, scale] using this

private theorem build_feasible_iff (hw : ExactCoverBy3Sets.WellFormed (q, C))
    (hq : q ≤ C.length) :
    ChainsUnitSerialBatchingWeightedCompletionFeasible (build q C) ↔
      ExactCoverBy3SetsFeasible (q, C) := by
  obtain ⟨t, hinj, ht⟩ := exists_table hw
  set s := 24 * scale C.length with hs
  let r : Fin (bins q C) → ℕ := room (base C.length) t ∘ binEquiv q C
  let l : Fin (bins q C) ⊕ Items C.length q → ℕ :=
    Sum.elim (fun i => (bins q C - i) * s - r i) (size (base C.length) t)
  have hlen : (fun c : Fin (chains q C) => len q C c) = l ∘ chainEquiv q C :=
    funext (len_eq ht)
  have tok (v : Fin (3 * q)) : 0 < token (base C.length) v ∧
      token (base C.length) v < scale C.length := by
    refine ⟨Nat.mul_pos ?_ (by omega), token_lt (by omega)⟩
    unfold base
    positivity
  have hroom (i) : 2 * room (base C.length) t i < s := by
    rcases i with g | v
    · have h₀ := tok (t g 0)
      have h₁ := tok (t g 1)
      have h₂ := tok (t g 2)
      simp only [room, Sum.elim_inl, Fin.sum_univ_three]
      omega
    · have := tok v
      simp only [room, Sum.elim_inr]
      omega
  have hfill (i : Fin (bins q C)) : s ≤ (bins q C - i) * s ∧ (bins q C - i) * s ≤ bins q C * s :=
    ⟨Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul_right _ (Nat.sub_le _ _)⟩
  have hl (c : Fin (chains q C)) : 1 ≤ len q C c ∧ len q C c ≤ bins q C * s := by
    rw [show len q C c = _ from congrFun hlen c, Function.comp_apply]
    rcases chainEquiv q C c with i | c
    · have h₁ : 2 * r i < s := hroom _
      have h₂ := hfill i
      simp only [l, Sum.elim_inl]
      omega
    · have h : 0 < bins q C ∧ 1 ≤ size (base C.length) t c ∧ size (base C.length) t c ≤ s := by
        have hs₀ : 0 < scale C.length := Nat.zero_lt_of_lt (token_lt (Nat.zero_le _))
        unfold bins
        rcases c with ⟨g, j⟩ | v | k
        · have := g.isLt
          have := tok (t g j)
          simp only [size, Sum.elim_inl]
          omega
        · have := v.isLt
          have := tok v
          simp only [size, Sum.elim_inl, Sum.elim_inr]
          omega
        · have := k.isLt
          simp only [size, Sum.elim_inr]
          omega
      exact ⟨h.2.1, h.2.2.trans (Nat.le_mul_of_pos_left _ h.1)⟩
  have hsum : ∑ c : Fin (chains q C), len q C c =
      12 * scale C.length * (bins q C * (bins q C + 1)) := by
    have h₁ : ∑ i, ((bins q C - i) * s - r i) + ∑ i, r i =
        ∑ i : Fin (bins q C), (bins q C - i) * s := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
      have h₁ : 2 * r i < s := hroom _
      have h₂ := hfill i
      omega
    have h₂ : ∑ i, r i = ∑ c, size (base C.length) t c := by
      refine ((binEquiv q C).sum_comp (room (base C.length) t)).trans ?_
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, size, room, Sum.elim_inl,
        Sum.elim_inr, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
      ring
    have h₃ : ∑ i : Fin (bins q C), (bins q C - i) * s =
        12 * scale C.length * (bins q C * (bins q C + 1)) := by
      rw [Fin.sum_univ_eq_sum_range fun i => (bins q C - i) * s, ← sum_mul, ← sum_steps, hs]
      ring
    rw [show ∑ c : Fin (chains q C), len q C c = _ from congrArg (fun f => ∑ c, f c) hlen,
      ← h₃, ← h₁, h₂]
    exact ((chainEquiv q C).sum_comp l).trans (Fintype.sum_sum_type _)
  rw [build, gadget_feasible_iff hl hsum, hlen, fills_comp, cover_iff hw ht]
  exact (fillers_iff (r := r) fun i => hroom _).trans ((fills_bins (binEquiv q C)).trans
    ⟨selects_of_fills hinj hq le_rfl, fun ⟨_, h⟩ => fills_of_selects hinj h⟩)

end Build

/-! ### The reduction -/

private def good (q : ℕ) (s : List ℕ) : Bool :=
  decide (s.length = 3) && ((decide (s.getD 0 0 < 3 * q) && (decide (s.getD 1 0 < 3 * q) &&
    decide (s.getD 2 0 < 3 * q))) && (!decide (s.getD 0 0 = s.getD 1 0) &&
      (!decide (s.getD 0 0 = s.getD 2 0) && !decide (s.getD 1 0 = s.getD 2 0))))

private theorem good_iff (q : ℕ) (s : List ℕ) :
    good q s = true ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < 3 * q := by
  by_cases hs : s.length = 3
  · obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hs
    simp [good]
    tauto
  · simp [good, hs]

-- The number of malformed triples plus the excess of `q` over the number of triples.
private def faults (a : ExactCoverBy3SetsInstance) : ℕ :=
  (a.2.flatMap fun s => if good a.1 s then [] else [0]).length + (a.1 - a.2.length)

private theorem faults_eq_zero_iff (a : ExactCoverBy3SetsInstance) :
    faults a = 0 ↔ ExactCoverBy3Sets.WellFormed a ∧ a.1 ≤ a.2.length := by
  simp only [faults, Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le, List.length_eq_zero_iff,
    List.flatMap_eq_nil_iff, ExactCoverBy3Sets.WellFormed, ← good_iff]
  simp

-- An instance with faults goes to a malformed instance. The minimum only bounds the output for
-- such instances.
private def reduce (a : ExactCoverBy3SetsInstance) :
    ChainsUnitSerialBatchingWeightedCompletionInstance :=
  if faults a = 0 then build (min a.1 a.2.length) a.2 else (([0], [], 0, 0), [])

private theorem reduce_iff (a : ExactCoverBy3SetsInstance) :
    (WellFormed (reduce a) ∧ ChainsUnitSerialBatchingWeightedCompletionFeasible (reduce a)) ↔
      ExactCoverBy3Sets.WellFormed a ∧ ExactCoverBy3SetsFeasible a := by
  unfold reduce
  split_ifs with h
  · obtain ⟨hw, hq⟩ := (faults_eq_zero_iff a).1 h
    rw [min_eq_left hq, build_feasible_iff hw hq]
    exact and_congr_left' (iff_of_true (gadget_wellFormed _ _ _ _ _) hw)
  · refine ⟨fun hb => absurd (hb.1.2.1 0 (by simp)) (by decide), fun hf => ?_⟩
    obtain ⟨t, -, ht⟩ := exists_table hf.1
    obtain ⟨sel, hsel⟩ := (cover_iff hf.1 ht).1 hf.2
    exact absurd ((faults_eq_zero_iff a).2 ⟨hf.1, le_of_selects hsel⟩) h

/-! ### The reduction runs in polynomial time -/

section Poly

open Polynomial (C X)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open BitstringEncoding ComplexityTheory

variable {α : Type} [BitstringEncoding α]

private theorem polyPow {f : α → ℕ} (hf : PolyRaw f) (k : ℕ) : PolyRaw fun a => f a ^ k :=
  (PolyRaw.polyEval (X ^ k) hf).congr fun a => by simp

private theorem polyMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem polyDecideLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem polyDecideEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem polyIf {β : Type} [BitstringEncoding β] {p : α → Prop} [DecidablePred p]
    {f g : α → β} (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by simp

private theorem polyGet : PolyRaw fun p : List ℕ × ℕ => p.1.getD p.2 0 := by
  have head : PolyRaw fun l : List ℕ => l.headD 0 := by
    refine ⟨firstFrame, polyFirstFrame, fun l => ?_⟩
    cases l with
    | nil => rfl
    | cons x l =>
      rw [PolyRaw.encode_cons, firstFrame_delimit]
      rfl
  refine (PolyRaw.dropTakeOne.comp head).congr fun p => ?_
  rw [List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases p.1[p.2]? <;> rfl

private theorem polyEntry : PolyRaw fun p : List (List ℕ) × ℕ × ℕ => entry p.1 p.2.1 p.2.2 := by
  have row : PolyRaw fun p : List (List ℕ) × ℕ => p.1.getD p.2 [] := by
    refine (PolyRaw.dropTakeOne.comp PolyRaw.flatten).congr fun p => ?_
    rw [List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
    cases p.1[p.2]? <;> simp
  exact (((PolyRaw.fst.pair PolyRaw.snd_fst).comp row).pair PolyRaw.snd_snd).comp polyGet

private theorem polyBase {m : α → ℕ} (hm : PolyRaw m) : PolyRaw fun a => base (m a) :=
  (PolyRaw.const 60).natMul (polyPow (hm.comp PolyRaw.succ) 3)

private theorem polyToken {b v : α → ℕ} (hb : PolyRaw b) (hv : PolyRaw v) :
    PolyRaw fun a => token (b a) (v a) :=
  hb.natMul ((PolyRaw.const 1).natAdd (hb.natMul (hv.natAdd (hb.natMul
    ((polyPow hv 2).natAdd (hb.natMul (polyPow hv 3)))))))

private theorem polyLen {q c : α → ℕ} {T : α → List (List ℕ)} (hq : PolyRaw q) (hT : PolyRaw T)
    (hc : PolyRaw c) : PolyRaw fun a => len (q a) (T a) (c a) := by
  have hm : PolyRaw fun a => (T a).length := hT.comp PolyRaw.length
  have hn : PolyRaw fun a => bins (q a) (T a) := hm.natAdd ((PolyRaw.const 3).natMul hq)
  have hb := polyBase hm
  have hs : PolyRaw fun a => 24 * scale (T a).length := (PolyRaw.const 24).natMul (polyPow hb 5)
  have tok {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
      PolyRaw fun a => token (base (T a).length) (entry (T a) (i a) (j a)) :=
    polyToken hb ((hT.pair (hi.pair hj)).comp polyEntry)
  have hspace : PolyRaw fun a => space (T a) (c a) :=
    polyIf (polyDecideLt hc hm)
      ((((tok hc (PolyRaw.const 0)).natAdd (tok hc (PolyRaw.const 1))).natAdd
        (tok hc (PolyRaw.const 2))).natAdd (PolyRaw.const 3))
      ((polyToken hb (hc.natSub hm)).comp PolyRaw.succ)
  have hk := hc.natSub hn
  have h₃ := hm.natMul (PolyRaw.const 3)
  exact polyIf (polyDecideLt hc hn) (((hn.natSub hc).natMul hs).natSub hspace)
    (polyIf (polyDecideLt hk h₃)
      ((tok (hk.natDiv (PolyRaw.const 3)) (polyMod hk (PolyRaw.const 3))).comp PolyRaw.succ)
      (polyIf (polyDecideLt (hk.natSub h₃) ((PolyRaw.const 3).natMul hq))
        (polyToken hb (hk.natSub h₃)) (PolyRaw.const 3)))

private theorem polyGadget {c k e n : α → ℕ} {l : α → ℕ → ℕ} (hc : PolyRaw c) (hk : PolyRaw k)
    (he : PolyRaw e) (hn : PolyRaw n) (hl : PolyRaw fun p : α × ℕ => l p.1 p.2)
    {r : Polynomial ℕ} (hr : ∀ a, c a * k a ≤ r.eval (bitEncode a).length) :
    PolyRaw fun a => gadget (c a) (k a) (e a) (n a) (l a) := by
  have hN : PolyRaw fun a => List.range (c a * k a) := PolyRaw.range (hc.natMul hk) r hr
  have hones : PolyRaw fun a => (List.range (c a * k a)).map fun _ => 1 :=
    PolyRaw.listMap (f := fun _ _ => 1) hN (PolyRaw.const 1)
  have hpairs : PolyRaw fun a => (List.range (c a * k a)).flatMap fun i =>
      (List.range (c a * k a)).flatMap fun j =>
        if i < j ∧ i / k a = j / k a then [(i, j)] else [] := by
    have hi : PolyRaw fun p : (α × ℕ) × ℕ => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
    have hj : PolyRaw fun p : (α × ℕ) × ℕ => p.2 := PolyRaw.snd
    have hK : PolyRaw fun p : (α × ℕ) × ℕ => k p.1.1 := (PolyRaw.fst.comp PolyRaw.fst).comp hk
    refine PolyRaw.listFlatMap hN (PolyRaw.listFlatMap (h := fun p : α × ℕ =>
      List.range (c p.1 * k p.1)) (PolyRaw.fst.comp hN) (polyIf ?_ (hi.pair hj).singleton
        PolyRaw.nil))
    exact (PolyRaw.boolOp and (polyDecideLt hi hj)
      (polyDecideEq (hi.natDiv hK) (hj.natDiv hK))).congr fun p => by simp
  have hweights : PolyRaw fun a => (List.range (c a * k a)).map fun j =>
      if j % k a + 1 = l a (j / k a) then l a (j / k a) else 0 := by
    have hK : PolyRaw fun p : α × ℕ => k p.1 := PolyRaw.fst.comp hk
    have hL : PolyRaw fun p : α × ℕ => l p.1 (p.2 / k p.1) :=
      (PolyRaw.fst.pair (PolyRaw.snd.natDiv hK)).comp hl
    exact PolyRaw.listMap hN (polyIf (polyDecideEq ((polyMod PolyRaw.snd hK).comp PolyRaw.succ) hL)
      hL (PolyRaw.const 0))
  have hbudget : PolyRaw fun a => budget (e a) (n a) :=
    ((PolyRaw.const 24).natMul (polyPow he 2)).natMul
      (((hn.natMul (hn.comp PolyRaw.succ)).natMul (hn.natAdd (PolyRaw.const 2))).natMul
        (((PolyRaw.const 3).natMul hn).natAdd (PolyRaw.const 5)))
  exact (hones.pair (hpairs.pair (((PolyRaw.const 24).natMul he).pair hbudget))).pair hweights

private theorem polyFaults : PolyRaw faults := by
  have get (i : ℕ) : PolyRaw fun p : ℕ × List ℕ => p.2.getD i 0 :=
    (PolyRaw.snd.pair (PolyRaw.const i)).comp polyGet
  have lt (i : ℕ) : PolyRaw fun p : ℕ × List ℕ => decide (p.2.getD i 0 < 3 * p.1) :=
    polyDecideLt (get i) ((PolyRaw.const 3).natMul PolyRaw.fst)
  have ne (i j : ℕ) : PolyRaw fun p : ℕ × List ℕ => !decide (p.2.getD i 0 = p.2.getD j 0) :=
    PolyRaw.boolOp (fun b _ => !b) (polyDecideEq (get i) (get j)) (PolyRaw.const true)
  have hgood : PolyRaw fun p : ℕ × List ℕ => good p.1 p.2 :=
    PolyRaw.boolOp and (polyDecideEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3))
      (PolyRaw.boolOp and (PolyRaw.boolOp and (lt 0) (PolyRaw.boolOp and (lt 1) (lt 2)))
        (PolyRaw.boolOp and (ne 0 1) (PolyRaw.boolOp and (ne 0 2) (ne 1 2))))
  have hbad : PolyRaw fun p : ExactCoverBy3SetsInstance × List ℕ =>
      if good p.1.1 p.2 then ([] : List ℕ) else [0] :=
    PolyRaw.ite (((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp hgood)
      (PolyRaw.const []) (PolyRaw.const [0])
  have hall : PolyRaw fun a : ExactCoverBy3SetsInstance =>
      a.2.flatMap fun s => if good a.1 s then ([] : List ℕ) else [0] :=
    PolyRaw.listFlatMap PolyRaw.snd hbad
  exact (hall.comp PolyRaw.length).natAdd (PolyRaw.fst.natSub (PolyRaw.snd.comp PolyRaw.length))

private theorem polyReduce : PolyRaw reduce := by
  have hT : PolyRaw fun a : ExactCoverBy3SetsInstance => a.2 := PolyRaw.snd
  have hm := hT.comp PolyRaw.length
  have hq : PolyRaw fun a : ExactCoverBy3SetsInstance => min a.1 a.2.length :=
    (PolyRaw.fst.natSub (PolyRaw.fst.natSub hm)).congr fun a => Nat.sub_sub_eq_min _ _
  have he : PolyRaw fun a : ExactCoverBy3SetsInstance => scale a.2.length :=
    polyPow (polyBase hm) 5
  have hn : PolyRaw fun a : ExactCoverBy3SetsInstance => bins (min a.1 a.2.length) a.2 :=
    hm.natAdd ((PolyRaw.const 3).natMul hq)
  have hc : PolyRaw fun a : ExactCoverBy3SetsInstance => chains (min a.1 a.2.length) a.2 :=
    hn.natAdd ((hm.natMul (PolyRaw.const 3)).natAdd (((PolyRaw.const 3).natMul hq).natAdd hq))
  -- The number of jobs is at most this polynomial in the number of triples.
  let r : Polynomial ℕ := C 11 * X * (C 4 * X * (C 24 * (C 60 * (X + 1) ^ 3) ^ 5))
  have hr (a : ExactCoverBy3SetsInstance) : chains (min a.1 a.2.length) a.2 *
      (bins (min a.1 a.2.length) a.2 * (24 * scale a.2.length)) ≤ r.eval (bitEncode a).length := by
    have hle : a.2.length ≤ (bitEncode a).length := by
      have := PolyRaw.length_le_encode_list a.2
      rw [PolyRaw.encode_prod, List.length_append]
      omega
    refine le_trans ?_ (MetaMathlibExt.TM2Composition.eval_mono r hle)
    have hr : r.eval a.2.length = 11 * a.2.length * (4 * a.2.length * (24 * scale a.2.length)) := by
      simp [r, scale, base]
    have hmin := min_le_right a.1 a.2.length
    rw [hr]
    exact Nat.mul_le_mul (by unfold chains bins; omega)
      (Nat.mul_le_mul_right _ (by unfold bins; omega))
  exact polyIf (polyDecideEq polyFaults (PolyRaw.const 0))
    (polyGadget hc (hn.natMul ((PolyRaw.const 24).natMul he)) he hn
      (polyLen (PolyRaw.fst.comp hq) (PolyRaw.fst.comp hT) PolyRaw.snd) hr) (PolyRaw.const _)

private theorem exactCover_reduction :
    Cslib.Complexity.PolyManyOneRed exactCoverBy3SetsDec
      chainsUnitSerialBatchingWeightedCompletionDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := ExactCoverBy3SetsInstance) x).elim
    (([0], [], 0, 0), []) reduce), ?_, fun x => ?_⟩
  · exact (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_list polyCanonical_nat))) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))) polyReduce _).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  · rw [Bool.eq_iff_iff]
    simp only [exactCoverBy3SetsDec, chainsUnitSerialBatchingWeightedCompletionDec,
      bitDecode_bitEncode, decide_eq_true_eq]
    cases bitDecode (α := ExactCoverBy3SetsInstance) x with
    | none =>
      exact iff_of_false Bool.false_ne_true fun h => absurd (h.1.2.1 0 (by simp)) (by decide)
    | some a => simpa using (reduce_iff a).symm

end Poly

/-- **SAT reduces to SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL
WEIGHTED COMPLETION TIME.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: per Brucker and Knust, *Complexity results for scheduling
problems*, class "Serial batching problems",
$1|\mathrm{chains}; p_j = 1; \text{s-batch}|\sum w_j C_j$ is NP-hard in the strong sense, citing
Albers and Brucker (1993). -/
public theorem satDec_polyManyOneRed_chainsUnitSerialBatchingWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsUnitSerialBatchingWeightedCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
    exactCover_reduction

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion
