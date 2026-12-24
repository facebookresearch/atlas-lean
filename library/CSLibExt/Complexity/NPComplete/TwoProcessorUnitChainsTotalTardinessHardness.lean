/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i`

This module proves `satDec_polyManyOneRed_twoProcessorUnitChainsTotalTardiness`, a
polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`) to
`twoProcessorUnitChainsTotalTardinessDec`. The reduction is derived here; it starts from the
3-COLOR instances of `Cslib.Complexity.Karp.reduceCol`. `TwoProcessorUnitChainsTotalTardinessMemNP`
proves membership in `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness

open Finset
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)
open ChainsUnitTaskTardiness (IsChainLike ImmediatePredecessor)

/-! ### Coded jobs -/

-- A job is coded by its chain, its key and its due date. The jobs of a chain are processed by
-- increasing key.
private abbrev Job := (ℕ × ℕ × ℕ) × ℕ × ℕ

-- Job `x` comes before job `y`: they share a chain and `x` has the smaller key.
private def Before (x y : Job) : Bool := decide (x.1 = y.1 ∧ x.2.1 < y.2.1)

-- The arcs between the positions of the jobs of a list.
private def arcs (J : List Job) : List (ℕ × ℕ) :=
  J.zipIdx.flatMap fun p => (J.zipIdx.filter fun q => Before p.1 q.1).map fun q => (p.2, q.2)

private def instOf (J : List Job) (K : ℕ) : PrecedenceUnitTaskTardinessInstance :=
  ((J.map fun x => (1, 1, x.2.2), K), arcs J)

-- A schedule of the coded jobs `J` with cost at most `K`: the coded job `x` starts at time `τ x`.
private def Meets (J : List Job) (K : ℕ) (τ : Job → ℕ) : Prop :=
  (∀ u, #{x ∈ J.toFinset | τ x = u} ≤ 2) ∧
    (∀ x ∈ J, ∀ y ∈ J, x.1 = y.1 → x.2.1 < y.2.1 → τ x < τ y) ∧
    ∑ x ∈ J.toFinset, (τ x + 1 - x.2.2) ≤ K

section Coded

variable {J : List Job} {K : ℕ}

private def jobAt (t : Task (instOf J K).1) : Job :=
  J[(t : ℕ)]'(by simpa [instOf] using t.2)

private theorem jobAt_mem (t : Task (instOf J K).1) : jobAt t ∈ J := List.getElem_mem _

private theorem exists_jobAt {x : Job} (hx : x ∈ J) :
    ∃ t : Task (instOf J K).1, jobAt t = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨⟨i, by simpa [instOf] using hi⟩, rfl⟩

private theorem mem_arcs {p : ℕ × ℕ} : p ∈ arcs J ↔ ∃ (h₁ : p.1 < J.length) (h₂ : p.2 < J.length),
    J[p.1].1 = J[p.2].1 ∧ J[p.1].2.1 < J[p.2].2.1 := by
  simp only [arcs, List.mem_flatMap, List.mem_map, List.mem_filter, Before, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, i⟩, hx, ⟨y, k⟩, ⟨hy, hc⟩, rfl⟩
    obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hx)
    obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hy)
    exact ⟨h₁, h₂, by simpa only [e₁, e₂] using hc⟩
  · rintro ⟨h₁, h₂, h⟩
    exact ⟨(J[p.1], p.1), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h₁),
      (J[p.2], p.2), ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h₂), h⟩, rfl⟩

private theorem prec_iff (t t' : Task (instOf J K).1) : Prec (instOf J K) t t' ↔
    (jobAt t).1 = (jobAt t').1 ∧ (jobAt t).2.1 < (jobAt t').2.1 := by
  have h (t : Task (instOf J K).1) : (t : ℕ) < J.length := by simpa [instOf] using t.2
  exact mem_arcs.trans ⟨fun ⟨_, _, h⟩ => h, fun h' => ⟨h t, h t', h'⟩⟩

-- When no two jobs of `J` share both chain and key, the instance of `J` is well formed, and it is
-- feasible exactly when the coded jobs have a schedule within `K`.
private theorem instOf_iff (hJ : (J.map fun x => (x.1, x.2.1)).Nodup) :
    WellFormed (instOf J K) ∧ TwoProcessorUnitChainsTotalTardinessFeasible (instOf J K) ↔
      ∃ τ, Meets J K τ := by
  have hkey : ∀ t t' : Task (instOf J K).1, (jobAt t).1 = (jobAt t').1 →
      (jobAt t).2.1 = (jobAt t').2.1 → t = t' := fun t t' h₁ h₂ => by
    have := (List.Nodup.getElem_inj_iff hJ (i := t) (j := t') (hi := by simpa [instOf] using t.2)
      (hj := by simpa [instOf] using t'.2)).mp (by
        simp only [List.getElem_map]; exact Prod.ext h₁ h₂)
    exact Fin.ext this
  have hinj : Function.Injective (jobAt : Task (instOf J K).1 → Job) := fun t t' h =>
    hkey t t' (by rw [h]) (by rw [h])
  have himg : univ.map ⟨_, hinj⟩ = J.toFinset := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, List.mem_toFinset]
    exact ⟨fun ⟨t, h⟩ => h ▸ jobAt_mem t, exists_jobAt⟩
  have hget (t : Task (instOf J K).1) : (instOf J K).1.1.get t = (1, 1, (jobAt t).2.2) :=
    List.getElem_map _
  have hlen (t : Task (instOf J K).1) : taskLength (instOf J K).1 t = 1 := by
    rw [taskLength, hget]
  have hwt (t : Task (instOf J K).1) : weight (instOf J K).1 t = 1 := by rw [weight, hget]
  have hdue (t : Task (instOf J K).1) : deadline (instOf J K).1 t = (jobAt t).2.2 := by
    rw [deadline, hget]
  have hwf : WellFormed (instOf J K) := by
    refine ⟨fun x hx => ?_, fun p hp => ?_,
      { irrefl := fun t h => ?_, trans := fun t t' t'' h h' => ?_ },
      fun t' a b ha hb => ?_, fun t a b ha hb => ?_⟩
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨rfl, rfl⟩
    · obtain ⟨h₁, h₂, -⟩ := mem_arcs.mp hp
      simpa [instOf] using ⟨h₁, h₂⟩
    · exact lt_irrefl _ ((prec_iff t t).mp h).2
    · rw [prec_iff] at h h' ⊢
      exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
    · have h₁ := (prec_iff _ _).mp ha.1
      have h₂ := (prec_iff _ _).mp hb.1
      have hc := h₁.1.trans h₂.1.symm
      rcases lt_trichotomy (jobAt a).2.1 (jobAt b).2.1 with h | h | h
      · exact absurd ⟨(prec_iff _ _).mpr ⟨hc, h⟩, hb.1⟩ (ha.2 b)
      · exact hkey a b hc h
      · exact absurd ⟨(prec_iff _ _).mpr ⟨hc.symm, h⟩, ha.1⟩ (hb.2 a)
    · have h₁ := (prec_iff _ _).mp ha.1
      have h₂ := (prec_iff _ _).mp hb.1
      have hc := h₁.1.symm.trans h₂.1
      rcases lt_trichotomy (jobAt a).2.1 (jobAt b).2.1 with h | h | h
      · exact absurd ⟨ha.1, (prec_iff _ _).mpr ⟨hc, h⟩⟩ (hb.2 a)
      · exact hkey a b hc h
      · exact absurd ⟨hb.1, (prec_iff _ _).mpr ⟨hc.symm, h⟩⟩ (ha.2 b)
  rw [and_iff_right hwf, TwoProcessorUnitChainsTotalTardinessFeasible,
    (hinj.surjective_comp_right (γ := ℕ)).exists]
  refine exists_congr fun τ => and_congr (forall_congr' fun u => ?_) (and_congr ?_ ?_)
  · rw [← himg, filter_map, card_map]
    refine iff_of_eq (congrArg (#· ≤ 2) (filter_congr fun t _ => ?_))
    simp only [hlen, Function.comp_apply, Function.Embedding.coeFn_mk]
    omega
  · constructor
    · intro h x hx y hy hc hk
      obtain ⟨t, rfl⟩ := exists_jobAt (K := K) hx
      obtain ⟨t', rfl⟩ := exists_jobAt (K := K) hy
      have := h t t' ((prec_iff _ _).mpr ⟨hc, hk⟩)
      rwa [hlen] at this
    · intro h t t' ht
      obtain ⟨hc, hk⟩ := (prec_iff _ _).mp ht
      rw [hlen]
      exact h _ (jobAt_mem t) _ (jobAt_mem t') hc hk
  · rw [← himg, sum_map, sum_filter]
    refine iff_of_eq (congrArg (· ≤ K) (sum_congr rfl fun t _ => ?_))
    simp only [hlen, hwt, hdue, Function.comp_apply, Function.Embedding.coeFn_mk, mul_one]
    split_ifs <;> omega

end Coded

/-! ### Two jobs per slot -/

-- `S` holds `2 * H` jobs with at most two in a slot, job `x` being completed at time `τ x + 1`.
private theorem load {ι : Type*} {S : Finset ι} {τ : ι → ℕ} {H : ℕ}
    (hcap : ∀ u, #{x ∈ S | τ x = u} ≤ 2) (hS : #S = 2 * H) :
    ∑ u ∈ range H, 2 * (u + 1) ≤ ∑ x ∈ S, (τ x + 1) ∧
      (∑ x ∈ S, (τ x + 1) = ∑ u ∈ range H, 2 * (u + 1) → ∀ u < H, #{x ∈ S | τ x = u} = 2) := by
  have hrev : ∑ u ∈ range H, 2 * (H - u) = ∑ u ∈ range H, 2 * (u + 1) := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun u hu => by have := mem_range.mp hu; omega
  have hpair : ∑ u ∈ range H, 2 * (u + 1) + ∑ u ∈ range H, 2 * (H - u) = 2 * H * (H + 1) := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => 2 * (H + 1)) fun u hu => by
      have := mem_range.mp hu; omega, sum_const, card_range, smul_eq_mul]
    ring
  have hle : ∀ u ∈ range H, #{x ∈ S | τ x = u} * (H - u) ≤ 2 * (H - u) := fun u _ =>
    Nat.mul_le_mul_right _ (hcap u)
  have hfib : ∑ x ∈ S, (H - τ x) = ∑ u ∈ range H, #{x ∈ S | τ x = u} * (H - u) := by
    simp_rw [card_filter, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · have := mem_range.not.mp h; omega
  have hsum : 2 * H * (H + 1) ≤ ∑ x ∈ S, (τ x + 1) + ∑ x ∈ S, (H - τ x) := by
    rw [← hS, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => by omega
  have htot := sum_le_sum hle
  rw [← hfib] at htot
  refine ⟨by linarith, fun heq u hu => ?_⟩
  have := (sum_eq_sum_iff_of_le hle).mp (by rw [← hfib]; linarith) u (mem_range.mpr hu)
  exact Nat.eq_of_mul_eq_mul_right (by omega) this

private theorem load_le {ι : Type*} {S : Finset ι} {τ : ι → ℕ} {H : ℕ}
    (hcap : ∀ u, #{x ∈ S | τ x = u} ≤ 2) (hlt : ∀ x ∈ S, τ x < H) :
    ∑ x ∈ S, (τ x + 1) ≤ ∑ u ∈ range H, 2 * (u + 1) := by
  rw [← sum_fiberwise_of_maps_to fun x hx => mem_range.mpr (hlt x hx)]
  refine sum_le_sum fun u _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hcap u)

/-! ### The jobs of the reduction -/

section Gadget

variable (n : ℕ) (R : ℕ → ℕ → ℕ × ℕ × ℕ)

private def gap (a : ℕ) : ℕ := a * (a + 2 * n + 2)

private def horizon : ℕ := n * (9 * n + 4)

private def clock (u : ℕ) : Job := ((0, 0, 3), u, u + 1)

private def wall (a : ℕ) : Job := ((0, 0, 4), a, gap n (a + 1))

private def piece (a j y : ℕ) : Job :=
  (R a j, a * (4 * n + 2) + y, if y < n + 1 + a then horizon n else 0)

private def jobs : List Job :=
  (List.range (horizon n)).map clock ++ (List.range n).map (wall n) ++
    (List.range n).flatMap fun a => (List.range 3).flatMap fun j =>
      (List.range (n + 1 + a)).flatMap fun x =>
        [piece n R a j x, piece n R a j (n + 1 + a + x)]

variable {n R}

private theorem gap_succ (a : ℕ) : gap n (a + 1) = gap n a + 2 * (n + 1 + a) + 1 := by
  unfold gap; ring

private theorem gap_lt {a b : ℕ} (h : a < b) : gap n a + 2 * (n + 1 + a) + 1 ≤ gap n b := by
  rw [← gap_succ]
  exact Nat.mul_le_mul h (by omega)

private theorem horizon_eq : horizon n = gap n n + 2 * (n * (3 * n + 1)) := by
  unfold horizon gap; ring

private theorem mem_jobs {x : Job} : x ∈ jobs n R ↔ (∃ u < horizon n, x = clock u) ∨
    (∃ a < n, x = wall n a) ∨ ∃ a < n, ∃ j < 3, ∃ y < 2 * (n + 1 + a), x = piece n R a j y := by
  simp only [jobs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc]
  refine or_congr ⟨fun ⟨u, h, e⟩ => ⟨u, h, e.symm⟩, fun ⟨u, h, e⟩ => ⟨u, h, e.symm⟩⟩
    (or_congr ⟨fun ⟨u, h, e⟩ => ⟨u, h, e.symm⟩, fun ⟨u, h, e⟩ => ⟨u, h, e.symm⟩⟩ ?_)
  constructor
  · rintro ⟨a, ha, j, hj, x, hx, rfl | rfl⟩
    · exact ⟨a, ha, j, hj, x, by omega, rfl⟩
    · exact ⟨a, ha, j, hj, _, by omega, rfl⟩
  · rintro ⟨a, ha, j, hj, y, hy, rfl⟩
    by_cases h : y < n + 1 + a
    · exact ⟨a, ha, j, hj, y, h, .inl rfl⟩
    · exact ⟨a, ha, j, hj, y - (n + 1 + a), by omega, .inr (by congr; omega)⟩

-- The rows of the three blocks of a label differ from each other and from the chains of the clock
-- and wall jobs.
private def Rows (n : ℕ) (R : ℕ → ℕ → ℕ × ℕ × ℕ) : Prop :=
  ∀ a < n, ∀ j < 3, (R a j).2.2 < 3 ∧ ∀ i < 3, R a i = R a j → i = j

private theorem key_inj {a a' y y' : ℕ} (hy : y < 4 * n + 2) (hy' : y' < 4 * n + 2)
    (h : a * (4 * n + 2) + y = a' * (4 * n + 2) + y') : a = a' ∧ y = y' := by
  rcases lt_trichotomy a a' with h' | rfl | h'
  · have := Nat.mul_le_mul_right (4 * n + 2) (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at this
    omega
  · exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right (4 * n + 2) (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at this
    omega

private theorem nodup_jobs (hR : Rows n R) :
    ((jobs n R).map fun x => (x.1, x.2.1)).Nodup := by
  have hd {α β : Type} {l : List α} {f : α → List β} (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
      (h : ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ f a, x ∈ f b → a = b) : (l.flatMap f).Nodup :=
    List.nodup_flatMap.mpr ⟨hf, hl.pairwise_of_forall_ne fun a ha b hb hab x hx hx' =>
      hab (h a ha b hb x hx hx')⟩
  -- The keys of the pieces of one block.
  have hk {a j : ℕ} {p : (ℕ × ℕ × ℕ) × ℕ} (ha : a < n) (hp : p ∈ (List.range (n + 1 + a)).flatMap
      fun x => [piece n R a j x, piece n R a j (n + 1 + a + x)].map fun x => (x.1, x.2.1)) :
      ∃ y < 4 * n + 2, p = (R a j, a * (4 * n + 2) + y) := by
    simp only [List.mem_flatMap, List.mem_range, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    obtain ⟨x, hx, rfl | rfl⟩ := hp
    · exact ⟨x, by omega, rfl⟩
    · exact ⟨n + 1 + a + x, by omega, rfl⟩
  simp only [jobs, List.map_append, List.map_map, List.map_flatMap]
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) (hd List.nodup_range (fun a ha =>
    hd List.nodup_range (fun j hj => hd List.nodup_range (fun x hx => ?_) ?_) ?_) ?_) ?_
  · exact List.nodup_range.map fun u v h => congrArg (·.2) h
  · exact List.nodup_range.map fun u v h => congrArg (·.2) h
  · intro p hp hp'
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a, -, h⟩ := List.mem_map.mp hp'
    simp [clock, wall] at h
  · simp [piece]
  · intro x hx x' hx' p hp hp'
    simp only [piece, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_range] at hp hp' hx hx'
    rcases hp with rfl | rfl <;> rcases hp' with h | h <;> have := congrArg (·.2) h <;>
      dsimp only at this <;> omega
  · intro j hj i hi p hp hp'
    rw [List.mem_range] at ha hj hi
    obtain ⟨y, -, rfl⟩ := hk ha hp
    obtain ⟨y', -, h⟩ := hk ha hp'
    exact (hR a ha i hi).2 j hj (congrArg (·.1) h)
  · intro a ha b hb p hp hp'
    simp only [List.mem_flatMap (l := List.range 3)] at hp hp'
    rw [List.mem_range] at ha hb
    obtain ⟨j, -, hp⟩ := hp
    obtain ⟨i, -, hp'⟩ := hp'
    obtain ⟨y, hy, rfl⟩ := hk ha hp
    obtain ⟨y', hy', h⟩ := hk hb hp'
    exact (key_inj hy hy' (congrArg (·.2) h)).1
  · intro p hp hp'
    simp only [List.mem_flatMap (l := List.range n), List.mem_flatMap (l := List.range 3)] at hp'
    obtain ⟨a, ha, j, hj, hp'⟩ := hp'
    rw [List.mem_range] at ha hj
    obtain ⟨y, -, rfl⟩ := hk ha hp'
    have := (hR a ha j hj).1
    rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨u, -, h⟩ := List.mem_map.mp hp <;>
      have := congrArg (·.1.2.2) h <;> simp only [Function.comp_apply, clock, wall] at this <;>
      omega

-- Pairs of jobs at distance half a block: a label, a block of that label, an offset.
private def cells (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (range n).sigma fun a => range 3 ×ˢ range (n + 1 + a)

private theorem mem_cells {a j x : ℕ} : ⟨a, j, x⟩ ∈ cells n ↔ a < n ∧ j < 3 ∧ x < n + 1 + a := by
  simp [cells]

private theorem sum_cells (f : ℕ → ℕ) :
    ∑ p ∈ cells n, f p.1 = ∑ a ∈ range n, 3 * ((n + 1 + a) * f a) := by
  rw [cells, sum_sigma]
  exact sum_congr rfl fun a _ => by simp [mul_assoc]

private theorem sum_flatMap_range (g : Job → ℕ) (m : ℕ) (f : ℕ → List Job) :
    (((List.range m).flatMap f).map g).sum = ∑ i ∈ range m, ((f i).map g).sum := by
  induction m <;> simp_all [List.range_succ, sum_range_succ]

private theorem sum_jobs (hR : Rows n R) (g : Job → ℕ) : ∑ x ∈ (jobs n R).toFinset, g x =
    ∑ u ∈ range (horizon n), g (clock u) + ∑ a ∈ range n, g (wall n a) +
      ∑ p ∈ cells n, (g (piece n R p.1 p.2.1 p.2.2) +
        g (piece n R p.1 p.2.1 (n + 1 + p.1 + p.2.2))) := by
  have hmap (m : ℕ) (f : ℕ → Job) :
      (((List.range m).map f).map g).sum = ∑ i ∈ range m, g (f i) := by
    rw [List.map_map]
    rfl
  rw [List.sum_toFinset _ (nodup_jobs hR).of_map, jobs, List.map_append, List.map_append,
    List.sum_append, List.sum_append, hmap, hmap]
  simp only [sum_flatMap_range, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, cells, sum_sigma, sum_product]

private theorem card_jobs (hR : Rows n R) : #(jobs n R).toFinset = 2 * horizon n := by
  have h : ∀ m, ∑ a ∈ range m, 3 * ((n + 1 + a) * 2) = 3 * (m * (2 * n + 1 + m)) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  rw [card_eq_sum_ones, sum_jobs hR, sum_cells fun _ => 2, h]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  unfold horizon
  ring

/-! ### The cost bound -/

private def budget (n : ℕ) : ℕ :=
  (3 * (horizon n * (horizon n + 1)) +
    2 * n * (9 * (n * n) + 6 * (n * (n + 1)) + 2 * ((n + 1) * (n - 1)))) / 12

private theorem le_budget_iff {c : ℕ} : c ≤ budget n ↔
    2 * c + (∑ u ∈ range (horizon n), (u + 1) + ∑ a ∈ range n, gap n (a + 1)) ≤
      ∑ u ∈ range (horizon n), 2 * (u + 1) + ∑ p ∈ cells n, (n + 1 + p.1) := by
  have h₁ : ∑ u ∈ range (horizon n), 2 * (u + 1) = horizon n * (horizon n + 1) := by
    have h := sum_range_id_mul_two (horizon n + 1)
    rw [sum_range_succ'] at h
    simp only [← mul_sum, Nat.add_zero, Nat.add_sub_cancel] at h ⊢
    linarith
  have h₁' := mul_sum (range (horizon n)) (fun u => u + 1) 2
  have h₂ : ∀ m, 6 * ∑ a ∈ range m, 3 * ((n + 1 + a) * (n + 1 + a)) + 4 * m =
      6 * ∑ a ∈ range m, gap n (a + 1) + 18 * (n * n) * m + 12 * n * (m * (m + 1)) +
        4 * (m * m * m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, Nat.mul_add, Nat.mul_add, gap]
      linarith
  have h₃ : 2 * n * (9 * (n * n) + 6 * (n * (n + 1)) + 2 * ((n + 1) * (n - 1))) + 4 * n =
      18 * (n * n) * n + 12 * n * (n * (n + 1)) + 4 * (n * n * n) := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]; ring
  have h₄ := h₂ n
  rw [sum_cells fun a => n + 1 + a, budget, Nat.le_div_iff_mul_le (by norm_num)]
  constructor <;> intro h <;> linarith

/-! ### From a schedule to a selection -/

-- `ρ` picks one of the three blocks of each label. A row picked at one label is picked at every
-- earlier label where it occurs.
private def Selects (n : ℕ) (R : ℕ → ℕ → ℕ × ℕ × ℕ) (ρ : ℕ → ℕ) : Prop :=
  (∀ a < n, ρ a < 3) ∧ ∀ a a' j, a < a' → a' < n → j < 3 → R a j = R a' (ρ a') → j = ρ a

private theorem piece_mem {a j y : ℕ} (ha : a < n) (hj : j < 3) (hy : y < 2 * (n + 1 + a)) :
    piece n R a j y ∈ jobs n R :=
  mem_jobs.mpr (.inr (.inr ⟨a, ha, j, hj, y, hy, rfl⟩))

private theorem clock_mem {u : ℕ} (hu : u < horizon n) : clock u ∈ jobs n R :=
  mem_jobs.mpr (.inl ⟨u, hu, rfl⟩)

private theorem wall_mem {a : ℕ} (ha : a < n) : wall n a ∈ jobs n R :=
  mem_jobs.mpr (.inr (.inl ⟨a, ha, rfl⟩))

section Tight

variable {τ : Job → ℕ}

-- The pieces of a block are at least as far apart as their numbers.
private theorem piece_add_le (h : Meets (jobs n R) (budget n) τ) {a j y k : ℕ} (ha : a < n)
    (hj : j < 3) (hy : y + k < 2 * (n + 1 + a)) :
    τ (piece n R a j y) + k ≤ τ (piece n R a j (y + k)) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := ih (by omega)
    have := h.2.1 _ (piece_mem ha hj (show y + k < _ by omega)) _ (piece_mem ha hj hy) rfl
      (by simp only [piece]; omega)
    omega

-- A schedule within the budget starts every clock and wall job on time, runs every block without
-- interruption, and uses both machines in every slot.
private theorem tight (hR : Rows n R) (h : Meets (jobs n R) (budget n) τ) :
    (∀ u < horizon n, τ (clock u) = u) ∧ (∀ a < n, τ (wall n a) + 1 = gap n (a + 1)) ∧
      (∀ a < n, ∀ j < 3, ∀ x < n + 1 + a,
        τ (piece n R a j (n + 1 + a + x)) = τ (piece n R a j x) + (n + 1 + a)) ∧
      ∀ u < horizon n, #{x ∈ (jobs n R).toFinset | τ x = u} = 2 := by
  obtain ⟨hload, hfull⟩ := load h.1 (card_jobs hR)
  have hc := le_budget_iff.mp h.2.2
  rw [sum_jobs hR] at hc hload hfull
  have h₁ : ∀ u ∈ range (horizon n), τ (clock u) + 1 ≤
      2 * (τ (clock u) + 1 - (clock u).2.2) + (u + 1) := fun u _ => by
    simp only [clock]; omega
  have h₂ : ∀ a ∈ range n, τ (wall n a) + 1 ≤
      2 * (τ (wall n a) + 1 - (wall n a).2.2) + gap n (a + 1) := fun a _ => by
    simp only [wall]; omega
  have h₃ : ∀ p ∈ cells n, (τ (piece n R p.1 p.2.1 p.2.2) + 1 +
      (τ (piece n R p.1 p.2.1 (n + 1 + p.1 + p.2.2)) + 1)) + (n + 1 + p.1) ≤
      2 * (τ (piece n R p.1 p.2.1 p.2.2) + 1 - (piece n R p.1 p.2.1 p.2.2).2.2 +
        (τ (piece n R p.1 p.2.1 (n + 1 + p.1 + p.2.2)) + 1 -
          (piece n R p.1 p.2.1 (n + 1 + p.1 + p.2.2)).2.2)) := by
    rintro ⟨a, j, x⟩ hp
    obtain ⟨ha, hj, hx⟩ := mem_cells.mp hp
    have := piece_add_le h ha hj (show x + (n + 1 + a) < _ by omega)
    rw [Nat.add_comm x] at this
    have h0 : (piece n R a j (n + 1 + a + x)).2.2 = 0 := by simp [piece]
    simp only [h0]
    omega
  have s₁ := sum_le_sum h₁
  have s₂ := sum_le_sum h₂
  have s₃ := sum_le_sum h₃
  have e₁ := sum_eq_sum_iff_of_le h₁
  have e₂ := sum_eq_sum_iff_of_le h₂
  have e₃ := sum_eq_sum_iff_of_le h₃
  simp only [sum_add_distrib, ← mul_sum] at hc hload hfull s₁ s₂ s₃ e₁ e₂ e₃
  refine ⟨fun u hu => ?_, fun a ha => ?_, fun a ha j hj x hx => ?_, hfull (by omega)⟩
  · have := e₁.mp (by omega) u (mem_range.mpr hu)
    simp only [clock] at this ⊢
    omega
  · have := e₂.mp (by omega) a (mem_range.mpr ha)
    simp only [wall] at this ⊢
    omega
  · have := e₃.mp (by omega) ⟨a, j, x⟩ (mem_cells.mpr ⟨ha, hj, hx⟩)
    have h0 : (piece n R a j (n + 1 + a + x)).2.2 = 0 := by simp [piece]
    have hle := piece_add_le h ha hj (show x + (n + 1 + a) < _ by omega)
    rw [Nat.add_comm x] at hle
    simp only [h0] at this
    omega

-- The pieces of a block follow each other without a gap.
private theorem piece_line (hR : Rows n R) (h : Meets (jobs n R) (budget n) τ) {a j y : ℕ}
    (ha : a < n) (hj : j < 3) (hy : y < 2 * (n + 1 + a)) :
    τ (piece n R a j y) = τ (piece n R a j 0) + y := by
  have ht := (tight hR h).2.2.1 a ha j hj
  have hlow : ∀ x < n + 1 + a, τ (piece n R a j x) = τ (piece n R a j 0) + x := fun x hx => by
    have h₁ := piece_add_le h ha hj (show 0 + x < _ by omega)
    have h₂ := piece_add_le h ha hj (show x + (n + 1 + a - x) < _ by omega)
    rw [Nat.zero_add] at h₁
    rw [show x + (n + 1 + a - x) = n + 1 + a + 0 by omega, ht 0 (by omega)] at h₂
    omega
  by_cases hx : y < n + 1 + a
  · exact hlow y hx
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hx)
    rw [ht x (by omega), hlow x (by omega)]
    omega

private theorem piece_inj (hR : Rows n R) {a a' j j' y y' : ℕ} (ha : a < n) (ha' : a' < n)
    (hj : j < 3) (hj' : j' < 3) (hy : y < 2 * (n + 1 + a)) (hy' : y' < 2 * (n + 1 + a'))
    (h : piece n R a j y = piece n R a' j' y') : a = a' ∧ j = j' ∧ y = y' := by
  obtain ⟨rfl, rfl⟩ := key_inj (by omega) (by omega) (congrArg (·.2.1) h)
  exact ⟨rfl, (hR a ha j' hj').2 j hj (congrArg (·.1) h), rfl⟩

-- Beside the clock job, a slot holds one job at most.
private theorem slot_unique (hR : Rows n R) (h : Meets (jobs n R) (budget n) τ) {u : ℕ}
    (hu : u < horizon n) {x y : Job} (hx : x ∈ jobs n R) (hy : y ∈ jobs n R) (hxu : τ x = u)
    (hyu : τ y = u) (hx' : x.1 ≠ (0, 0, 3)) (hy' : y.1 ≠ (0, 0, 3)) : x = y := by
  by_contra hne
  have hs : ({clock u, x, y} : Finset Job) ⊆ {z ∈ (jobs n R).toFinset | τ z = u} := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp only [mem_filter, List.mem_toFinset]
    exacts [⟨clock_mem hu, (tight hR h).1 u hu⟩, ⟨hx, hxu⟩, ⟨hy, hyu⟩]
  have hc := (card_le_card hs).trans (h.1 u)
  rw [card_insert_of_notMem, card_pair hne] at hc
  · omega
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => hx' (e ▸ rfl), fun e => hy' (e ▸ rfl)⟩

private theorem row_ne (hR : Rows n R) {a j : ℕ} (ha : a < n) (hj : j < 3) {c : ℕ} (hc : 3 ≤ c) :
    R a j ≠ (0, 0, c) := fun e => by
  have := (hR a ha j hj).1
  rw [e] at this
  exact absurd this (not_lt.mpr hc)

-- No piece runs in the slot of a wall job.
private theorem piece_ne_wall (hR : Rows n R) (h : Meets (jobs n R) (budget n) τ) {a b j y : ℕ}
    (ha : a < n) (hj : j < 3) (hy : y < 2 * (n + 1 + a)) (hb : b < n) :
    τ (piece n R a j y) + 1 ≠ gap n (b + 1) := fun e => by
  have hw := (tight hR h).2.1 b hb
  have hu : gap n (b + 1) ≤ horizon n := by
    rw [horizon_eq]
    exact (Nat.mul_le_mul hb (by omega) : gap n (b + 1) ≤ gap n n).trans (Nat.le_add_right _ _)
  have := slot_unique hR h (u := τ (wall n b)) (by omega) (piece_mem ha hj hy) (wall_mem hb)
    (by omega) rfl (row_ne hR ha hj le_rfl) (by simp [wall])
  exact row_ne hR ha hj (by norm_num) (congrArg (·.1) this)

-- Every slot outside the walls runs a piece.
private theorem exists_piece (hR : Rows n R) (h : Meets (jobs n R) (budget n) τ) {u : ℕ}
    (hu : u < horizon n) (hw : ∀ b < n, u + 1 ≠ gap n (b + 1)) :
    ∃ a < n, ∃ j < 3, ∃ y < 2 * (n + 1 + a), τ (piece n R a j y) = u := by
  have hc := (tight hR h).2.2.2 u hu
  obtain ⟨x, hx, hne⟩ := exists_mem_ne (by omega : 1 < #{x ∈ (jobs n R).toFinset | τ x = u})
    (clock u)
  simp only [mem_filter, List.mem_toFinset] at hx
  obtain ⟨hx, hxu⟩ := hx
  rcases mem_jobs.mp hx with ⟨v, hv, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨a, ha, j, hj, y, hy, rfl⟩
  · rw [(tight hR h).1 v hv] at hxu
    exact absurd (by rw [hxu]) hne
  · have := (tight hR h).2.1 b hb
    exact absurd (by omega) (hw b hb)
  · exact ⟨a, ha, j, hj, y, hy, hxu⟩

private theorem gap_le_horizon {a : ℕ} (ha : a ≤ n) : gap n a ≤ horizon n := by
  rw [horizon_eq]
  exact (Nat.mul_le_mul ha (by omega) : gap n a ≤ gap n n).trans (Nat.le_add_right _ _)

-- A slot strictly inside a gap is not the slot of a wall job.
private theorem ne_wall {a b u : ℕ} (h₁ : gap n a ≤ u) (h₂ : u + 1 < gap n (a + 1)) :
    u + 1 ≠ gap n (b + 1) := by
  rcases Nat.lt_or_ge b a with h | h
  · have : gap n (b + 1) ≤ gap n a := Nat.mul_le_mul h (by omega)
    omega
  · have : gap n (a + 1) ≤ gap n (b + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

-- The gap of a label is filled by one block of that label.
private theorem exists_block (hR : Rows n R) (h : Meets (jobs n R) (budget n) τ) {a : ℕ}
    (ha : a < n) : ∃ j < 3, τ (piece n R a j 0) = gap n a := by
  have hgs := gap_succ (n := n) a
  have hgH := gap_le_horizon (show a + 1 ≤ n from ha)
  -- A slot of the gap that no block runs into is the first slot of some block.
  have hopen {u : ℕ} (hu : gap n a ≤ u) (hu' : u + 1 < gap n (a + 1))
      (hpre : ∀ a' < n, ∀ j' < 3, ∀ y < 2 * (n + 1 + a') - 1,
        τ (piece n R a' j' y) + 1 ≠ u) :
      ∃ a' < n, ∃ j' < 3, τ (piece n R a' j' 0) = u := by
    obtain ⟨b, hb, j, hj, y, hy, e⟩ := exists_piece hR h (by omega) fun _ _ => ne_wall hu hu'
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · exact ⟨b, hb, j, hj, e⟩
    · have h₁ := piece_line hR h hb hj hy
      have h₂ := piece_line hR h hb hj (show y - 1 < _ by omega)
      exact absurd (by omega) (hpre b hb j hj (y - 1) (by omega))
  obtain ⟨b, hb, j, hj, e⟩ := hopen le_rfl (by omega) fun a' ha' j' hj' y hy e => by
    cases a with
    | zero => simp [gap] at e
    | succ a => exact piece_ne_wall hR h ha' hj' (by omega) (by omega) e
  rcases lt_trichotomy b a with hba | rfl | hba
  · -- A shorter block leaves room that the next block overflows.
    obtain ⟨c, hc, i, hi, e'⟩ := hopen (u := gap n a + 2 * (n + 1 + b)) (by omega) (by omega)
      fun a' ha' j' hj' y hy e' => by
        have h₁ := piece_line hR h hb hj (show 2 * (n + 1 + b) - 1 < _ by omega)
        have := piece_inj hR ha' hb hj' hj (by omega) (by omega) (slot_unique hR h
          (u := gap n a + 2 * (n + 1 + b) - 1) (by omega)
          (piece_mem ha' hj' (show y < _ by omega))
          (piece_mem hb hj (show 2 * (n + 1 + b) - 1 < _ by omega)) (by omega) (by omega)
          (row_ne hR ha' hj' le_rfl) (row_ne hR hb hj le_rfl))
        obtain ⟨rfl, -, rfl⟩ := this
        omega
    have h₁ := piece_line hR h hc hi (show 2 * (a - b) < _ by omega)
    exact absurd (by omega) (piece_ne_wall hR h hc hi (show 2 * (a - b) < _ by omega) ha)
  · exact ⟨j, hj, e⟩
  · have h₁ := piece_line hR h hb hj (show 2 * (n + 1 + a) < _ by omega)
    exact absurd (by omega) (piece_ne_wall hR h hb hj (show 2 * (n + 1 + a) < _ by omega) ha)

private theorem exists_selects (hR : Rows n R) (h : Meets (jobs n R) (budget n) τ) :
    ∃ ρ, Selects n R ρ := by
  choose! ρ hρ hτ using fun a (ha : a < n) => exists_block hR h ha
  have hgap : ∀ m u, u < gap n m → ∃ b < m, gap n b ≤ u ∧ u < gap n (b + 1) := fun m u => by
    induction m with
    | zero => simp [gap]
    | succ m ih =>
      intro hu
      by_cases hm : u < gap n m
      · obtain ⟨b, hb, h⟩ := ih hm
        exact ⟨b, by omega, h⟩
      · exact ⟨m, by omega, by omega, hu⟩
  refine ⟨ρ, hρ, fun a a' j haa ha' hj e => ?_⟩
  have ha : a < n := by omega
  have hlt := h.2.1 _ (piece_mem ha hj (show 0 < _ by omega)) _
    (piece_mem ha' (hρ a' ha') (show 0 < _ by omega)) e
    (by simp only [piece]; have := Nat.mul_lt_mul_of_pos_right haa (show 0 < 4 * n + 2 by omega)
        omega)
  rw [hτ a' ha'] at hlt
  obtain ⟨b, hb, h₁, h₂⟩ := hgap a' _ hlt
  have hbn : b < n := by omega
  have hne := piece_ne_wall hR h ha hj (show 0 < _ by omega) hbn
  have hgs := gap_succ (n := n) b
  have hgH := gap_le_horizon (show b + 1 ≤ n from hbn)
  have hl := piece_line hR h hbn (hρ b hbn)
    (show τ (piece n R a j 0) - gap n b < 2 * (n + 1 + b) by omega)
  have := piece_inj hR ha hbn hj (hρ b hbn) (by omega) (by omega) (slot_unique hR h
    (u := τ (piece n R a j 0)) (by omega) (piece_mem ha hj (show 0 < _ by omega))
    (piece_mem hbn (hρ b hbn) (show τ (piece n R a j 0) - gap n b < 2 * (n + 1 + b) by omega)) rfl
    (by rw [hl, hτ b hbn]; omega) (row_ne hR ha hj le_rfl) (row_ne hR hbn (hρ b hbn) le_rfl))
  obtain ⟨rfl, rfl, -⟩ := this
  rfl

end Tight

/-! ### From a selection to a schedule -/

section Placed

variable {ρ : ℕ → ℕ}

-- The start of block `j` of label `a`: a picked block fills the gap of its label, and the two
-- other blocks follow each other behind the last wall, in the order of the labels.
private def start (n : ℕ) (ρ : ℕ → ℕ) (a j : ℕ) : ℕ :=
  if j = ρ a then gap n a
  else gap n n + 2 * (a * (a + 2 * n + 1)) + if j = (ρ a + 1) % 3 then 0 else 2 * (n + 1 + a)

private def place (n : ℕ) (R : ℕ → ℕ → ℕ × ℕ × ℕ) (ρ : ℕ → ℕ) (x : Job) : ℕ :=
  if x.1 = (0, 0, 3) then x.2.1
  else if x.1 = (0, 0, 4) then gap n (x.2.1 + 1) - 1
  else start n ρ (x.2.1 / (4 * n + 2)) (if x.1 = R (x.2.1 / (4 * n + 2)) 0 then 0
    else if x.1 = R (x.2.1 / (4 * n + 2)) 1 then 1 else 2) + x.2.1 % (4 * n + 2)

private theorem place_piece (hR : Rows n R) {a j y : ℕ} (ha : a < n) (hj : j < 3)
    (hy : y < 2 * (n + 1 + a)) : place n R ρ (piece n R a j y) = start n ρ a j + y := by
  obtain ⟨h₁, h₂⟩ := (Nat.div_mod_unique (show 0 < 4 * n + 2 by omega)).mpr
    ⟨show y + (4 * n + 2) * a = a * (4 * n + 2) + y by ring, by omega⟩
  have hi : (if R a j = R a 0 then 0 else if R a j = R a 1 then 1 else 2) = j := by
    split_ifs with e e'
    · exact (hR a ha 0 (by omega)).2 j hj e |>.symm
    · exact (hR a ha 1 (by omega)).2 j hj e' |>.symm
    · have : j ≠ 0 := fun e₀ => e (by rw [e₀])
      have : j ≠ 1 := fun e₁ => e' (by rw [e₁])
      omega
  simp only [place, piece, row_ne hR ha hj le_rfl, row_ne hR ha hj (show 3 ≤ 4 by norm_num),
    ↓reduceIte, h₁, h₂, hi]

private theorem back_lt {a b : ℕ} (h : a < b) :
    2 * (a * (a + 2 * n + 1)) + 4 * (n + 1 + a) ≤ 2 * (b * (b + 2 * n + 1)) := by
  have := Nat.mul_le_mul h (show a + 1 + 2 * n + 1 ≤ b + 2 * n + 1 by omega)
  linarith

private theorem start_lt {a j y : ℕ} (ha : a < n) (hy : y < 2 * (n + 1 + a)) :
    start n ρ a j + y < horizon n := by
  have h₁ := gap_lt (n := n) ha
  have h₂ := back_lt (n := n) ha
  have h₃ := horizon_eq (n := n)
  have h₄ : n * (n + 2 * n + 1) = n * (3 * n + 1) := by ring
  unfold start
  split_ifs <;> omega

private theorem start_ne_wall {a b j y : ℕ} (hb : b < n)
    (hy : y < 2 * (n + 1 + a)) : start n ρ a j + y + 1 ≠ gap n (b + 1) := by
  have h₁ := gap_succ (n := n) a
  have h₂ : gap n (b + 1) ≤ gap n n := Nat.mul_le_mul hb (by omega)
  unfold start
  split_ifs
  · exact ne_wall (Nat.le_add_right (gap n a) y) (by omega)
  · omega
  · omega

private theorem start_inj (hρ : ∀ a < n, ρ a < 3) {a a' j j' y y' : ℕ} (ha : a < n)
    (ha' : a' < n) (hj : j < 3) (hj' : j' < 3) (hy : y < 2 * (n + 1 + a))
    (hy' : y' < 2 * (n + 1 + a')) (h : start n ρ a j + y = start n ρ a' j' + y') :
    a = a' ∧ j = j' ∧ y = y' := by
  have h₁ := gap_lt (n := n) ha
  have h₁' := gap_lt (n := n) ha'
  have h₂ := hρ a ha
  rcases lt_trichotomy a a' with haa | rfl | haa
  · have h₃ := gap_lt (n := n) haa
    have h₄ := back_lt (n := n) haa
    unfold start at h
    split_ifs at h <;> omega
  · unfold start at h
    split_ifs at h <;> omega
  · have h₃ := gap_lt (n := n) haa
    have h₄ := back_lt (n := n) haa
    unfold start at h
    split_ifs at h <;> omega

private theorem start_lt_start {a a' j j' y : ℕ} (haa : a < a')
    (ha' : a' < n) (hy : y < 2 * (n + 1 + a)) (h : j' = ρ a' → j = ρ a) :
    start n ρ a j + y < start n ρ a' j' := by
  have h₁ := gap_lt (n := n) haa
  have h₂ := gap_lt (n := n) (haa.trans ha')
  have h₃ := back_lt (n := n) haa
  unfold start
  split_ifs <;> omega

private theorem meets_place (hR : Rows n R) (hρ : Selects n R ρ) :
    Meets (jobs n R) (budget n) (place n R ρ) := by
  have hc (u : ℕ) : place n R ρ (clock u) = u := by simp [place, clock]
  have hw (a : ℕ) : place n R ρ (wall n a) + 1 = gap n (a + 1) := by
    have := gap_succ (n := n) a
    simp only [place, wall, Prod.mk.injEq, true_and, show ¬ 4 = 3 by norm_num, ↓reduceIte]
    omega
  have hcap : ∀ u, #{x ∈ (jobs n R).toFinset | place n R ρ x = u} ≤ 2 := fun u => by
    rw [← card_range 2]
    refine card_le_card_of_injOn (fun x => if x.1 = (0, 0, 3) then 0 else 1)
      (fun x _ => by dsimp only; split_ifs <;> simp) fun x hx y hy hxy => ?_
    simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at hx hy
    obtain ⟨hx, hxu⟩ := hx
    obtain ⟨hy, hyu⟩ := hy
    rcases mem_jobs.mp hx with ⟨v, -, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨a, ha, j, hj, z, hz, rfl⟩ <;>
      rcases mem_jobs.mp hy with ⟨v', -, rfl⟩ | ⟨b', hb', rfl⟩ | ⟨a', ha', j', hj', z', hz', rfl⟩
    · rw [hc] at hxu hyu
      rw [hxu, hyu]
    · simp [clock, wall] at hxy
    · simp [clock, piece, row_ne hR ha' hj' le_rfl] at hxy
    · simp [clock, wall] at hxy
    · have h₁ := hw b
      have h₂ := hw b'
      rcases lt_trichotomy b b' with h | rfl | h
      · have := gap_lt (n := n) (show b + 1 < b' + 1 by omega)
        omega
      · rfl
      · have := gap_lt (n := n) (show b' + 1 < b + 1 by omega)
        omega
    · have h₁ := hw b
      rw [place_piece hR ha' hj' hz'] at hyu
      exact absurd (by omega) (start_ne_wall (ρ := ρ) (j := j') hb hz')
    · simp [clock, piece, row_ne hR ha hj le_rfl] at hxy
    · have h₁ := hw b'
      rw [place_piece hR ha hj hz] at hxu
      exact absurd (by omega) (start_ne_wall (ρ := ρ) (j := j) hb' hz)
    · rw [place_piece hR ha hj hz] at hxu
      rw [place_piece hR ha' hj' hz'] at hyu
      obtain ⟨rfl, rfl, rfl⟩ := start_inj hρ.1 ha ha' hj hj' hz hz' (hxu.trans hyu.symm)
      rfl
  refine ⟨hcap, fun x hx y hy hch hk => ?_, ?_⟩
  · rcases mem_jobs.mp hx with ⟨v, -, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨a, ha, j, hj, z, hz, rfl⟩ <;>
      rcases mem_jobs.mp hy with ⟨v', -, rfl⟩ | ⟨b', hb', rfl⟩ | ⟨a', ha', j', hj', z', hz', rfl⟩
    · rwa [hc, hc]
    · simp [clock, wall] at hch
    · exact absurd hch.symm (row_ne hR ha' hj' le_rfl)
    · simp [clock, wall] at hch
    · have h₁ := hw b
      have h₂ := hw b'
      have := gap_lt (n := n) (show b + 1 < b' + 1 from Nat.succ_lt_succ hk)
      omega
    · exact absurd hch.symm (row_ne hR ha' hj' (by norm_num))
    · exact absurd hch (row_ne hR ha hj le_rfl)
    · exact absurd hch (row_ne hR ha hj (by norm_num))
    · rw [place_piece hR ha hj hz, place_piece hR ha' hj' hz']
      simp only [piece] at hch hk
      rcases lt_trichotomy a a' with haa | rfl | haa
      · exact (start_lt_start haa ha' hz fun e => hρ.2 a a' j haa ha' hj (e ▸ hch)).trans_le
          (Nat.le_add_right _ _)
      · obtain rfl := (hR a ha j' hj').2 j hj hch
        omega
      · have := Nat.mul_le_mul_right (4 * n + 2) (Nat.succ_le_of_lt haa)
        rw [Nat.succ_mul] at this
        omega
  · have hlt : ∀ x ∈ (jobs n R).toFinset, place n R ρ x < horizon n := fun x hx => by
      rcases mem_jobs.mp (List.mem_toFinset.mp hx) with ⟨v, hv, rfl⟩ | ⟨b, hb, rfl⟩ |
        ⟨a, ha, j, hj, z, hz, rfl⟩
      · rwa [hc]
      · have h₁ := hw b
        have h₂ := gap_le_horizon (show b + 1 ≤ n from hb)
        omega
      · rw [place_piece hR ha hj hz]
        exact start_lt ha hz
    refine le_budget_iff.mpr (le_trans (le_of_eq ?_) (Nat.add_le_add_right (load_le hcap hlt) _))
    rw [sum_jobs hR, sum_jobs hR]
    have h₁ : ∑ u ∈ range (horizon n), (place n R ρ (clock u) + 1) =
        2 * ∑ u ∈ range (horizon n), (place n R ρ (clock u) + 1 - (clock u).2.2) +
          ∑ u ∈ range (horizon n), (u + 1) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by rw [hc]; simp only [clock]; omega
    have h₂ : ∑ a ∈ range n, (place n R ρ (wall n a) + 1) =
        2 * ∑ a ∈ range n, (place n R ρ (wall n a) + 1 - (wall n a).2.2) +
          ∑ a ∈ range n, gap n (a + 1) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by rw [hw]; simp only [wall]; omega
    have h₃ : ∑ p ∈ cells n, (place n R ρ (piece n R p.1 p.2.1 p.2.2) + 1 +
        (place n R ρ (piece n R p.1 p.2.1 (n + 1 + p.1 + p.2.2)) + 1)) +
          ∑ p ∈ cells n, (n + 1 + p.1) =
        2 * ∑ p ∈ cells n, (place n R ρ (piece n R p.1 p.2.1 p.2.2) + 1 -
          (piece n R p.1 p.2.1 p.2.2).2.2 +
            (place n R ρ (piece n R p.1 p.2.1 (n + 1 + p.1 + p.2.2)) + 1 -
              (piece n R p.1 p.2.1 (n + 1 + p.1 + p.2.2)).2.2)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ⟨a, j, x⟩ hp => ?_
      obtain ⟨ha, hj, hx⟩ := mem_cells.mp hp
      have hlt := start_lt (ρ := ρ) (j := j) ha (show x < 2 * (n + 1 + a) by omega)
      dsimp only
      rw [place_piece hR ha hj (by omega), place_piece hR ha hj (by omega)]
      simp only [piece, hx, ↓reduceIte, show ¬ n + 1 + a + x < n + 1 + a by omega]
      omega
    omega

end Placed

end Gadget

/-! ### Labels and rows of a graph -/

-- The labels of an edge list: one for each edge and color, then one for each end of an edge.
private def labels (E : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (E.flatMap fun e => [(e.1, e.2, 0), (e.1, e.2, 1), (e.1, e.2, 2)]) ++
    E.flatMap fun e => [(e.1, e.1, 0), (e.2, e.2, 0)]

-- The rows of a label. Row `(v, v, c)` stands for vertex `v` having color `c`, and row
-- `(u, v, c)` for neither end of the edge `(u, v)` having color `c`.
private def row (t : ℕ × ℕ × ℕ) (j : ℕ) : ℕ × ℕ × ℕ :=
  if t.1 = t.2.1 then (t.1, t.1, j)
  else if j = 0 then (t.1, t.1, t.2.2) else if j = 1 then (t.2.1, t.2.1, t.2.2) else t

private def rows (E : List (ℕ × ℕ)) (a j : ℕ) : ℕ × ℕ × ℕ := row ((labels E).getD a (0, 0, 0)) j

section Graph

variable {E : List (ℕ × ℕ)}

private theorem length_labels : (labels E).length = 5 * E.length := by
  simp [labels, List.length_flatMap]
  ring

private theorem mem_labels {t : ℕ × ℕ × ℕ} (h : t ∈ labels E) :
    t.2.2 < 3 ∧ ∃ e ∈ E, (t.1 = e.1 ∧ t.2.1 = e.2) ∨ (t.1 = t.2.1 ∧ (t.1 = e.1 ∨ t.1 = e.2)) := by
  simp only [labels, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨e, he, rfl | rfl | rfl⟩ | ⟨e, he, rfl | rfl⟩ <;>
    exact ⟨by norm_num, e, he, by simp⟩

private theorem row_ok {t : ℕ × ℕ × ℕ} (ht : t.2.2 < 3) {j : ℕ} (hj : j < 3) :
    (row t j).2.2 < 3 ∧ ∀ i < 3, row t i = row t j → i = j := by
  obtain ⟨u, v, c⟩ := t
  dsimp only at ht
  unfold row
  dsimp only
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte, Prod.mk.injEq, true_and]
    exact ⟨hj, fun i _ h => h⟩
  · simp only [huv, ↓reduceIte]
    refine ⟨by split_ifs <;> assumption, fun i hi h => ?_⟩
    interval_cases i <;> interval_cases j <;> simp_all

private theorem rows_ok : Rows (labels E).length (rows E) := fun _ ha _ hj =>
  row_ok (mem_labels (t := (labels E).getD _ (0, 0, 0))
    (by rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem _)).1 hj

-- The two parts of the list of labels.
private theorem length_colorLabels :
    (E.flatMap fun e => [(e.1, e.2, 0), (e.1, e.2, 1), (e.1, e.2, 2)]).length = 3 * E.length := by
  simp [List.length_flatMap, Nat.mul_comm]

private theorem exists_colorLabel {e : ℕ × ℕ} (he : e ∈ E) {c : ℕ} (hc : c < 3) :
    ∃ a < 3 * E.length, (labels E).getD a (0, 0, 0) = (e.1, e.2, c) := by
  have hm : (e.1, e.2, c) ∈ E.flatMap fun e => [(e.1, e.2, 0), (e.1, e.2, 1), (e.1, e.2, 2)] :=
    List.mem_flatMap.mpr ⟨e, he, by interval_cases c <;> simp⟩
  obtain ⟨a, ha, h⟩ := List.mem_iff_getElem.mp hm
  refine ⟨a, length_colorLabels (E := E) ▸ ha, ?_⟩
  rw [labels, List.getD_append _ _ _ _ ha, List.getD_eq_getElem _ _ ha, h]

private theorem exists_vertexLabel {e : ℕ × ℕ} (he : e ∈ E) {w : ℕ} (hw : w = e.1 ∨ w = e.2) :
    ∃ a, 3 * E.length ≤ a ∧ a < (labels E).length ∧ (labels E).getD a (0, 0, 0) = (w, w, 0) := by
  have hm : (w, w, 0) ∈ E.flatMap fun e => [(e.1, e.1, 0), (e.2, e.2, 0)] :=
    List.mem_flatMap.mpr ⟨e, he, by rcases hw with rfl | rfl <;> simp⟩
  obtain ⟨a, ha, h⟩ := List.mem_iff_getElem.mp hm
  have hl : (labels E).length = 3 * E.length + (E.flatMap fun e =>
      [(e.1, e.1, 0), (e.2, e.2, 0)]).length := by
    rw [labels, List.length_append, length_colorLabels]
  refine ⟨3 * E.length + a, by omega, by omega, ?_⟩
  rw [labels, List.getD_append_right _ _ _ _ (by rw [length_colorLabels]; omega),
    length_colorLabels, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ ha, h]

-- A selection exists exactly when the loop-free edge list has a proper coloring with three colors.
private theorem selects_iff (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    (∃ ρ, Selects (labels E).length (rows E) ρ) ↔ ∃ c : ℕ → Fin 3, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  have hrv {a w j : ℕ} (h : (labels E).getD a (0, 0, 0) = (w, w, 0)) : rows E a j = (w, w, j) := by
    unfold rows
    rw [h]
    simp [row]
  constructor
  · rintro ⟨ρ, hρ, hsel⟩
    -- All labels of a vertex pick the same block.
    have agree {a a' w : ℕ} (ha : a < (labels E).length) (ha' : a' < (labels E).length)
        (h : (labels E).getD a (0, 0, 0) = (w, w, 0))
        (h' : (labels E).getD a' (0, 0, 0) = (w, w, 0)) : ρ a = ρ a' := by
      rcases lt_trichotomy a a' with haa | rfl | haa
      · exact (hsel a a' (ρ a') haa ha' (hρ a' ha') (by rw [hrv h, hrv h'])).symm
      · rfl
      · exact hsel a' a (ρ a) haa ha (hρ a ha) (by rw [hrv h, hrv h'])
    classical
    let col : ℕ → Fin 3 := fun w =>
      if h : ∃ a < (labels E).length, (labels E).getD a (0, 0, 0) = (w, w, 0) then
        ⟨ρ h.choose, hρ _ h.choose_spec.1⟩ else 0
    have hcol {a w : ℕ} (ha : a < (labels E).length)
        (h : (labels E).getD a (0, 0, 0) = (w, w, 0)) : (col w : ℕ) = ρ a := by
      have hex : ∃ a < (labels E).length, (labels E).getD a (0, 0, 0) = (w, w, 0) := ⟨a, ha, h⟩
      simp only [col, hex, ↓reduceDIte]
      exact agree hex.choose_spec.1 ha hex.choose_spec.2 h
    refine ⟨col, fun e he hc => ?_⟩
    obtain ⟨au, hau, hau', eu⟩ := exists_vertexLabel he (Or.inl rfl)
    obtain ⟨av, hav, hav', ev⟩ := exists_vertexLabel he (Or.inr rfl)
    have hcu := hcol hau' eu
    have hcv := hcol hav' ev
    obtain ⟨a, ha, et⟩ := exists_colorLabel he (col e.1).isLt
    have hne := hE e he
    have h₀ : rows E a 0 = rows E au (ρ au) := by
      rw [hrv eu, rows, et, row]
      simp [hne, hcu]
    have h₁ : rows E a 1 = rows E av (ρ av) := by
      rw [hrv ev, rows, et, row]
      simp [hne, ← hcv, hc]
    have := hsel a au 0 (by omega) hau' (by norm_num) h₀
    have := hsel a av 1 (by omega) hav' (by norm_num) h₁
    omega
  · rintro ⟨col, hcol⟩
    let ρ : ℕ → ℕ := fun a =>
      let t := (labels E).getD a (0, 0, 0)
      if t.1 = t.2.1 then col t.1 else if (col t.1 : ℕ) = t.2.2 then 0
      else if (col t.2.1 : ℕ) = t.2.2 then 1 else 2
    -- The rows that hold for the coloring.
    let tr : ℕ × ℕ × ℕ → Prop := fun r =>
      if r.1 = r.2.1 then (col r.1 : ℕ) = r.2.2
      else (col r.1 : ℕ) ≠ r.2.2 ∧ (col r.2.1 : ℕ) ≠ r.2.2
    have key : ∀ a < (labels E).length, ∀ j < 3, ρ a = j ↔ tr (rows E a j) := by
      intro a ha j hj
      obtain ⟨-, e, he, hl⟩ := mem_labels (t := (labels E).getD a (0, 0, 0))
        (by rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem _)
      simp only [ρ, tr, rows]
      generalize (labels E).getD a (0, 0, 0) = t at hl ⊢
      obtain ⟨u, v, c⟩ := t
      dsimp only at hl ⊢
      by_cases huv : u = v
      · subst huv
        simp [row, eq_comm]
      · have he' : (u, v) = e := by
          rcases hl with ⟨rfl, rfl⟩ | ⟨h, -⟩
          · rfl
          · exact absurd h huv
        have hp : col u ≠ col v := by
          have := hcol e he
          rwa [← he'] at this
        have hp' : (col u : ℕ) ≠ col v := fun h => hp (Fin.ext h)
        by_cases h₁ : (col u : ℕ) = c <;> by_cases h₂ : (col v : ℕ) = c
        · exact absurd (h₁.trans h₂.symm) hp'
        all_goals interval_cases j <;> simp [row, huv, h₁, h₂]
    refine ⟨ρ, fun a _ => ?_, fun a a' j haa ha' hj h => ?_⟩
    · simp only [ρ]
      split_ifs <;> omega
    · have hρ' : ρ a' < 3 := by simp only [ρ]; split_ifs <;> omega
      exact ((key a (by omega) j hj).mpr (h ▸ (key a' ha' (ρ a') hρ').mp rfl)).symm

end Graph

/-! ### Polynomial time -/

section Poly

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

private theorem rawRow : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => row p.1 p.2) := by
  have ht : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1) := PolyRaw.fst
  have hu : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.1) := PolyRaw.comp ht PolyRaw.fst
  have hv : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.1) :=
    PolyRaw.comp (f := fun p : (ℕ × ℕ × ℕ) × ℕ => p.1) ht PolyRaw.snd_fst
  have hc : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2) :=
    PolyRaw.comp (f := fun p : (ℕ × ℕ × ℕ) × ℕ => p.1) ht PolyRaw.snd_snd
  have hj : PolyRaw (fun p : (ℕ × ℕ × ℕ) × ℕ => p.2) := PolyRaw.snd
  have heq {f g : (ℕ × ℕ × ℕ) × ℕ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun p => decide (f p = g p)) := PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq
  refine (PolyRaw.ite (heq hu hv) (PolyRaw.pair hu (PolyRaw.pair hu hj))
    (PolyRaw.ite (heq hj (PolyRaw.const 0)) (PolyRaw.pair hu (PolyRaw.pair hu hc))
      (PolyRaw.ite (heq hj (PolyRaw.const 1)) (PolyRaw.pair hv (PolyRaw.pair hv hc))
        PolyRaw.fst))).congr fun p => ?_
  simp only [row, decide_eq_true_eq]

private theorem rawArcs : PolyRaw arcs := by
  have heq {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun a => decide (f a = g a)) := PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq
  -- The context `((J, p), q)` for two positioned jobs `p` and `q`.
  have hp : PolyRaw (fun r : (List Job × (Job × ℕ)) × (Job × ℕ) => r.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hq : PolyRaw (fun r : (List Job × (Job × ℕ)) × (Job × ℕ) => r.2) := PolyRaw.snd
  have hpj : PolyRaw (fun r : (List Job × (Job × ℕ)) × (Job × ℕ) => r.1.2.1) :=
    PolyRaw.comp hp PolyRaw.fst
  have hqj : PolyRaw (fun r : (List Job × (Job × ℕ)) × (Job × ℕ) => r.2.1) :=
    PolyRaw.comp hq PolyRaw.fst
  have hpc : PolyRaw (fun r : (List Job × (Job × ℕ)) × (Job × ℕ) => r.1.2.1.1) :=
    PolyRaw.comp hpj PolyRaw.fst
  have hqc : PolyRaw (fun r : (List Job × (Job × ℕ)) × (Job × ℕ) => r.2.1.1) :=
    PolyRaw.comp hqj PolyRaw.fst
  have htest : PolyRaw (fun r : (List Job × (Job × ℕ)) × (Job × ℕ) => Before r.1.2.1 r.2.1) := by
    refine (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
      (heq (PolyRaw.comp hpc PolyRaw.fst) (PolyRaw.comp hqc PolyRaw.fst))
      (PolyRaw.boolOp (· && ·)
        (heq (PolyRaw.comp hpc PolyRaw.snd_fst) (PolyRaw.comp hqc PolyRaw.snd_fst))
        (heq (PolyRaw.comp hpc PolyRaw.snd_snd) (PolyRaw.comp hqc PolyRaw.snd_snd))))
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hpj PolyRaw.snd_fst)
        (PolyRaw.comp hqj PolyRaw.snd_fst)) PolyRaw.natLt)).congr
      fun r => ?_
    simp only [Before, Bool.decide_and, Prod.ext_iff, Bool.and_assoc]
  -- Keeping the positioned jobs that come after `p`, as a flat map.
  have hkeep : PolyRaw (fun c : List Job × (Job × ℕ) =>
      c.1.zipIdx.filter fun q => Before c.2.1 q.1) :=
    (PolyRaw.listFlatMap (h := fun c : List Job × (Job × ℕ) => c.1.zipIdx)
      (f := fun c q => if Before c.2.1 q.1 then [q] else [])
      (PolyRaw.comp PolyRaw.fst PolyRaw.zipIdx)
      (PolyRaw.ite htest (PolyRaw.singleton hq) PolyRaw.nil)).congr fun c => by
        induction c.1.zipIdx with
        | nil => rfl
        | cons q l ih => by_cases h : Before c.2.1 q.1 <;> simp [h, ih]
  have hin := PolyRaw.listMap (f := fun c q => (c.2.2, q.2)) hkeep
    (PolyRaw.pair (PolyRaw.comp hp PolyRaw.snd) (PolyRaw.comp hq PolyRaw.snd))
  exact (PolyRaw.listFlatMap (h := fun J : List Job => J.zipIdx) PolyRaw.zipIdx hin).congr
    fun _ => rfl

private theorem rawInstOf : PolyRaw (fun c : List Job × ℕ => instOf c.1 c.2) := by
  have hm := PolyRaw.listMap (h := fun c : List Job × ℕ => c.1)
    (f := fun _ x => ((1 : ℕ), (1 : ℕ), x.2.2)) PolyRaw.fst
    (PolyRaw.pair (PolyRaw.const 1) (PolyRaw.pair (PolyRaw.const 1)
      (PolyRaw.comp (f := fun r : (List Job × ℕ) × Job => r.2) PolyRaw.snd PolyRaw.snd_snd)))
  exact (PolyRaw.pair (PolyRaw.pair hm PolyRaw.snd) (PolyRaw.comp PolyRaw.fst rawArcs)).congr
    fun c => rfl

private theorem rawLabels : PolyRaw labels := by
  have he : PolyRaw (fun r : List (ℕ × ℕ) × (ℕ × ℕ) => r.2) := PolyRaw.snd
  have h₁ : PolyRaw (fun r : List (ℕ × ℕ) × (ℕ × ℕ) => r.2.1) := PolyRaw.comp he PolyRaw.fst
  have h₂ : PolyRaw (fun r : List (ℕ × ℕ) × (ℕ × ℕ) => r.2.2) := PolyRaw.comp he PolyRaw.snd
  have hc (c : ℕ) : PolyRaw (fun r : List (ℕ × ℕ) × (ℕ × ℕ) => (r.2.1, r.2.2, c)) :=
    PolyRaw.pair h₁ (PolyRaw.pair h₂ (PolyRaw.const c))
  exact (PolyRaw.append
    (PolyRaw.listFlatMap (h := fun E : List (ℕ × ℕ) => E) PolyRaw.id
      (PolyRaw.cons (hc 0) (PolyRaw.cons (hc 1) (PolyRaw.singleton (hc 2)))))
    (PolyRaw.listFlatMap (h := fun E : List (ℕ × ℕ) => E) PolyRaw.id
      (PolyRaw.cons (PolyRaw.pair h₁ (PolyRaw.pair h₁ (PolyRaw.const 0)))
        (PolyRaw.singleton (PolyRaw.pair h₂ (PolyRaw.pair h₂ (PolyRaw.const 0))))))).congr
    fun E => rfl

private theorem rawBudget : PolyRaw budget := by
  have hn : PolyRaw (fun n : ℕ => n) := PolyRaw.id
  have hH : PolyRaw horizon :=
    (PolyRaw.natMul hn (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 9) hn)
      (PolyRaw.const 4))).congr fun n => rfl
  have h := PolyRaw.natDiv (PolyRaw.natAdd
    (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.natMul hH (PolyRaw.natAdd hH (PolyRaw.const 1))))
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) hn) (PolyRaw.natAdd (PolyRaw.natAdd
      (PolyRaw.natMul (PolyRaw.const 9) (PolyRaw.natMul hn hn))
      (PolyRaw.natMul (PolyRaw.const 6) (PolyRaw.natMul hn (PolyRaw.natAdd hn (PolyRaw.const 1)))))
      (PolyRaw.natMul (PolyRaw.const 2) (PolyRaw.natMul (PolyRaw.natAdd hn (PolyRaw.const 1))
        (PolyRaw.natSub hn (PolyRaw.const 1)))))))
    (PolyRaw.const 12)
  exact h.congr fun n => rfl

private theorem flatMap_range_getD {β γ : Type} (l : List β) (d : β) (F : ℕ → β → List γ) :
    (List.range l.length).flatMap (fun a => F a (l.getD a d)) =
      l.zipIdx.flatMap fun p => F p.2 p.1 := by
  have h : l.zipIdx = (List.range l.length).map fun a => (l.getD a d, a) :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by
      rw [List.length_zipIdx] at h₁
      simp [List.getElem?_eq_getElem h₁]
  rw [h, List.flatMap_map]

-- The jobs of a list of labels.
private def jobsOf (L : List (ℕ × ℕ × ℕ)) : List Job :=
  jobs L.length fun a j => row (L.getD a (0, 0, 0)) j

-- The blocks of a label `t` at position `a`, among `n` labels.
private def blocksOf (n : ℕ) (t : ℕ × ℕ × ℕ) (a : ℕ) : List Job :=
  (List.range 3).flatMap fun j => (List.range (n + 1 + a)).flatMap fun x =>
    [(row t j, a * (4 * n + 2) + x, if x < n + 1 + a then horizon n else 0),
      (row t j, a * (4 * n + 2) + (n + 1 + a + x),
        if n + 1 + a + x < n + 1 + a then horizon n else 0)]

private theorem jobsOf_eq (L : List (ℕ × ℕ × ℕ)) : jobsOf L =
    (List.range (horizon L.length)).map clock ++ (List.range L.length).map (wall L.length) ++
      L.zipIdx.flatMap fun p => blocksOf L.length p.1 (min p.2 L.length) := by
  rw [jobsOf, jobs, List.flatMap_congr (l := L.zipIdx) (g := fun p => blocksOf L.length p.1 p.2)
    fun p hp => by have := (List.mem_zipIdx hp).2.1; rw [Nat.min_eq_left (by omega)],
    ← flatMap_range_getD L (0, 0, 0) fun a t => blocksOf L.length t a]
  rfl

private theorem rawBlocks {α : Type} [BitstringEncoding α] {N A : α → ℕ}
    {T : α → ℕ × ℕ × ℕ} (hN : PolyRaw N) (hT : PolyRaw T) (hA : PolyRaw A) (r : Polynomial ℕ)
    (hr : ∀ c, N c + 1 + A c ≤ r.eval (bitEncode c).length) :
    PolyRaw (fun c => blocksOf (N c) (T c) (A c)) := by
  -- The context `((c, j), x)` of a block `j` and an offset `x`.
  have hc : PolyRaw (fun q : (α × ℕ) × ℕ => q.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hj : PolyRaw (fun q : (α × ℕ) × ℕ => q.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hx : PolyRaw (fun q : (α × ℕ) × ℕ => q.2) := PolyRaw.snd
  have hN' : PolyRaw (fun q : (α × ℕ) × ℕ => N q.1.1) := PolyRaw.comp hc hN
  have hA' : PolyRaw (fun q : (α × ℕ) × ℕ => A q.1.1) := PolyRaw.comp hc hA
  have hrow : PolyRaw (fun q : (α × ℕ) × ℕ => row (T q.1.1) q.1.2) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hc hT) hj) rawRow
  have hm : PolyRaw (fun q : (α × ℕ) × ℕ => N q.1.1 + 1 + A q.1.1) :=
    PolyRaw.natAdd (PolyRaw.natAdd hN' (PolyRaw.const 1)) hA'
  have hk : PolyRaw (fun q : (α × ℕ) × ℕ => A q.1.1 * (4 * N q.1.1 + 2)) :=
    PolyRaw.natMul hA' (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hN') (PolyRaw.const 2))
  have hH : PolyRaw (fun q : (α × ℕ) × ℕ => horizon (N q.1.1)) :=
    (PolyRaw.natMul hN' (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 9) hN')
      (PolyRaw.const 4))).congr fun q => rfl
  have hdue {y : (α × ℕ) × ℕ → ℕ} (hy : PolyRaw y) : PolyRaw (fun q : (α × ℕ) × ℕ =>
      if y q < N q.1.1 + 1 + A q.1.1 then horizon (N q.1.1) else 0) :=
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hy hm) PolyRaw.natLt) hH (PolyRaw.const 0)).congr
      fun q => by simp only [decide_eq_true_eq]
  have hpieces := PolyRaw.cons (PolyRaw.pair hrow (PolyRaw.pair (PolyRaw.natAdd hk hx) (hdue hx)))
    (PolyRaw.singleton (PolyRaw.pair hrow (PolyRaw.pair (PolyRaw.natAdd hk (PolyRaw.natAdd hm hx))
      (hdue (PolyRaw.natAdd hm hx)))))
  have hrange : PolyRaw (fun q : α × ℕ => List.range (N q.1 + 1 + A q.1)) :=
    PolyRaw.range (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst hN) (PolyRaw.const 1))
      (PolyRaw.comp PolyRaw.fst hA)) r fun q =>
        (hr q.1).trans (MetaMathlibExt.TM2Composition.eval_mono r (by
          rw [PolyRaw.encode_prod, List.length_append, length_delimit]; omega))
  have hinner := PolyRaw.listFlatMap (h := fun q : α × ℕ => List.range (N q.1 + 1 + A q.1))
    (f := fun q x => [(row (T q.1) q.2, A q.1 * (4 * N q.1 + 2) + x,
        if x < N q.1 + 1 + A q.1 then horizon (N q.1) else 0),
      (row (T q.1) q.2, A q.1 * (4 * N q.1 + 2) + (N q.1 + 1 + A q.1 + x),
        if N q.1 + 1 + A q.1 + x < N q.1 + 1 + A q.1 then horizon (N q.1) else 0)])
    hrange hpieces
  exact (PolyRaw.listFlatMap (h := fun _ : α => List.range 3) (PolyRaw.const _) hinner).congr
    fun c => rfl

private theorem rawJobs : PolyRaw jobsOf := by
  have hn : PolyRaw (fun L : List (ℕ × ℕ × ℕ) => L.length) := PolyRaw.length
  have hle (L : List (ℕ × ℕ × ℕ)) := PolyRaw.length_le_encode_list L
  have hH : PolyRaw (fun L : List (ℕ × ℕ × ℕ) => horizon L.length) :=
    (PolyRaw.natMul hn (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 9) hn)
      (PolyRaw.const 4))).congr fun L => rfl
  have hclock := PolyRaw.listMap (h := fun L : List (ℕ × ℕ × ℕ) => List.range (horizon L.length))
    (f := fun _ u => clock u)
    (PolyRaw.range hH (Polynomial.X * (Polynomial.C 9 * Polynomial.X + Polynomial.C 4))
      fun L => by
        simp only [horizon, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X]
        exact Nat.mul_le_mul (hle L) (by have := hle L; omega))
    (PolyRaw.pair (PolyRaw.const (0, 0, 3)) (PolyRaw.pair PolyRaw.snd
      (PolyRaw.natAdd PolyRaw.snd (PolyRaw.const 1))))
  have hwall := PolyRaw.listMap (h := fun L : List (ℕ × ℕ × ℕ) => List.range L.length)
    (f := fun L a => wall L.length a) PolyRaw.rangeLength
    (by
      have ha : PolyRaw (fun r : List (ℕ × ℕ × ℕ) × ℕ => r.2 + 1) :=
        PolyRaw.natAdd PolyRaw.snd (PolyRaw.const 1)
      have hm : PolyRaw (fun r : List (ℕ × ℕ × ℕ) × ℕ => r.1.length) :=
        PolyRaw.comp PolyRaw.fst PolyRaw.length
      exact (PolyRaw.pair (PolyRaw.const (0, 0, 4)) (PolyRaw.pair PolyRaw.snd
        (PolyRaw.natMul ha (PolyRaw.natAdd (PolyRaw.natAdd ha (PolyRaw.natMul (PolyRaw.const 2) hm))
          (PolyRaw.const 2))))).congr fun r => rfl)
  have hblock : PolyRaw (fun c : List (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) =>
      blocksOf c.1.length c.2.1 (min c.2.2 c.1.length)) := by
    have hl : PolyRaw (fun c : List (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => c.1.length) :=
      PolyRaw.comp PolyRaw.fst PolyRaw.length
    have hi : PolyRaw (fun c : List (ℕ × ℕ × ℕ) × ((ℕ × ℕ × ℕ) × ℕ) => c.2.2) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    refine rawBlocks hl (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      ((PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hi hl) PolyRaw.natLt) hi hl).congr fun c => by
        simp only [decide_eq_true_eq]
        split_ifs <;> omega) (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun c => ?_
    have h₁ := hle c.1
    have h₂ : (bitEncode c.1).length ≤ (bitEncode c).length := by
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hb := PolyRaw.listFlatMap (h := fun L : List (ℕ × ℕ × ℕ) => L.zipIdx)
    (f := fun L p => blocksOf L.length p.1 (min p.2 L.length)) PolyRaw.zipIdx hblock
  exact (PolyRaw.append (PolyRaw.append hclock hwall) hb).congr fun L => (jobsOf_eq L).symm

end Poly

/-! ### The reduction -/

-- The instance of an edge list.
private def instE (E : List (ℕ × ℕ)) : PrecedenceUnitTaskTardinessInstance :=
  instOf (jobsOf (labels E)) (budget (labels E).length)

open Cslib.Complexity.PolynomialEncoding in
private theorem rawInstE : PolyRaw instE :=
  (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp rawLabels rawJobs)
    (PolyRaw.comp rawLabels (PolyRaw.comp PolyRaw.length rawBudget))) rawInstOf).congr
    fun _ => rfl

private theorem instE_iff {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    WellFormed (instE E) ∧ TwoProcessorUnitChainsTotalTardinessFeasible (instE E) ↔
      ∃ c : ℕ → Fin 3, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  rw [← selects_iff hE]
  exact (instOf_iff (nodup_jobs rows_ok)).trans
    ⟨fun ⟨_, h⟩ => exists_selects rows_ok h, fun ⟨_, h⟩ => ⟨_, meets_place rows_ok h⟩⟩

-- On a well-formed GRAPH COLORING instance with three colors, the reduction keeps the answer.
open MetaMathlibExt.BitstringEncoding in
private theorem dec_instE {T : GraphColoring.GraphColoringInstance}
    (hw : GraphColoring.WellFormed T) (h3 : T.2.2 = 3) :
    twoProcessorUnitChainsTotalTardinessDec (bitEncode (instE T.2.1)) =
      GraphColoring.graphColoringDec (bitEncode T) := by
  have hb : ∀ e ∈ T.2.1, e.1 < T.1 ∧ e.2 < T.1 ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  rw [Bool.eq_iff_iff]
  simp only [twoProcessorUnitChainsTotalTardinessDec, GraphColoring.graphColoringDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  rw [instE_iff fun e he => (hb e he).2.2, GraphColoring.GraphColoringFeasible,
    GraphColoring.Graph, h3, Cslib.Complexity.Karp.colorable_iff_exists_colProper hb]
  exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

/-- **SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust, *Complexity results for scheduling
problems*; Leung and Young (1990) for `1|chains, p_j = 1|ΣT_j`. -/
public theorem satDec_polyManyOneRed_twoProcessorUnitChainsTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitChainsTotalTardinessDec := by
  obtain ⟨F, hF, hFe⟩ := Cslib.Complexity.PolynomialEncoding.PolyRaw.comp
    (Cslib.Complexity.PolynomialEncoding.PolyRaw.snd_fst (β := ℕ) (γ := List (ℕ × ℕ)) (δ := ℕ))
    rawInstE
  refine ⟨fun x => F (GraphColoring.Transducer.convF (Cslib.Complexity.Karp.reduceCol x)),
    (Cslib.Complexity.Karp.isPolyTime_reduceCol.comp
      GraphColoring.Transducer.isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hw := GraphColoring.Hardness.wellFormed_target (n := n) (es := es) fun e he =>
    ⟨(hb e he).1, (hb e he).2.1⟩
  dsimp only
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, hx,
    GraphColoring.Hardness.convF_encodeE, hFe, ← GraphColoring.Hardness.graphColoringDec_target hb]
  exact (dec_instE hw rfl).symm

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness
