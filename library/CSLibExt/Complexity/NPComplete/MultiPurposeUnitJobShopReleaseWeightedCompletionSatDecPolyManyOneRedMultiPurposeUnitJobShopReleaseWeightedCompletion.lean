/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Preorder.Finite

/-!
# SAT reduces to the two-machine unit job shop with release dates and weighted completion time

The reduction uses synchronized chains for INDEPENDENT SET.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion

open MultiPurposeJobShopThreeJobs (Operation eligible opLength)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory Finset

private abbrev Shop := MultiPurposeUnitJobShopReleaseWeightedCompletionInstance
-- A slot records the start time and machine, in that order.
private abbrev Slot := ℕ × ℕ
private abbrev Table := ℕ → ℕ → Slot

-- Work with numerical indices, converting to the dependent operation indices at the boundary.
private structure Spec where
  count : ℕ
  len : ℕ → ℕ
  machines : ℕ → ℕ → List ℕ
  data : ℕ → ℕ × ℕ
  bound : ℕ

private def Spec.shop (p : Spec) : Shop :=
  ((2, (List.range p.count).map (fun j =>
    (List.range (p.len j)).map fun i => (1, p.machines j i)), p.bound),
    (List.range p.count).map p.data)

private def finish (p : Spec) (f : Table) (j : ℕ) := (f j (p.len j - 1)).1 + 1

private structure Plan (p : Spec) (f : Table) : Prop where
  valid : ∀ j, j < p.count → ∀ i, i < p.len j →
    (f j i).2 ∈ p.machines j i ∧ (p.data j).1 ≤ (f j i).1
  sep : ∀ j, j < p.count → ∀ i, i < p.len j → ∀ l, l < p.count → ∀ u, u < p.len l →
    f j i = f l u → j = l
  step : ∀ j, j < p.count → ∀ i, i + 1 < p.len j → (f j i).1 < (f j (i + 1)).1
  cost : ∑ j ∈ range p.count, (p.data j).2 * finish p f j ≤ p.bound

private theorem Plan.span {p : Spec} {f : Table} (h : Plan p f) {j i u : ℕ}
    (hj : j < p.count) (hi : i ≤ u) (hu : u < p.len j) :
    (f j i).1 + u ≤ (f j u).1 + i := by
  induction u, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih => have := h.step j hj u hu; have := ih (by omega); omega

private theorem spec_wf (p : Spec) (hp : ∀ j, 0 < p.len j)
    (hm : ∀ j i, p.machines j i ≠ [] ∧ ∀ a ∈ p.machines j i, 1 ≤ a ∧ a ≤ 2) :
    WellFormed p.shop := by
  simp only [WellFormed, MultiPurposeJobShopThreeJobs.MPMWellFormed, Spec.shop,
    List.forall_mem_map, List.length_map]
  exact ⟨⟨trivial, fun j _ => by simp [(hp j).ne'], fun j _ i _ => (hm j i).1,
    fun j _ i _ => (hm j i).2⟩, fun _ _ _ _ => trivial, trivial⟩

private theorem spec_iff (p : Spec) (hp : ∀ j, 0 < p.len j) :
    MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible p.shop ↔ ∃ f, Plan p f := by
  let J := p.shop.1.2.1
  have hJ : J.length = p.count := by simp [J, Spec.shop]
  have hd (j : Fin J.length) : (J.get j).length = p.len j := by
    rw [List.get_eq_getElem]
    simp [J, Spec.shop]
  have hm (t : Operation p.shop.1) : eligible p.shop.1 t = p.machines t.1 t.2 := by
    simp [eligible, Spec.shop, List.get_eq_getElem]
  have ht (t : Operation p.shop.1) : opLength p.shop.1 t = 1 := by
    simp [opLength, Spec.shop, List.get_eq_getElem]
  have hb (j : Fin J.length) : p.shop.2.getD j (0, 0) = p.data j := by
    have hj : j.val < p.count := hJ ▸ j.isLt
    simp [Spec.shop, List.getD_eq_getElem?_getD, hj]
  have hc (f : Table) : (∑ j : Fin J.length, (p.shop.2.getD j (0, 0)).2 * finish p f j) =
      ∑ j ∈ range p.count, (p.data j).2 * finish p f j := by
    simp only [hb, Fin.sum_univ_eq_sum_range (fun j => (p.data j).2 * finish p f j), hJ]
  constructor
  · rintro ⟨a, σ, ⟨ha, hs, ho⟩, hr, C, he, hk⟩
    let op (j : ℕ) (hj : j < p.count) (i : ℕ) (hi : i < p.len j) : Operation p.shop.1 :=
      ⟨⟨j, hJ.symm ▸ hj⟩, ⟨i, (hd ⟨j, hJ.symm ▸ hj⟩).symm ▸ hi⟩⟩
    let f : Table := fun j i => if h : j < p.count ∧ i < p.len j then
      (σ (op j h.1 i h.2), a (op j h.1 i h.2)) else (0, 0)
    have hf (j hj i hi) : f j i = (σ (op j hj i hi), a (op j hj i hi)) :=
      dite_eq_left ⟨hj, hi⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro j hj i hi
      rw [hf j hj i hi]
      have h := ha (op j hj i hi)
      have r := hr (op j hj i hi)
      rw [hm] at h
      rw [hb] at r
      exact ⟨h, r⟩
    · intro j hj i hi l hl u hu eq
      rw [hf j hj i hi, hf l hl u hu, Prod.mk.injEq] at eq
      by_contra ne
      have h := hs (op j hj i hi) (op l hl u hu) (fun e => ne (congrArg (·.1.val) e))
        eq.2 (by rw [ht]; decide) (by rw [ht]; decide)
      simp [ht, eq.1] at h
    · intro j hj i hi
      rw [hf j hj i (by omega), hf j hj _ hi]
      have h := ho _ (op j hj i (by omega)).2 (op j hj _ hi).2 rfl
      rw [ht] at h
      exact h
    · have eq : C = fun j : Fin J.length => finish p f j := by
        funext j
        have hj : j.val < p.count := hJ ▸ j.isLt
        have := hp j
        have hi : p.len j - 1 < p.len j := by omega
        have he' : p.len j - 1 + 1 = (J.get j).length := by rw [hd]; omega
        rw [finish, hf j hj _ hi, he j (op j hj _ hi).2 he', ht]
      rw [eq] at hk
      exact (hc f).symm.le.trans hk
  · rintro ⟨f, h⟩
    have hj (j : Fin J.length) : j.val < p.count := hJ ▸ j.isLt
    have hi (t : Operation p.shop.1) : t.2.val < p.len t.1 := hd t.1 ▸ t.2.isLt
    refine ⟨fun t => (f t.1 t.2).2, fun t => (f t.1 t.2).1, ⟨?_, ?_, ?_⟩, ?_,
      fun j => finish p f j, ?_, (hc f).le.trans h.cost⟩
    · intro t; rw [hm]; exact (h.valid _ (hj _) _ (hi t)).1
    · rintro ⟨j, i⟩ ⟨l, u⟩ ne eq _ _
      rw [ht, ht]
      change (f j i).1 + 1 ≤ (f l u).1 ∨ (f l u).1 + 1 ≤ (f j i).1
      by_contra! e
      have same : (f j i).1 = (f l u).1 := by omega
      have ej := h.sep _ (hj j) _ (hi ⟨j, i⟩) _ (hj l) _ (hi ⟨l, u⟩) (Prod.ext same eq)
      obtain rfl : j = l := Fin.ext ej
      have ei : i = u := by
        apply Fin.ext
        rcases le_total i.val u.val with le | le
        · have := h.span (hj j) le (hi ⟨j, u⟩); omega
        · have := h.span (hj j) le (hi ⟨j, i⟩); omega
      exact ne (ei ▸ rfl)
    · intro j i u e
      rw [ht]
      change (f j i).1 + 1 ≤ (f j u).1
      rw [e]
      exact h.step _ (hj j) _ (e ▸ hi ⟨j, u⟩)
    · intro t; rw [hb]; exact (h.valid _ (hj _) _ (hi t)).2
    · intro j i e
      have hlast := e.trans (hd j)
      rw [ht]
      change finish p f j = (f j i).1 + 1
      rw [finish, ← hlast, Nat.add_sub_cancel]

private abbrev Row := (ℕ × ℕ) × Bool

private def incident (v : ℕ) (e : Row) : Bool :=
  e.2 && (decide (v = e.1.1) || decide (v = e.1.2))

private structure Board where
  n : ℕ
  k : ℕ
  rows : List Row

namespace Board

variable (b : Board)

-- The extra blank row makes all vertex jobs nonempty, even for an empty pair list.
private def hit (v r : ℕ) := (((b.rows.map (incident v)).drop r).take 1).headD false
private def m := b.rows.length + 1
private def width := 3 * b.k + 1
private def cut := b.m * b.width

-- Even charging every vertex for the full prefix and a serial tail costs less than one gap.
private def slack := b.n * (b.cut + b.n * (3 * b.m))
private def gap := b.slack + 1
private def stop := b.cut + b.gap
private def budget := (b.n - b.k) * b.stop + b.slack
private def heavy := b.budget + 1

private def block (t : ℕ) :=
  if decide (t < b.cut) && decide (t % b.width < b.k + 1) then 2 else 1

private def route (v i : ℕ) : List ℕ :=
  if decide (i % 3 = 0) then [1] else if decide (i % 3 = 2) then [2]
  else if b.hit v (i / 3) then [1] else [1, 2]

private def spec : Spec where
  count := b.n + 2
  len j := if decide (j = 0) then b.stop else if decide (j = 1) then b.gap else 3 * b.m
  machines j i := if decide (j = 0) then [b.block i] else if decide (j = 1) then [2]
    else b.route (j - 2) i
  data j := if decide (j = 0) then (0, b.heavy) else if decide (j = 1) then (b.cut, b.heavy)
    else (0, 1)
  bound := if decide (b.n < b.k) then 0 else b.heavy * b.stop + b.heavy * b.stop + b.budget

private def Choice (s : Finset ℕ) : Prop :=
  s ⊆ range b.n ∧ s.card = b.k ∧ ∀ r, r < b.m →
    ∀ v ∈ s, ∀ u ∈ s, b.hit v r → b.hit u r → v = u

private theorem pos : 0 < b.width ∧ 0 < b.m ∧ 0 < b.gap ∧ 0 < b.stop := by
  simp [width, m, gap, stop]

private theorem lengths (j : ℕ) : 0 < b.spec.len j := by
  have := b.pos
  simp only [spec]; split_ifs <;> omega

private theorem wf : WellFormed b.spec.shop := by
  apply spec_wf _ b.lengths
  intro j i
  simp only [spec, block, route]
  split_ifs <;> simp

private theorem cost_eq (f : Table) :
    (∑ j ∈ range b.spec.count, (b.spec.data j).2 * finish b.spec f j) =
      b.heavy * finish b.spec f 0 + b.heavy * finish b.spec f 1 +
        ∑ v ∈ range b.n, finish b.spec f (v + 2) := by
  rw [show b.spec.count = 2 + b.n by simp [spec, Nat.add_comm], sum_range_add]
  simp [spec, sum_range_succ, Nat.add_comm 2]

-- A general lower bound, tight only for chains without idle time from their release.
private theorem tight {p : Spec} {f : Table} (h : Plan p f) {j : ℕ} (hj : j < p.count)
    (hl : 0 < p.len j) : (p.data j).1 + p.len j ≤ finish p f j ∧
      (finish p f j ≤ (p.data j).1 + p.len j →
        ∀ i, i < p.len j → (f j i).1 = (p.data j).1 + i) := by
  have hr := (h.valid _ hj _ hl).2
  unfold finish
  constructor
  · have := h.span hj (Nat.zero_le (p.len j - 1)) (by omega); omega
  · intro he i hi
    have := h.span hj (Nat.zero_le i) hi
    have := h.span hj (show i ≤ p.len j - 1 by omega) (by omega)
    omega

-- The two jobs occupying the break have no slack at all.
private theorem forced {f : Table} (h : Plan b.spec f) :
    b.k ≤ b.n ∧ (∀ i, i < b.stop → f 0 i = (i, b.block i)) ∧
    (∀ i, i < b.gap → f 1 i = (b.cut + i, 2)) ∧
    ∑ v ∈ range b.n, finish b.spec f (v + 2) ≤ b.budget := by
  have h0 := tight h (j := 0) (by simp [spec]) (b.lengths _)
  have h1 := tight h (j := 1) (by simp [spec]) (b.lengths _)
  change 0 + b.stop ≤ _ ∧ (finish b.spec f 0 ≤ 0 + b.stop → _) at h0
  change b.stop ≤ _ ∧ (finish b.spec f 1 ≤ b.stop → _) at h1
  rw [Nat.zero_add] at h0
  have hc := h.cost
  rw [b.cost_eq] at hc
  have lo := Nat.mul_le_mul_left b.heavy h0.1
  have hi := Nat.mul_le_mul_left b.heavy h1.1
  have hw : b.heavy = b.budget + 1 := rfl
  have hs := Nat.mul_pos (show 0 < b.heavy by omega) b.pos.2.2.2
  have bound : b.spec.bound = if b.n < b.k then 0 else
      b.heavy * b.stop + b.heavy * b.stop + b.budget := by simp [spec]
  rw [bound] at hc
  split at hc
  · omega
  have hd (c : ℕ) (h : b.heavy * c ≤ b.heavy * b.stop + b.budget) : c ≤ b.stop := by
    by_contra! hlt
    have h' := Nat.mul_le_mul_left b.heavy hlt
    rw [Nat.mul_succ] at h'
    omega
  refine ⟨by omega, ?_, ?_, by omega⟩
  · intro i hi
    have hm : (f 0 i).2 ∈ [b.block i] := (h.valid 0 (by simp [spec]) i hi).1
    exact Prod.ext (by simpa [spec] using h0.2 (hd _ (by omega)) i hi)
      (List.mem_singleton.mp hm)
  · intro i hi
    have hm : (f 1 i).2 ∈ [2] := (h.valid 1 (by simp [spec]) i hi).1
    exact Prod.ext (h1.2 (hd _ (by omega)) i hi) (List.mem_singleton.mp hm)

-- In each row the k first operations have their own positions. An incident vertex gets
-- the last free position on machine 1; all other middle operations run on machine 2.
private def offset (q v i : ℕ) :=
  if i % 3 = 0 then q else if i % 3 = 2 then 2 * b.k + 1 + q
  else if b.hit v (i / 3) then b.k else b.k + 1 + q

private def early (q v i : ℕ) : Slot :=
  let a := b.offset q v i
  (b.width * (i / 3) + a, if a < b.k + 1 then 1 else 2)

private theorem early_ok {q : ℕ} (hq : q < b.k) (v i : ℕ) (hi : i < 3 * b.m) :
    (b.early q v i).2 ∈ b.route v i ∧ (b.early q v i).1 < b.cut ∧
      (b.early q v i).2 ≠ b.block (b.early q v i).1 := by
  have ha : b.offset q v i < b.width := by unfold offset width; split_ifs <;> omega
  have hl : (b.early q v i).1 < b.cut := by
    apply (Nat.div_lt_iff_lt_mul b.pos.1).mp
    simp only [early, Nat.mul_add_div b.pos.1, Nat.div_eq_of_lt ha]; omega
  refine ⟨?_, hl, ?_⟩
  · simp only [early, route, decide_eq_true_eq, offset]
    split_ifs <;> simp_all <;> omega
  · simp only [block, hl, decide_true, Bool.true_and, decide_eq_true_eq]
    simp only [early, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    split <;> decide

private theorem early_step {q : ℕ} (hq : q < b.k) (v i : ℕ) :
    (b.early q v i).1 < (b.early q v (i + 1)).1 := by
  simp only [early, offset]
  by_cases h : i % 3 = 2
  · rw [show (i + 1) / 3 = i / 3 + 1 by omega, Nat.mul_succ]
    unfold width
    split_ifs <;> omega
  · rw [show (i + 1) / 3 = i / 3 by omega]
    split_ifs <;> omega

private theorem early_inj {s : Finset ℕ} (hs : b.Choice s) {v u i j q p : ℕ}
    (hv : v ∈ s) (hu : u ∈ s) (hi : i < 3 * b.m) (hq : q < b.k) (hp : p < b.k)
    (he : b.early q v i = b.early p u j) (hinj : q = p → v = u) : v = u := by
  have h := congrArg Prod.fst he
  have hi' : b.offset q v i < b.width := by unfold offset width; split_ifs <;> omega
  have hj' : b.offset p u j < b.width := by unfold offset width; split_ifs <;> omega
  simp only [early] at h
  have hr := congrArg (· / b.width) h
  simp only [Nat.mul_add_div b.pos.1, Nat.div_eq_of_lt hi', Nat.div_eq_of_lt hj',
    Nat.add_zero] at hr
  rw [← hr, Nat.add_left_cancel_iff, offset, offset, ← hr] at h
  split_ifs at h <;> try (apply hinj; omega)
  exact hs.2.2 (i / 3) (by omega) v hv u hu (by assumption) (by assumption)

private def run (s : Finset ℕ) (q : ℕ → ℕ) (v i : ℕ) : Slot :=
  if v ∈ s then b.early (q v) v i
  else (b.stop + (3 * b.m * v + i), if i % 3 = 2 then 2 else 1)

private def table (s : Finset ℕ) (q : ℕ → ℕ) : Table
  | 0, i => (i, b.block i)
  | 1, i => (b.cut + i, 2)
  | v + 2, i => b.run s q v i

variable {b} {s : Finset ℕ} {q : ℕ → ℕ}

private theorem run_ok (hq : ∀ v ∈ s, q v < b.k) (v i : ℕ) (hi : i < 3 * b.m) :
    (b.run s q v i).2 ∈ b.route v i ∧
    ((b.run s q v i).1 < b.cut ∧ (b.run s q v i).2 ≠ b.block (b.run s q v i).1 ∨
      b.stop ≤ (b.run s q v i).1) := by
  unfold run
  split
  · rename_i hv
    exact (b.early_ok (hq v hv) v i hi).imp_right Or.inl
  · refine ⟨?_, Or.inr (Nat.le_add_right _ _)⟩
    simp only [route, decide_eq_true_eq]
    split_ifs <;> simp
    omega

private theorem separate (hs : b.Choice s) (hq : ∀ v ∈ s, q v < b.k)
    (hinj : Set.InjOn q s) :
    ∀ j, j < b.spec.count → ∀ i, i < b.spec.len j → ∀ l, l < b.spec.count →
      ∀ u, u < b.spec.len l → b.table s q j i = b.table s q l u → j = l := by
  have ht : b.stop = b.cut + b.gap := rfl
  have h₀ (i v u : ℕ) (hi : i < b.stop) (hu : u < 3 * b.m) :
      (i, b.block i) ≠ b.run s q v u := by
    intro h
    have := (run_ok hq v u hu).2
    rw [← h] at this
    simp at this
    omega
  have h₁ (i v u : ℕ) (hi : i < b.gap) (hu : u < 3 * b.m) :
      (b.cut + i, 2) ≠ b.run s q v u := by
    intro h
    have := (run_ok hq v u hu).2
    rw [← h] at this
    simp at this
    omega
  have h₂ (i u : ℕ) : (i, b.block i) ≠ (b.cut + u, 2) := by
    rintro h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    simp [block] at e
  rintro (_ | _ | v) _ i hi (_ | _ | w) _ u hu he <;> try rfl
  all_goals simp only [table] at he
  · exact (h₂ _ _ he).elim
  · exact (h₀ _ _ _ hi hu he).elim
  · exact (h₂ _ _ he.symm).elim
  · exact (h₁ _ _ _ hi hu he).elim
  · exact (h₀ _ _ _ hu hi he.symm).elim
  · exact (h₁ _ _ _ hu hi he.symm).elim
  change i < 3 * b.m at hi
  change u < 3 * b.m at hu
  suffices v = w by omega
  by_cases hv : v ∈ s <;> by_cases hw : w ∈ s <;> simp only [run, hv, hw, ↓reduceIte] at he
  · exact b.early_inj hs hv hw hi (hq v hv) (hq w hw) he (hinj hv hw)
  · have h := (b.early_ok (hq v hv) v i hi).2.1
    rw [he] at h; dsimp at h; omega
  · have h := (b.early_ok (hq w hw) w u hu).2.1
    rw [← he] at h; dsimp at h; omega
  · have he' := congrArg (fun x : Slot => (x.1 - b.stop) / (3 * b.m)) he
    have hm := b.pos.2.1
    simpa [Nat.mul_add_div (show 0 < 3 * b.m by omega), Nat.div_eq_of_lt hi,
      Nat.div_eq_of_lt hu] using he'

private theorem run_cost (hs : b.Choice s) (hq : ∀ v ∈ s, q v < b.k) :
    ∑ v ∈ range b.n, finish b.spec (b.table s q) (v + 2) ≤ b.budget := by
  let c := fun v => finish b.spec (b.table s q) (v + 2)
  have hm := b.pos.2.1
  have he := sum_le_card_nsmul s c b.cut fun v hv => by
    change (b.run s q v (3 * b.m - 1)).1 + 1 ≤ _
    rw [run, ite_eq_left hv]
    exact (b.early_ok (hq v hv) _ _ (by omega)).2.1
  have hl := sum_le_card_nsmul (range b.n \ s) c (b.stop + b.n * (3 * b.m)) fun v hv => by
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
    change (b.run s q v (3 * b.m - 1)).1 + 1 ≤ _
    rw [run, ite_eq_right hn, Nat.mul_comm b.n]
    have := Nat.mul_le_mul_left (3 * b.m) (mem_range.mp hv)
    rw [Nat.mul_succ] at this
    dsimp; omega
  have hc := Nat.add_le_add hl he
  rw [sum_sdiff hs.1, smul_eq_mul, smul_eq_mul, card_sdiff_of_subset hs.1, card_range,
    hs.2.1, Nat.mul_add] at hc
  apply hc.trans
  have hkn : b.k ≤ b.n := by simpa [hs.2.1] using card_le_card hs.1
  unfold budget slack
  rw [Nat.mul_add b.n]
  have := Nat.mul_le_mul_right b.cut hkn
  have := Nat.mul_le_mul_right (b.n * (3 * b.m)) (Nat.sub_le b.n b.k)
  omega

private theorem pack (hs : b.Choice s) : ∃ f, Plan b.spec f := by
  let e := equivFinOfCardEq hs.2.1
  let q : ℕ → ℕ := fun v => if h : v ∈ s then e ⟨v, h⟩ else 0
  have hq (v) (hv : v ∈ s) : q v < b.k := by simp [q, hv]
  have hinj : Set.InjOn q s := by
    intro v hv w hw h
    change v ∈ s at hv
    change w ∈ s at hw
    simp only [q, dite_eq_left hv, dite_eq_left hw] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  refine ⟨b.table s q, ?_, separate hs hq hinj, ?_, ?_⟩
  · rintro (_ | _ | v) _ i hi
    · simp [table, spec]
    · simp [table, spec]
    · exact ⟨(run_ok hq v i hi).1, Nat.zero_le _⟩
  · rintro (_ | _ | v) _ i _
    · simp [table]
    · simp [table]
    · simp only [table, run]
      split
      · exact b.early_step (hq _ (by assumption)) v i
      · simp
  · have hk : b.k ≤ b.n := by simpa [hs.2.1] using card_le_card hs.1
    have hs' : finish b.spec (b.table s q) 0 = b.stop := by
      change b.stop - 1 + 1 = _
      exact Nat.sub_add_cancel b.pos.2.2.2
    have hg : finish b.spec (b.table s q) 1 = b.stop := by
      change b.cut + (b.gap - 1) + 1 = b.cut + b.gap
      rw [Nat.add_assoc, Nat.sub_add_cancel b.pos.2.2.1]
    rw [b.cost_eq, hs', hg]
    have he : b.spec.bound = b.heavy * b.stop + b.heavy * b.stop + b.budget := by
      simp [spec, Nat.not_lt.mpr hk]
    rw [he]
    exact Nat.add_le_add_left (run_cost hs hq) _

variable {f : Table} {v : ℕ}

private def Ready (b : Board) (f : Table) (v : ℕ) : Prop :=
  v < b.n ∧ finish b.spec f (v + 2) ≤ b.stop

private theorem enough (h : Plan b.spec f) :
    ∃ s : Finset ℕ, s.card = b.k ∧ ∀ v ∈ s, b.Ready f v := by
  obtain ⟨hk, _, _, hc⟩ := b.forced h
  let c v := finish b.spec f (v + 2)
  let p v := c v ≤ b.stop
  have bound : b.k ≤ #((range b.n).filter p) := by
    let late := (range b.n).filter fun v => ¬ p v
    have card := card_filter_add_card_filter_not (s := range b.n) p
    rw [card_range] at card
    have low := card_nsmul_le_sum late c b.stop fun v hv =>
      le_of_not_ge (mem_filter.mp hv).2
    rw [smul_eq_mul] at low
    have high := low.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans hc)
    by_contra! small
    have hh : b.n - b.k + 1 ≤ late.card := by unfold late; omega
    have := Nat.mul_le_mul_right b.stop hh
    rw [Nat.succ_mul] at this
    have hs : b.slack < b.stop := by unfold stop gap; omega
    unfold budget at high
    omega
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq bound
  exact ⟨s, hcard, fun v hv => ⟨mem_range.mp (mem_filter.mp (hs hv)).1,
    (mem_filter.mp (hs hv)).2⟩⟩

private theorem pinned (h : Plan b.spec f) (hv : b.Ready f v) {i a : ℕ}
    (hi : i < 3 * b.m) (ha : b.route v i = [a]) (ha' : a = 1 ∨ a = 2) :
    let x := f (v + 2) i
    x.2 = a ∧ x.1 < b.cut ∧ (x.1 % b.width < b.k + 1 ↔ a = 1) := by
  obtain ⟨_, h₀, h₁, _⟩ := b.forced h
  have hj : v + 2 < b.spec.count := Nat.add_lt_add_right hv.1 _
  have hm : (f (v + 2) i).2 ∈ b.route v i := (h.valid _ hj _ hi).1
  rw [ha, List.mem_singleton] at hm
  let t := (f (v + 2) i).1
  have ht : t < b.stop := by
    have hh := h.span hj (show i ≤ 3 * b.m - 1 by omega) (by change _ < 3 * b.m; omega)
    have he : (f (v + 2) (3 * b.m - 1)).1 + 1 ≤ b.stop := hv.2
    unfold t; omega
  have ne : a ≠ b.block t := by
    intro eq
    have := h.sep _ hj i hi 0 (by simp [spec]) t ht (by
      rw [h₀ t ht]
      exact Prod.ext rfl (hm.trans eq))
    omega
  have lt : t < b.cut := by
    by_contra! ge
    have a1 : a ≠ 1 := by simpa [block, Nat.not_lt.mpr ge] using ne
    have hu : t - b.cut < b.gap := by unfold stop at ht; omega
    have hh := h.sep _ hj i hi 1 (by simp [spec]) (t - b.cut) hu (by
      rw [h₁ _ hu, Nat.add_sub_of_le ge]
      exact Prod.ext rfl (hm.trans (ha'.resolve_left a1)))
    omega
  refine ⟨hm, lt, ?_⟩
  change t % b.width < b.k + 1 ↔ _
  simp [block, lt] at ne
  split at ne <;> omega

-- A 2 followed by a 1 must cross a row boundary. Hence each kind of marker embeds the
-- row indices strictly increasingly into themselves and stays in its own row.
private theorem aligned (h : Plan b.spec f) (hv : b.Ready f v) (r : ℕ) (hr : r < b.m) :
    (f (v + 2) (3 * r)).1 / b.width = r ∧
    (f (v + 2) (3 * r + 2)).1 / b.width = r := by
  let t i := (f (v + 2) i).1
  have hj : v + 2 < b.spec.count := Nat.add_lt_add_right hv.1 _
  have mono (i j : ℕ) (hij : i ≤ j) (hj' : j < 3 * b.m) : t i ≤ t j := by
    have := h.span hj hij hj'; unfold t; omega
  have start (i) (hi : i < b.m) := pinned h hv (i := 3 * i) (a := 1)
    (by omega) (by simp [route]) (Or.inl rfl)
  have last (i) (hi : i < b.m) := pinned h hv (i := 3 * i + 2) (a := 2)
    (by omega) (by simp [route]) (Or.inr rfl)
  have cross (i j : ℕ) (hij : i < j) (hj' : j < b.m) :
      t (3 * i + 2) / b.width < t (3 * j) / b.width := by
    have le := mono (3 * i + 2) (3 * j) (by omega) (by omega)
    have hm := Nat.div_le_div_right (c := b.width) le
    apply lt_of_le_of_ne hm
    intro eq
    have low : t (3 * j) % b.width < b.k + 1 := (start j hj').2.2.mpr rfl
    have high : ¬ t (3 * i + 2) % b.width < b.k + 1 :=
      mt (last i (by omega)).2.2.mp (by decide)
    have h₁ := Nat.div_add_mod (t (3 * i + 2)) b.width
    rw [eq] at h₁
    have := Nat.div_add_mod (t (3 * j)) b.width
    omega
  have fix (d : ℕ) (hd : d = 0 ∨ d = 2) : t (3 * r + d) / b.width = r := by
    let g : Fin b.m → Fin b.m := fun i => ⟨t (3 * i + d) / b.width,
      (Nat.div_lt_iff_lt_mul b.pos.1).mpr (by
        rcases hd with rfl | rfl
        · exact (start i i.isLt).2.1
        · exact (last i i.isLt).2.1)⟩
    have hg : StrictMono g := by
      intro i j hij
      change t (3 * i + d) / b.width < t (3 * j + d) / b.width
      exact lt_of_le_of_lt (Nat.div_le_div_right (mono (3 * i + d) (3 * i + 2)
        (by omega) (by omega))) ((cross i j hij j.isLt).trans_le (Nat.div_le_div_right
          (mono (3 * j) (3 * j + d) (by omega) (by omega))))
    exact congrArg Fin.val (congrFun hg.eq_id ⟨r, hr⟩)
  exact ⟨fix 0 (Or.inl rfl), fix 2 (Or.inr rfl)⟩

private def place (b : Board) (f : Table) (v i : ℕ) := (f (v + 2) i).1 % b.width

private theorem places (h : Plan b.spec f) (hv : b.Ready f v) {r : ℕ} (hr : r < b.m)
    {d : ℕ} (hd : d = 0 ∨ d = 1 ∧ b.hit v r) :
    b.place f v (3 * r + d) < b.k + 1 ∧
    f (v + 2) (3 * r + d) = (b.width * r + b.place f v (3 * r + d), 1) := by
  have he : b.route v (3 * r + d) = [1] := by
    rcases hd with rfl | ⟨rfl, hv'⟩
    · simp [route]
    · simp [route, Nat.mul_add_div (by decide : 0 < 3), hv']
  have hp := pinned h hv (by omega) he (Or.inl rfl)
  refine ⟨hp.2.2.mpr rfl, Prod.ext ?_ hp.1⟩
  have hj : v + 2 < b.spec.count := Nat.add_lt_add_right hv.1 _
  have hlo := h.span hj (show 3 * r ≤ 3 * r + d by omega) (by change _ < 3 * b.m; omega)
  have hhi := h.span hj (show 3 * r + d ≤ 3 * r + 2 by omega) (by change _ < 3 * b.m; omega)
  obtain ⟨ha, hb⟩ := aligned h hv r hr
  have eq : (f (v + 2) (3 * r + d)).1 / b.width = r :=
    le_antisymm ((Nat.div_le_div_right (by omega)).trans hb.le)
      (ha.ge.trans (Nat.div_le_div_right (by omega)))
  have hdiv := Nat.div_add_mod (f (v + 2) (3 * r + d)).1 b.width
  rw [eq] at hdiv
  exact hdiv.symm

-- The first markers of the chosen jobs leave exactly one machine-1 position per row.
-- Every incident middle operation must use that same position.
private theorem unpack (h : Plan b.spec f) : ∃ s, b.Choice s := by
  obtain ⟨s, hs, hv⟩ := enough h
  refine ⟨s, fun v hm => mem_range.mpr (hv v hm).1, hs, ?_⟩
  intro r hr
  let g v := b.place f v (3 * r)
  have hg (v) (hm : v ∈ s) : b.place f v (3 * r) < b.k + 1 ∧
      f (v + 2) (3 * r) = (b.width * r + b.place f v (3 * r), 1) :=
    places h (hv v hm) hr (d := 0) (Or.inl rfl)
  have hj (v) (hm : v ∈ s) : v + 2 < b.spec.count := Nat.add_lt_add_right (hv v hm).1 _
  have inj : Set.InjOn g s := by
    intro v hv' u hu' he
    change b.place f v (3 * r) = b.place f u (3 * r) at he
    have := h.sep _ (hj v hv') (3 * r) (by change _ < 3 * b.m; omega)
      _ (hj u hu') (3 * r) (by change _ < 3 * b.m; omega) (by
        rw [(hg v hv').2, (hg u hu').2, he])
    omega
  have maps : Set.MapsTo g s (range (b.k + 1)) := fun v hm => mem_range.mpr (hg v hm).1
  have uniq := existsUnique_notMem_image_of_injOn_of_card_eq_add_one inj maps (by simp [hs])
  have free (v) (hm : v ∈ s) (hit : b.hit v r) :
      b.place f v (3 * r + 1) ∈ range (b.k + 1) ∧ b.place f v (3 * r + 1) ∉ s.image g := by
    have p := places h (hv v hm) hr (d := 1) (Or.inr ⟨rfl, hit⟩)
    refine ⟨mem_range.mpr p.1, ?_⟩
    rintro hx
    obtain ⟨u, hu, e⟩ := mem_image.mp hx
    have eq : f (u + 2) (3 * r) = f (v + 2) (3 * r + 1) := by
      change b.place f u (3 * r) = _ at e
      rw [(hg u hu).2, p.2, e]
    have := h.sep _ (hj u hu) _ (by change 3 * r < 3 * b.m; omega) _ (hj v hm) _
      (by change 3 * r + 1 < 3 * b.m; omega) eq
    obtain rfl : u = v := by omega
    have lt := h.step _ (hj u hm) (3 * r) (by change _ < 3 * b.m; omega)
    rw [eq] at lt
    exact lt_irrefl _ lt
  intro v hvs u hus hvr hur
  have eq := uniq.unique (free v hvs hvr) (free u hus hur)
  have := h.sep _ (hj v hvs) (3 * r + 1) (by change _ < 3 * b.m; omega)
    _ (hj u hus) (3 * r + 1) (by change _ < 3 * b.m; omega) (by
      rw [(places h (hv v hvs) hr (Or.inr ⟨rfl, hvr⟩)).2,
        (places h (hv u hus) hr (Or.inr ⟨rfl, hur⟩)).2, eq])
  omega

private theorem accepts (b : Board) :
    multiPurposeUnitJobShopReleaseWeightedCompletionDec (bitEncode b.spec.shop) = true ↔
      ∃ s, b.Choice s := by
  rw [multiPurposeUnitJobShopReleaseWeightedCompletionDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, b.wf, true_and, spec_iff _ b.lengths]
  exact ⟨fun ⟨_, h⟩ => unpack h, fun ⟨_, h⟩ => pack h⟩

end Board

-- The counts are supplied in unary, the rows as a list. Bound both tabulations in terms
-- of the lengths of these inputs before using binary arithmetic to compute the entries.
private abbrev Bits := List Bool
private abbrev Input := Bits × Bits × List Row
private def board (x : Input) : Board := ⟨x.1.length, x.2.1.length, x.2.2⟩

open PolyRaw (const fst snd pair natAdd natMul natDiv natSub natLt natEq boolOp listMap)

private theorem polyN : PolyRaw (fun x => (board x).n) := fst.comp PolyRaw.length
private theorem polyK : PolyRaw (fun x => (board x).k) := PolyRaw.snd_fst.comp PolyRaw.length
private theorem polyM : PolyRaw (fun x => (board x).m) :=
  (PolyRaw.snd_snd.comp PolyRaw.length).comp PolyRaw.succ
private theorem polyWidth : PolyRaw (fun x => (board x).width) :=
  (natMul (const 3) polyK).comp PolyRaw.succ
private theorem polyCut : PolyRaw (fun x => (board x).cut) := natMul polyM polyWidth
private theorem polySlack : PolyRaw (fun x => (board x).slack) :=
  natMul polyN (natAdd polyCut (natMul polyN (natMul (const 3) polyM)))
private theorem polyGap : PolyRaw (fun x => (board x).gap) := polySlack.comp PolyRaw.succ
private theorem polyStop : PolyRaw (fun x => (board x).stop) := natAdd polyCut polyGap
private theorem polyBudget : PolyRaw (fun x => (board x).budget) :=
  natAdd (natMul (natSub polyN polyK) polyStop) polySlack

private theorem sizes (x : Input) :
    (board x).n ≤ (bitEncode x).length ∧ (board x).k ≤ (bitEncode x).length ∧
      (board x).m ≤ (bitEncode x).length + 1 := by
  have := PolyRaw.length_le_encode_list x.1
  have := PolyRaw.length_le_encode_list x.2.1
  have := PolyRaw.length_le_encode_list x.2.2
  simp only [board, Board.m, PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

open Polynomial in
private theorem polyLengths :
    PolyRaw (fun p : Input × ℕ => List.range ((board p.1).spec.len p.2)) := by
  have j : PolyRaw (fun p : Input × ℕ => p.2) := snd
  have h : PolyRaw (fun p : Input × ℕ => (board p.1).spec.len p.2) :=
    PolyRaw.ite ((pair j (const 0)).comp natEq) (fst.comp polyStop)
      (PolyRaw.ite ((pair j (const 1)).comp natEq) (fst.comp polyGap)
        (natMul (const 3) (fst.comp polyM)))
  let c : Polynomial ℕ := (X + 1) * (3 * X + 1)
  let d : Polynomial ℕ := 3 * (X + 1)
  apply PolyRaw.range h (c + (X * (c + X * d) + 1) + d)
  intro p
  let z := (bitEncode p).length
  have hz : (bitEncode p.1).length ≤ z := by
    unfold z; rw [PolyRaw.encode_prod p, List.length_append, length_delimit]; omega
  obtain ⟨hn, hk, hm⟩ := sizes p.1
  have hn' := hn.trans hz
  have hk' := hk.trans hz
  have hm' := hm.trans (Nat.succ_le_succ hz)
  have hc : (board p.1).cut ≤ (z + 1) * (3 * z + 1) := by
    unfold Board.cut Board.width; gcongr
  have hd : 3 * (board p.1).m ≤ 3 * (z + 1) := Nat.mul_le_mul_left 3 hm'
  have hg : (board p.1).gap ≤ z * ((z + 1) * (3 * z + 1) + z * (3 * (z + 1))) + 1 := by
    unfold Board.gap Board.slack; gcongr
  dsimp only [z] at hc hd hg
  simp only [c, d, eval_add, eval_mul, eval_X, eval_one, eval_ofNat, Board.spec, Board.stop]
  split_ifs <;> omega

private theorem polyHit :
    PolyRaw (fun p : (Input × ℕ) × ℕ => (board p.1.1).hit (p.1.2 - 2) (p.2 / 3)) := by
  have hr : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.1.2.2.map (incident (p.1.2 - 2))) := by
    have rows : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.1.2.2) :=
      fst.comp (fst.comp PolyRaw.snd_snd)
    refine listMap (f := fun p e => incident (p.1.2 - 2) e) rows ?_
    have v : PolyRaw (fun p : ((Input × ℕ) × ℕ) × Row => p.1.1.2 - 2) :=
      natSub (fst.comp (fst.comp snd)) (const 2)
    exact boolOp Bool.and (snd.comp snd) (boolOp Bool.or
      ((pair v (snd.comp (fst.comp fst))).comp natEq)
      ((pair v (snd.comp (fst.comp snd))).comp natEq))
  exact ((pair hr (natDiv snd (const 3))).comp PolyRaw.dropTakeOne).comp
    (PolyRaw.of_bits (FrameLoop.polyHead polyId))

private theorem polyRem {α : Type} [enc : BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a % g a) :=
  (natSub hf (natMul hg (natDiv hf hg))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

private theorem polyMachines :
    PolyRaw (fun p : (Input × ℕ) × ℕ => (board p.1.1).spec.machines p.1.2 p.2) := by
  have j : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.2) := fst.comp snd
  have i : PolyRaw (fun p : (Input × ℕ) × ℕ => p.2) := snd
  have r := polyRem i (const 3)
  have l := (pair i (fst.comp (fst.comp polyCut))).comp natLt
  have u := (pair (polyRem i (fst.comp (fst.comp polyWidth)))
    (fst.comp (fst.comp (polyK.comp PolyRaw.succ)))).comp natLt
  have a := PolyRaw.ite (boolOp Bool.and l u) (const 2) (const 1)
  exact PolyRaw.ite ((pair j (const 0)).comp natEq) a.singleton
    (PolyRaw.ite ((pair j (const 1)).comp natEq) (const [2])
      (PolyRaw.ite ((pair r (const 0)).comp natEq) (const [1])
        (PolyRaw.ite ((pair r (const 2)).comp natEq) (const [2])
          (PolyRaw.ite polyHit (const [1]) (const [1, 2])))))

private theorem polyShop : PolyRaw (fun x => (board x).spec.shop) := by
  have jobs : PolyRaw (fun x => List.range (board x).spec.count) :=
    PolyRaw.range (natAdd polyN (const 2)) (Polynomial.X + 2) (by
      intro x; simpa [Board.spec] using Nat.add_le_add_right (sizes x).1 2)
  have heavy := polyBudget.comp PolyRaw.succ
  have weight := natMul heavy polyStop
  have limit : PolyRaw (fun x => (board x).spec.bound) :=
    PolyRaw.ite ((pair polyN polyK).comp natLt) (const 0) (natAdd (natAdd weight weight) polyBudget)
  have data : PolyRaw (fun p : Input × ℕ => (board p.1).spec.data p.2) :=
    PolyRaw.ite ((pair snd (const 0)).comp natEq) (pair (const 0) (fst.comp heavy))
      (PolyRaw.ite ((pair snd (const 1)).comp natEq) (fst.comp (pair polyCut heavy)) (const (0, 1)))
  refine pair (pair (const 2) (pair ?_ limit))
    (listMap (f := fun x => (board x).spec.data) jobs data)
  exact listMap (f := fun x j => (List.range ((board x).spec.len j)).map fun i =>
    (1, (board x).spec.machines j i)) jobs (listMap
      (f := fun p i => (1, (board p.1).spec.machines p.2 i)) polyLengths
      (pair (const 1) polyMachines))

private theorem polyPairs : PolyRaw (fun x : Bits => pairs x.length) := by
  have rev : PolyRaw (fun x : Bits => (List.range x.length).reverse) := by
    refine (listMap (f := fun x j => 0 + x.length - 1 - j) PolyRaw.rangeLength
      (natSub (natSub (natAdd (const 0) (fst.comp PolyRaw.length)) (const 1)) snd)).congr
        fun x => ?_
    conv_rhs => rw [List.range_eq_range', List.reverse_range']
  have row : PolyRaw (fun p : Bits × ℕ =>
      ((List.range p.1.length).reverse.filter (p.2 < ·)).map (p.2, ·)) := by
    refine (PolyRaw.listFlatMap (f := fun p j => if decide (p.2 < j) then [(p.2, j)] else [])
      (fst.comp rev) (PolyRaw.ite ((pair (fst.comp snd) snd).comp natLt)
        (pair (fst.comp snd) snd).singleton PolyRaw.nil)).congr fun p => ?_
    induction (List.range p.1.length).reverse with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons, ih]; by_cases h : p.2 < i <;> simp [h]
  exact PolyRaw.listFlatMap (f := fun x i =>
    ((List.range x.length).reverse.filter (i < ·)).map (i, ·)) PolyRaw.rangeLength row

open StreamScan (scan polyScan)

-- Select one of the two unary fields or the remaining adjacency bits.
private def selectStep (field stage : Fin 3) (bit : Bool) : Fin 3 × Bits :=
  if stage ≠ 2 ∧ bit = false then (stage + 1, [])
  else (stage, if stage = field then [bit] else [])

private def select (field : Fin 3) := scan (selectStep field) (fun _ => []) 0

private theorem select_kg (k n : ℕ) (bits : Bits) (field : Fin 3) :
    select field (encodeKG k n bits) =
      if field = 0 then List.replicate k true else if field = 1 then List.replicate n true
      else bits := by
  let go := scan (selectStep field) (fun _ => [])
  have tail : go 2 bits = if field = 2 then bits else [] := by
    induction bits with
    | nil => simp [go, scan]
    | cons b bs ih =>
      unfold go at *
      rw [scan, selectStep]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, ih]
      fin_cases field <;> simp
  have second : go 1 (List.replicate n true ++ false :: bits) =
      if field = 1 then List.replicate n true else if field = 2 then bits else [] := by
    induction n with
    | zero =>
      change go 2 bits = _
      rw [tail]; fin_cases field <;> simp
    | succ n ih =>
      change (if (1 : Fin 3) = field then [true] else []) ++
        go 1 (List.replicate n true ++ false :: bits) = _
      rw [ih]; fin_cases field <;> simp [List.replicate_succ]
  induction k with
  | zero =>
    change go 1 (List.replicate n true ++ false :: bits) = _
    rw [second]; fin_cases field <;> simp
  | succ k ih =>
    change (if (0 : Fin 3) = field then [true] else []) ++ select field (encodeKG k n bits) = _
    rw [ih]; fin_cases field <;> simp [List.replicate_succ]

private def parse (x : Bits) : Input :=
  (select 1 x, select 0 x, (pairs (select 1 x).length).zip (select 2 x))

private theorem polyParse : PolyRaw parse := by
  have h (i) : PolyRaw (select i) := PolyRaw.of_bits (polyScan _ _ _)
  exact pair (h 1) (pair (h 0) ((pair ((h 1).comp polyPairs) (h 2)).comp PolyRaw.zip))

private theorem row_condition (b : Board) (s : Finset ℕ) :
    (∀ r, r < b.m → ∀ v ∈ s, ∀ u ∈ s, b.hit v r → b.hit u r → v = u) ↔
    ∀ e ∈ b.rows, ∀ v ∈ s, ∀ u ∈ s, incident v e → incident u e → v = u := by
  have atRow (r : ℕ) (hr : r < b.rows.length) (v : ℕ) :
      b.hit v r = incident v b.rows[r] := by
    simp [Board.hit, List.headD_eq_head?_getD, List.head?_take, List.head?_drop, hr]
  constructor
  · intro h e he
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
    simpa only [atRow r hr] using h r (by unfold Board.m; omega)
  · intro h r _ v hv u hu
    by_cases hr : r < b.rows.length
    · rw [atRow r hr, atRow r hr]
      exact h _ (List.getElem_mem _) v hv u hu
    · simp [Board.hit, List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hr :
        (b.rows.map (incident v)).length ≤ r)]

private theorem graph_choice {n k : ℕ} {bits : Bits} (hl : bits.length = (pairs n).length)
    (s : Finset ℕ) (hs : ∀ v ∈ s, v < n) :
    (Board.mk n k ((pairs n).zip bits)).Choice s ↔
      s.card = k ∧ KGVerify.SetOk .indep n bits (s.attachFin hs) := by
  let good := fun (p : ℕ × ℕ) (a : Bool) =>
    KGVerify.Mode.ok .indep a (decide (p.1 ∈ s)) (decide (p.2 ∈ s))
  have test : KGVerify.SetOk .indep n bits (s.attachFin hs) ↔
      ((pairs n).zip bits).all (fun e => good e.1 e.2) = true := by
    rw [KGVerify.all_zip_pairs hl good]
    simp only [KGVerify.SetOk, mem_attachFin]
    exact ⟨fun h i j hij hj => h ⟨i, by omega⟩ ⟨j, hj⟩ hij,
      fun h i j hij => h i j hij j.isLt⟩
  have sub : s ⊆ range n := fun v hv => mem_range.mpr (hs v hv)
  rw [Board.Choice, row_condition, test, List.all_eq_true, and_iff_right sub]
  apply and_congr_right
  intro _
  refine forall_congr' fun ⟨⟨i, j⟩, a⟩ => forall_congr' fun he => ?_
  have hij := (mem_pairs.mp (List.of_mem_zip he).1).1
  simp only [incident, good, KGVerify.Mode.ok, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  cases a <;> simp
  grind

private def emit (x : Bits) := bitEncode (board (parse x)).spec.shop

private theorem emit_correct {n k : ℕ} {bits : Bits} (hl : bits.length = (pairs n).length) :
    indSetDec (encodeKG k n bits) =
      multiPurposeUnitJobShopReleaseWeightedCompletionDec (emit (encodeKG k n bits)) := by
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hl, KGVerify.indep_iff,
    emit, Board.accepts]
  have he : board (parse (encodeKG k n bits)) = ⟨n, k, (pairs n).zip bits⟩ := by
    simp [board, parse, select_kg]
  rw [he]
  constructor
  · rintro ⟨s, hc, hs⟩
    have ht (v) (hv : v ∈ s.image Fin.val) : v < n := by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hv
      exact u.isLt
    have eq : (s.image Fin.val).attachFin ht = s := by ext; simp [Fin.val_inj]
    exact ⟨_, (graph_choice hl _ ht).mpr ⟨(card_image_of_injective _ Fin.val_injective).trans hc,
      eq.symm ▸ hs⟩⟩
  · rintro ⟨s, hs⟩
    have ht (v) (hv : v ∈ s) : v < n := mem_range.mp (hs.1 hv)
    obtain ⟨hc, he⟩ := (graph_choice hl s ht).mp hs
    exact ⟨_, (card_attachFin s ht).trans hc, he⟩

/-- **SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, scheduling
classification, class `mpm_shop`. -/
public theorem satDec_polyManyOneRed_multiPurposeUnitJobShopReleaseWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiPurposeUnitJobShopReleaseWeightedCompletionDec := by
  have hp : IsPolyTime emit := (polyParse.comp polyShop).isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  refine ⟨emit ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp hp), fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  simp only [Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    change indSetDec (encodeKG 1 0 []) = _
    exact emit_correct (n := 0) (bits := []) (k := 1) rfl
  | some φ =>
    simp only [toClique, flipKG, decodeKG_encodeKG]
    exact emit_correct (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion
