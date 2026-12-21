/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# A certificate for the two-machine unit-time MPM open shop with chains

The certificate supplies two tables (starts and machines), a list covering the late jobs and
an index list. The verifier checks that the latter is an initial segment of the naturals, so it
can inspect all pairs of operation positions, even when rows of the input coincide. Precedence
itself witnesses acyclicity: along an arc even the start at the first stage strictly increases.
For completeness, rank the occupied time slots to remove idle time without delaying any operation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MultipurposeFlowShopPrecedenceMakespan (completionTime Prec StagesWellFormed)

private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Bits := List Bool

/-! ### Reading the tables

The input to a nested loop is the pair of its outer context and the current element. The rules
below work for *every* representation accepted by the decoder, not just canonical encodings.
-/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → bitDecode (g s) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s a, bitDecode s = some a → (g s = true ↔ P a)

private theorem Reads.self : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem Reads.fixed (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s a hs => (decode_pair_fields (e s a hs)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s a hs => (decode_pair_fields (e s a hs)).2⟩

private theorem Reads.entry {l : A → List B} {i : A → ℕ} (d : B) (hl : Reads l) (hi : Reads i) :
    Reads (fun a => (l a).getD (i a) d) := by
  obtain ⟨x, hx, ex⟩ := hl
  obtain ⟨y, hy, ey⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hy hx) (polyFrameAt hy hx) (polyConst (bitEncode d)), ?_⟩
  intro s a hs
  have h : decodeNat (y s) = i a := Option.some.inj (ey s a hs)
  simp only [frameLt_decode (ex s a hs), ← h]
  by_cases hj : decodeNat (y s) < (l a).length
  · rw [ite_eq_left (decide_eq_true hj), List.getD_eq_getElem _ _ hj]
    exact frameAt_decode (ex s a hs) hj
  · simp [hj, bitDecode_bitEncode]

private theorem Tests.ltLength {l : A → List B} {i : A → ℕ} (hi : Reads i) (hl : Reads l) :
    Tests (fun a => i a < (l a).length) := by
  obtain ⟨x, hx, ex⟩ := hl
  obtain ⟨y, hy, ey⟩ := hi
  refine ⟨_, polyFrameLt hy hx, fun s a hs => ?_⟩
  have h : decodeNat (y s) = i a := Option.some.inj (ey s a hs)
  rw [frameLt_decode (ex s a hs), h, decide_eq_true_eq]

private theorem Tests.lt {i j : A → ℕ} (hi : Reads i) (hj : Reads j) :
    Tests (fun a => i a < j a) := by
  obtain ⟨x, hx, ex⟩ := hi
  obtain ⟨y, hy, ey⟩ := hj
  refine ⟨_, polyNatLt hx hy, fun s a hs => ?_⟩
  have h : decodeNat (x s) = i a := Option.some.inj (ex s a hs)
  have k : decodeNat (y s) = j a := Option.some.inj (ey s a hs)
  rw [h, k, decide_eq_true_eq]

private theorem Tests.eq {i j : A → ℕ} (hi : Reads i) (hj : Reads j) :
    Tests (fun a => i a = j a) := by
  obtain ⟨x, hx, ex⟩ := hi
  obtain ⟨y, hy, ey⟩ := hj
  refine ⟨_, polyNatEq hx hy, fun s a hs => ?_⟩
  have h : decodeNat (x s) = i a := Option.some.inj (ex s a hs)
  have k : decodeNat (y s) = j a := Option.some.inj (ey s a hs)
  rw [h, k, decide_eq_true_eq]

variable {P Q : A → Prop}

private theorem Tests.both (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨x, hx, ex⟩ := hp
  obtain ⟨y, hy, ey⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hx hy, fun s a hs => by
    rw [Bool.and_eq_true, ex s a hs, ey s a hs]⟩

private theorem Tests.neg (hp : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨x, hx, ex⟩ := hp
  exact ⟨_, polyNotB hx, fun s a hs => by simp [← ex s a hs]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem Tests.every {l : A → List B} {R : A → B → Prop} (hl : Reads l)
    (hr : Tests (fun z : A × B => R z.1 z.2)) : Tests (fun a => ∀ b ∈ l a, R a b) := by
  classical
  obtain ⟨x, hx, ex⟩ := hl
  obtain ⟨y, hy, ey⟩ := hr
  let p := fun c b : Bits => y (delimit c ++ b)
  have hp : IsPolyTime (fun s => p (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hy
  refine ⟨_, polyAllF (P := p) hp (c := id) ⟨Turing.idComputableInPolyTime _⟩ hx, ?_⟩
  intro s a hs
  rw [allF_decode (Q := fun b => decide (R a b)) (ex s a hs) ?_]
  · simp
  intro t b ht
  have h : bitDecode (delimit s ++ t) = some (a, b) := by
    simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hs, ht]
  exact Bool.eq_iff_iff.mpr ((ey _ _ h).trans (by simp))

private theorem Tests.mem {i : A → ℕ} {l : A → List ℕ} (hi : Reads i) (hl : Reads l) :
    Tests (fun a => i a ∈ l a) := by
  have h : Tests (fun z : A × ℕ => i z.1 = z.2) := by
    obtain ⟨x, hx, ex⟩ := hi
    exact Tests.eq ⟨_, polyFirstFrame.comp hx,
      fun s a hs => ex _ _ (decode_pair_fields hs).1⟩ Reads.self.right
  simpa using (Tests.every (R := fun a b => ¬ i a = b) hl h.neg).neg

end

/-! ### Checking the index list

Compare each entry with its successor, appending the claimed length as a sentinel. Strict
increase and the length check force the list to contain every index exactly once.
-/

private theorem shifted (xs : List ℕ) (n : ℕ) :
    ((xs.zip (xs ++ [n]).tail).all fun p => decide (p.1 < p.2)) = true ↔
      (xs ++ [n]).IsChain (· < ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys => simpa only [List.cons_append, List.tail_cons, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons] using
        and_congr_right (fun _ : a < b => ih)

private theorem initial_iff (xs : List ℕ) (n : ℕ) :
    xs.length = n ∧ (xs ++ [n]).IsChain (· < ·) ↔ xs = List.range n := by
  constructor
  · rintro ⟨hl, hc⟩
    obtain ⟨hp, _, hm⟩ := List.pairwise_append.mp hc.pairwise
    have hd : xs.Nodup := hp.imp (fun h => ne_of_lt h)
    have hs : xs ⊆ List.range n := fun x hx => List.mem_range.mpr (hm x hx n (by simp))
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h k => (lt_asymm h k).elim) hp
      List.pairwise_lt_range ((hd.subperm hs).perm_of_length_le (by simp [hl]))
  · rintro rfl
    rw [← List.range_succ]
    exact ⟨List.length_range, List.isChain_iff_pairwise.mpr List.pairwise_lt_range⟩

private theorem Tests.initial {A : Type} [BitstringEncoding A] {l : A → List ℕ} {n : A → ℕ}
    (hl : Reads l) (hn : Reads n) : Tests (fun a => l a = List.range (n a)) := by
  obtain ⟨x, hx, ex⟩ := hl
  obtain ⟨y, hy, ey⟩ := hn
  let p := fun (_ u v : Bits) => decide (decodeNat u < decodeNat v)
  have htest : IsPolyTime fun s => p (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have hz := (polyAppend hx (hy.comp polyDelimit)).comp polyAfterFrame
  refine ⟨_, IsPolyTime.combine Bool.and (polyFrameCountEq hy hx)
    (polyAll2 (P := p) htest (polyConst []) hx hz), ?_⟩
  intro s a hs
  have h := ex s a hs
  have k : decodeNat (y s) = n a := Option.some.inj (ey s a hs)
  have ht : bitDecode (afterFrame (x s ++ delimit (y s))) = some (l a ++ [n a]).tail := by
    rw [decode_list_nat] at h ⊢
    obtain ⟨bs, hb, he⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hb, ← he, ← k]
    have e : (bs.map delimit).flatten ++ delimit (y s) =
        ((bs ++ [y s]).map delimit).flatten := by simp
    have em : bs.map decodeNat ++ [decodeNat (y s)] = (bs ++ [y s]).map decodeNat := by simp
    rw [e, em]
    generalize bs ++ [y s] = ts
    cases ts with
    | nil => rfl
    | cons b ts => simp [undelimitBlocks_flatten_delimit]
  change (frameCountEq (y s) (x s) && all2 p [] (x s)
    (afterFrame (x s ++ delimit (y s)))) = true ↔ _
  rw [frameCountEq_decode h, k, all2_decode (Q := fun u v => decide (u < v)) h ht ?_]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, shifted, List.length_tail,
      List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, true_and]
    exact initial_iff _ _
  intro u v i j hu hv
  have e : decodeNat u = i := Option.some.inj hu
  have f : decodeNat v = j := Option.some.inj hv
  simp [p, e, f]

/-! ### Checking the shop

A certificate is `(n, indices, late, starts, machines)`. The common index list must cover all
three input lists. Only the job and stage positions from the instance determine which table
cells to check: absent cells denote zero, and surplus cells have no effect. Each job with any
start at or after its due date must occur in `late`; compression may make this an overestimate.
-/

private abbrev Table := List (List ℕ)
private abbrev Cert := ℕ × List ℕ × List ℕ × Table × Table

private def cell (t : Table) (j s : ℕ) : ℕ := (t.getD j []).getD s 0

private def each {B : Type} (r : List ℕ) (l : List B) (P : ℕ → Prop) : Prop :=
  ∀ i ∈ r, i < l.length → P i

private theorem each_iff {B : Type} {r : List ℕ} {l : List B} {n : ℕ} (hr : r = List.range n)
    (hl : l.length ≤ n) (P : ℕ → Prop) : each r l P ↔ ∀ i : Fin l.length, P i.val := by
  subst r
  exact ⟨fun h i => h _ (List.mem_range.mpr (i.isLt.trans_le hl)) i.isLt,
    fun h i _ hi => h ⟨i, hi⟩⟩

private def shape (i : Shop) (c : Cert) : Prop :=
  c.2.1 = List.range c.1 ∧ ¬ c.1 < i.1.length ∧ ¬ c.1 < i.2.1.length ∧
  ¬ c.1 < i.2.2.1.length ∧ ¬ i.2.2.2 < c.2.2.1.length

private def stages (r : List ℕ) (μ : Table) : Prop :=
  0 < μ.length ∧ (∀ m ∈ μ, 0 < m.length ∧ ∀ k ∈ m, k < 2) ∧
  each r μ fun s => each r μ fun t =>
    (∀ k ∈ μ.getD s [], k ∈ μ.getD t []) → (∀ k ∈ μ.getD t [], k ∈ μ.getD s []) → s = t

private def arcs (r d : List ℕ) (e : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ e, a.1 < d.length ∧ a.2 < d.length) ∧
  each r e fun s => each r e fun t =>
    ((e.getD s (0, 0)).1 = (e.getD t (0, 0)).1 → s = t) ∧
    ((e.getD s (0, 0)).2 = (e.getD t (0, 0)).2 → s = t)

private def operations (i : Shop) (r late : List ℕ) (σ a : Table) : Prop :=
  each r i.2.1 fun j => each r i.1 fun s =>
    cell a j s ∈ i.1.getD s [] ∧
    (¬ cell σ j s < i.2.1.getD j 0 → j ∈ late) ∧
    each r i.2.1 fun k => each r i.1 fun t =>
      (cell σ j s = cell σ k t → j = k → s = t) ∧
      (cell σ j s = cell σ k t → cell a j s = cell a k t → j = k) ∧
      (∀ b ∈ i.2.2.1, b.1 = j → b.2 = k → cell σ j s < cell σ k t)

private def accepts (z : Shop × Cert) : Prop :=
  shape z.1 z.2 ∧ stages z.2.2.1 z.1.1 ∧ arcs z.2.2.1 z.1.2.1 z.1.2.2.1 ∧
  operations z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

-- Apply the rules to each connective, loop, comparison and projection of the checker.
private theorem tests_accepts : Tests accepts := by
  unfold accepts shape stages arcs operations each cell
  repeat' first
    | apply Tests.both
    | apply Tests.every
    | apply Tests.neg
    | apply Tests.imp
    | apply Tests.initial
    | apply Tests.ltLength
    | apply Tests.lt
    | apply Tests.eq
    | apply Tests.mem
    | apply Reads.self
    | apply Reads.left
    | apply Reads.right
    | apply Reads.entry
    | apply Reads.fixed

/-! ### Soundness on decoded data -/

private theorem stages_iff {r : List ℕ} {μ : Table} {n : ℕ} (hr : r = List.range n)
    (hl : μ.length ≤ n) : stages r μ ↔ StagesWellFormed 2 μ ∧ ∀ m ∈ μ, m ≠ [] := by
  simp only [stages, each_iff hr hl, List.length_pos_iff, StagesWellFormed,
    List.nodup_iff_injective_get]
  constructor
  · rintro ⟨hn, hm, hi⟩
    refine ⟨⟨hn, fun m h => (hm m h).2, ?_⟩, fun m h => (hm m h).1⟩
    intro s t he
    have hs : s.val < μ.length := by simpa using s.isLt
    have ht : t.val < μ.length := by simpa using t.isLt
    have h := hi ⟨s, hs⟩ ⟨t, ht⟩
    simp only [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at h
    simp only [List.get_eq_getElem, List.getElem_map] at he
    exact Fin.ext (h (fun k hk => List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
      (fun k hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk)))
  · rintro ⟨⟨hn, hm, hi⟩, hp⟩
    refine ⟨hn, fun m h => ⟨hp m h, hm m h⟩, ?_⟩
    intro s t h k
    simp only [List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt] at h k
    have e : μ[s.val].toFinset = μ[t.val].toFinset := by
      ext a
      simp only [List.mem_toFinset]
      exact ⟨h a, k a⟩
    have eq := hi (a₁ := ⟨s, by simp⟩) (a₂ := ⟨t, by simp⟩) (by simpa using e)
    exact congrArg (@Fin.val (μ.map List.toFinset).length) eq

private theorem arcs_iff {r d : List ℕ} {e : List (ℕ × ℕ)} {n : ℕ} (hr : r = List.range n)
    (hl : e.length ≤ n) : arcs r d e ↔
      e.Nodup ∧ (∀ a ∈ e, a.1 < d.length ∧ a.2 < d.length) ∧
      (∀ a ∈ e, ∀ b ∈ e, a.1 = b.1 → a = b) ∧
      (∀ a ∈ e, ∀ b ∈ e, a.2 = b.2 → a = b) := by
  simp only [arcs, each_iff hr hl]
  constructor
  · rintro ⟨hb, h⟩
    have hi (s t : Fin e.length) :
        ((e.get s).1 = (e.get t).1 → s = t) ∧ ((e.get s).2 = (e.get t).2 → s = t) := by
      simpa only [List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt,
        List.get_eq_getElem, Fin.val_inj] using h s t
    refine ⟨List.nodup_iff_injective_get.mpr (fun s t he => (hi s t).1 (congrArg Prod.fst he)),
      hb, ?_, ?_⟩
    · intro a ha b hb' he
      obtain ⟨s, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hb'
      exact congrArg e.get ((hi s t).1 he)
    · intro a ha b hb' he
      obtain ⟨s, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hb'
      exact congrArg e.get ((hi s t).2 he)
  · rintro ⟨hd, hb, hf, hg⟩
    refine ⟨hb, fun s t => ?_⟩
    simp only [List.getD_eq_getElem _ _ s.isLt, List.getD_eq_getElem _ _ t.isLt, Fin.val_inj]
    exact ⟨fun h => hd.get_inj_iff.mp (hf _ (e.get_mem s) _ (e.get_mem t) h),
      fun h => hd.get_inj_iff.mp (hg _ (e.get_mem s) _ (e.get_mem t) h)⟩

private theorem unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]

private theorem sound {i : Shop} {c : Cert} (h : accepts (i, c)) :
    WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible i := by
  obtain ⟨⟨hr, hm, hd, he, hk⟩, hs, ha, ho⟩ := h
  obtain ⟨hw, hp⟩ := (stages_iff hr (not_lt.mp hm)).mp hs
  obtain ⟨hn, hb, hf, hg⟩ := (arcs_iff hr (not_lt.mp he)).mp ha
  simp only [operations, each_iff hr (not_lt.mp hd), each_iff hr (not_lt.mp hm)] at ho
  let σ := cell c.2.2.2.1
  let a := cell c.2.2.2.2
  have mem (j : Fin i.2.1.length) (s : Fin i.1.length) : a j s ∈ i.1.get s := by
    simpa only [List.getD_eq_getElem _ _ s.isLt, List.get_eq_getElem] using (ho j s).1
  have prec (j k : Fin i.2.1.length) (p : Prec i.2.2.1 j k) (s t : Fin i.1.length) :
      σ j s < σ k t := ((ho j s).2.2 k t).2.2 _ p rfl rfl
  have inc {j k : ℕ} (p : (j, k) ∈ i.2.2.1) : σ j 0 < σ k 0 := by
    have h0 : 0 < i.1.length := List.length_pos_iff.mpr hw.1
    exact prec ⟨j, (hb _ p).1⟩ ⟨k, (hb _ p).2⟩ p ⟨0, h0⟩ ⟨0, h0⟩
  have path {j k : ℕ} (p : Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j k) :
      σ j 0 < σ k 0 := by
    induction p with
    | single p => exact inc p
    | tail _ p ih => exact ih.trans (inc p)
  let m := fun (j : Fin i.2.1.length) (s : Fin i.1.length) =>
    (⟨a j s, hw.2.1 _ (i.1.get_mem s) _ (mem j s)⟩ : Fin 2)
  refine ⟨⟨hw, hp, hn, hb, hf, hg, fun j p => (lt_irrefl _ (path p))⟩,
    fun j s => σ j s, m, ⟨⟨mem, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s t hst
    exact (unit_disjoint _ _).mpr fun e => hst (Fin.ext (((ho j s).2.2 j t).1 e rfl))
  · intro j s k t hne heq
    apply (unit_disjoint _ _).mpr
    intro e
    have h₁ := ((ho j s).2.2 k t).2.1 e (congrArg Fin.val heq)
    exact hne (Prod.ext (Fin.ext h₁) (Fin.ext (((ho j s).2.2 k t).1 e h₁)))
  · intro j k p t
    exact Finset.sup_le_iff.mpr fun s _ => prec j k p s t
  · refine le_trans ?_ (c.2.2.1.toFinset_card_le.trans (not_lt.mp hk))
    refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ e => Fin.ext e)
    intro j hj
    apply List.mem_toFinset.mpr
    by_contra hnot
    apply (not_lt_of_ge ?_) (Finset.mem_filter.mp hj).2
    apply Finset.sup_le_iff.mpr
    intro s _
    have hlt := not_not.mp (mt (ho j s).2.1 hnot)
    rw [List.getD_eq_getElem _ _ j.isLt] at hlt
    exact hlt

/-! ### Constructing a short certificate -/

private def table {j s : ℕ} (f : Fin j → Fin s → ℕ) : Table :=
  List.ofFn fun i => List.ofFn (f i)

private theorem cell_table {j s : ℕ} (f : Fin j → Fin s → ℕ) (i : Fin j) (k : Fin s) :
    cell (table f) i k = f i k := by
  simp [cell, table, List.getD_eq_getElem?_getD]

private theorem table_length {j s : ℕ} (f : Fin j → Fin s → ℕ) (b : ℕ) (hj : j ≤ b)
    (hs : s ≤ b) (hf : ∀ i k, f i k < b) :
    (bitEncode (table f)).length ≤ b * (2 * (b * (2 * b + 1)) + 1) := by
  let g := fun row : List ℕ => (delimit (bitEncode row)).length
  have e : (bitEncode (table f)).length = ((table f).map g).sum := by
    change (((table f).map bitEncode |>.map delimit).flatten).length = _
    simp [List.length_flatten, Function.comp_def, g]
  rw [e]
  have h := List.sum_le_length_nsmul ((table f).map g) (2 * (b * (2 * b + 1)) + 1) (by
    intro v hv
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    have hrow := bounded_nat_list_encode_length_le (List.ofFn (f i)) b (by simpa using hs)
      (fun a ha => by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha; exact hf i k)
    unfold g
    rw [length_delimit]
    omega)
  simp only [List.length_map, table, List.length_ofFn, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hj)

private noncomputable def bitBudget : Polynomial ℕ :=
  let n := Polynomial.X
  let b := n * n + 2
  let row := b * (2 * b + 1)
  let grid := b * (2 * row + 1)
  2 * n + 1 + (2 * row + 1 + (2 * row + 1 + (2 * grid + 1 + grid)))

private theorem cert_length {n j s : ℕ} (hj : j ≤ n) (hs : s ≤ n) (late : List ℕ)
    (hl : late.length ≤ n) (he : ∀ a ∈ late, a < n) (σ m : Fin j → Fin s → ℕ)
    (hσ : ∀ i k, σ i k < n * n + 2) (hm : ∀ i k, m i k < 2) :
    (bitEncode (n, List.range n, late, table σ, table m)).length ≤ bitBudget.eval n := by
  let b := n * n + 2
  have hn : n ≤ b := by unfold b; nlinarith
  have hr := bounded_nat_list_encode_length_le (List.range n) b (by simpa using hn)
    (fun _ h => (List.mem_range.mp h).trans_le hn)
  have hlate := bounded_nat_list_encode_length_le late b (hl.trans hn)
    (fun a h => (he a h).trans_le hn)
  have ht := table_length σ b (hj.trans hn) (hs.trans hn) hσ
  have ha := table_length m b (hj.trans hn) (hs.trans hn) (fun i k =>
    (hm i k).trans_le (by unfold b; omega))
  have hsize : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have pair {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (u : A) (v : B) :
      (bitEncode (u, v)).length = 2 * (bitEncode u).length + 1 + (bitEncode v).length := by
    change (delimit (bitEncode u) ++ bitEncode v).length = _
    rw [List.length_append, length_delimit]
  simp only [pair, BinaryNatEncoding.length_bitEncode, bitBudget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  unfold b at *
  omega

private theorem complete {x : Bits} {i : Shop} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ bitBudget.eval x.length ∧ accepts (i, c) := by
  classical
  have hs := decoded_fst_list_length_le hx
  have hj := decoded_middle_list_length_le hx
  have he := (decoded_middle_list_length_le (decode_pair_fields hx).2).trans
    (length_afterFrame_le x)
  obtain ⟨σ, a, ⟨⟨hm, hjob, hmach⟩, hp⟩, hk⟩ := hf
  let late := Finset.univ.filter fun j : Fin i.2.1.length =>
    i.2.1.get j < completionTime (fun _ _ => 1) σ j
  let ls := late.toList.map Fin.val
  let slots := Finset.univ.image fun p : Fin i.2.1.length × Fin i.1.length => σ p.1 p.2
  let rank := fun t => (slots.filter fun u => u < t).card
  have occurs (j s) : σ j s ∈ slots := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have le (t : ℕ) : rank t ≤ t := by
    exact le_trans (Finset.card_le_card (t := Finset.range t) fun u hu =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hu).2) (Finset.card_range t).le
  have strict {j s k t} (h : σ j s < σ k t) : rank (σ j s) < rank (σ k t) := by
    apply Finset.card_lt_card
    refine ⟨fun u hu => Finset.mem_filter.mpr ((Finset.mem_filter.mp hu).imp_right
      (fun h' => lt_trans h' h)), ?_⟩
    intro hsub
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨occurs j s, h⟩))).2
  have inj {j s k t} (h : rank (σ j s) = rank (σ k t)) : σ j s = σ k t :=
    le_antisymm (le_of_not_gt fun h' => (strict h').ne h.symm)
      (le_of_not_gt fun h' => (strict h').ne h)
  let starts := fun j s => rank (σ j s)
  let machines := fun j s => (a j s).val
  have hlen : ls.length = late.card := by simp [ls]
  refine ⟨(x.length, List.range x.length, ls, table starts, table machines),
    cert_length hj hs ls ?_ ?_ starts machines ?_ (fun j s => (a j s).isLt),
    ⟨rfl, not_lt.mpr hs, not_lt.mpr hj, not_lt.mpr he, not_lt.mpr (hlen.le.trans hk)⟩,
    (stages_iff rfl hs).mpr ⟨hw.1, hw.2.1⟩, (arcs_iff rfl he).mpr
      ⟨hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1⟩, ?_⟩
  · rw [hlen]
    exact (Finset.card_filter_le _ _).trans (by simpa using hj)
  · intro v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact j.isLt.trans_le hj
  · intro j s
    have hcard : slots.card ≤ i.2.1.length * i.1.length :=
      Finset.card_image_le.trans (by simp)
    exact lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (hcard.trans (Nat.mul_le_mul hj hs)))
      (by omega)
  · simp only [operations, each_iff (rfl : List.range x.length = _) hj,
      each_iff (rfl : List.range x.length = _) hs, cell_table, starts, machines]
    intro j s
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.getD_eq_getElem _ _ s.isLt, List.get_eq_getElem] using hm j s
    · intro h
      refine List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩), rfl⟩
      rw [List.getD_eq_getElem _ _ j.isLt] at h
      exact lt_of_lt_of_le (Nat.lt_succ_of_le ((not_lt.mp h).trans (le _)))
        (Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s))
    · intro k t
      refine ⟨?_, ?_, ?_⟩
      · intro eq hjk
        obtain rfl := Fin.ext hjk
        by_contra hne
        exact (unit_disjoint _ _).mp (hjob j s t (fun h => hne (congrArg Fin.val h))) (inj eq)
      · intro eq ha
        by_contra hne
        have hpair : (j, s) ≠ (k, t) := fun h => hne (congrArg (fun p => p.1.val) h)
        exact (unit_disjoint _ _).mp (hmach j s k t hpair (Fin.ext ha)) (inj eq)
      · rintro ⟨u, v⟩ h rfl rfl
        exact strict (lt_of_lt_of_le (Nat.lt_succ_self _)
          ((Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)).trans (hp j k h t)))

/-! ### The verifier on arbitrary bitstrings -/

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  decide (∃ i c, bitDecode q.1 = some i ∧ bitDecode q.2 = some c ∧ accepts (i, c))

private theorem verify_poly : IsPolyTime verify := by
  classical
  obtain ⟨g, hg, eg⟩ := tests_accepts
  have hd : PolyDecodable (Shop × Cert) := by
    repeat' first
      | apply polyDecodable_prod
      | apply polyDecodable_list
      | exact polyDecodable_nat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have packed := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (IsPolyTime.combine Bool.and (hd _ packed) (packed.comp hg)) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hx : bitDecode (α := Shop) x with
  | none => simp [hx, verify]
  | some i =>
    cases hw : bitDecode (α := Cert) w with
    | none => simp [hx, hw, verify]
    | some c =>
      have he : bitDecode (delimit x ++ w) = some (i, c) := by
        rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
        simp [hx, hw]
      simp [eg _ _ he, verify, hx, hw]

/-- **MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣU_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopTwoMachinesUnitChainsLateJobs_mem_NP :
    mpmOpenShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bitBudget, verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := Shop) x with
  | none => simp [mpmOpenShopTwoMachinesUnitChainsLateJobsDec, hx, verify]
  | some i =>
    simp only [mpmOpenShopTwoMachinesUnitChainsLateJobsDec, hx, verify, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, ha⟩ := complete hx hw hf
      exact ⟨bitEncode c, hl, i, c, rfl, bitDecode_bitEncode c, ha⟩
    · rintro ⟨w, _, j, c, h, _, ha⟩
      obtain rfl := Option.some.inj h
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs
