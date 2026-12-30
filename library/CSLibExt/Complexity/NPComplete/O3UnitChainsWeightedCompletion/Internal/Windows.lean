/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion.Internal.Tight
public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-partition to the three-machine unit open shop with chains

The instance built from a three-partition instance, and the equivalence between its
feasibility for `O3|p_ij=1;chains|Σw_iC_i` and the three-partition answer, malformed instances
included.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
namespace Internal

/-! ## Occupied intervals and paths of adjacent runs -/

namespace Windows
open Finset

variable {ι : Type} [Fintype ι]

private def busy (s d : ι → ℕ) (t : ℕ) : Finset ι :=
  univ.filter fun i => s i ≤ t ∧ t < s i + d i

private structure Full (s d : ι → ℕ) (H : ℕ) : Prop where
  pos : ∀ i, 0 < d i
  bound : ∀ i, s i + d i ≤ H
  slots : ∀ t < H, (busy s d t).card = 3

private def Apart (s d : ι → ℕ) (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i + d i ≤ s j ∨ s j + d j ≤ s i

variable {s d : ι → ℕ} {H : ℕ}

private theorem Full.next (h : Full s d H) {t : ℕ} (ht : t < H)
    (he : ∃ i, s i + d i = t) : ∃ j, s j = t := by
  obtain ⟨i, hi⟩ := he
  have := h.pos i
  by_contra! hn
  have hsub : busy s d t ⊂ busy s d (t - 1) := by
    constructor
    · intro j hj
      simp only [busy, mem_filter, mem_univ, true_and] at hj ⊢
      have := hn j
      omega
    · intro hback
      have hmem : i ∈ busy s d (t - 1) := by simp only [busy, mem_filter, mem_univ, true_and]; omega
      have := hback hmem
      simp [busy, hi] at this
  have hc := card_lt_card hsub
  rw [h.slots _ ht, h.slots _ (by omega)] at hc
  omega

-- The path starts after a specified completed run. Every selected run on the path
-- starts at the initial boundary or at a finish of the preceding run.
private theorem Full.path (h : Full s d H) (t : ℕ) (ht : t ≤ H) (he : ∃ i, s i + d i = t) :
    ∃ A : Finset ι, (∀ i ∈ A, t ≤ s i) ∧ Apart s d A ∧
      t + ∑ i ∈ A, d i = H ∧
      ∀ i ∈ A, s i = t + ∑ j ∈ A with s j < s i, d j := by
  classical
  rcases ht.eq_or_lt with rfl | hlt
  · exact ⟨∅, by simp, by simp [Apart], by simp, by simp⟩
  obtain ⟨i, hi⟩ := h.next hlt he
  have hpos := h.pos i
  obtain ⟨A, hA, hdis, hsum, hstart⟩ := h.path (s i + d i) (h.bound i) ⟨i, rfl⟩
  have hni : i ∉ A := fun hmem => by have := hA i hmem; omega
  refine ⟨insert i A, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · omega
    · have := hA j hj; omega
  · intro j hj k hk hjk
    rcases mem_insert.mp hj with hji | hj' <;> rcases mem_insert.mp hk with hki | hk'
    · exact (hjk (hji.trans hki.symm)).elim
    · exact Or.inl (hji.symm ▸ hA _ hk')
    · exact Or.inr (hki.symm ▸ hA _ hj')
    · exact hdis _ hj' _ hk' hjk
  · rw [sum_insert hni]; omega
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have hempty : (A.filter fun k => s k < s j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro k hk
        obtain ⟨hk, hlt'⟩ := mem_filter.mp hk
        have := hA k hk
        omega
      rw [filter_insert, ite_eq_right (lt_irrefl _), hempty, sum_empty, add_zero, hi]
    · have hlt' : s i < s j := by have := hA j hj; omega
      rw [filter_insert, ite_eq_left hlt', sum_insert (fun he => hni (mem_filter.mp he).1)]
      have := hstart j hj
      omega
termination_by H - t

end Windows

/-! ## Isolation of a path by residues -/

namespace Windows
open Finset
variable {ι : Type} [Fintype ι] {s d : ι → ℕ} {H L E : ℕ}

private theorem mark_zero (A : Finset ι) (mark : ι → ℕ)
    (hc : Fintype.card ι < E) (hL : E * E < L)
    (ht : L ∣ ∑ i ∈ A, d i)
    (hd : ∀ i ∈ A, (mark i = 0 ∧ L ∣ d i) ∨ (mark i = 1 ∧ L ∣ d i + E) ∨
      (mark i = 2 ∧ d i ≡ E - 1 [MOD L])) : ∀ i ∈ A, mark i = 0 := by
  classical
  have he : 0 < E := by omega
  have hs : ∀ B ⊆ A, ((∑ i ∈ B, d i) + ∑ i ∈ B, (if mark i = 1 then E else 0)) ≡
      (∑ i ∈ B, (if mark i = 2 then E - 1 else 0)) [MOD L] := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert i B hi ih =>
      intro h
      have h1 : d i + (if mark i = 1 then E else 0) ≡
          (if mark i = 2 then E - 1 else 0) [MOD L] := by
        rcases hd i (h (mem_insert_self _ _)) with ⟨hm, hm'⟩ | ⟨hm, hm'⟩ | ⟨hm, hm'⟩
        · simpa [hm] using hm'.modEq_zero_nat
        · simpa [hm] using hm'.modEq_zero_nat
        · simpa [hm] using hm'
      rw [sum_insert hi, sum_insert hi, sum_insert hi, add_add_add_comm]
      exact h1.add (ih (fun j hj => h (mem_insert_of_mem hj)))
  have hr := hs A Subset.rfl
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hr
  set a := (A.filter fun i => mark i = 1).card
  set b := (A.filter fun i => mark i = 2).card
  have ha : a < E := lt_of_le_of_lt (card_le_univ _) hc
  have hb : b < E := lt_of_le_of_lt (card_le_univ _) hc
  have hr' : a * E ≡ b * (E - 1) [MOD L] := by
    simpa only [zero_add] using ((ht.modEq_zero_nat.add_right (a * E)).symm.trans hr)
  unfold Nat.ModEq at hr'
  rw [Nat.mod_eq_of_lt (lt_trans (Nat.mul_lt_mul_of_pos_right ha he) hL),
    Nat.mod_eq_of_lt ((Nat.mul_le_mul hb.le (Nat.sub_le _ _)).trans_lt hL)] at hr'
  have hbez : b * (E - 1) + b = b * E := by rw [← Nat.mul_succ, show (E - 1).succ = E by omega]
  have hbd : E ∣ b := (Nat.dvd_add_iff_right (show E ∣ b * (E - 1) from hr' ▸ dvd_mul_left E a)).mpr
    (hbez.symm ▸ dvd_mul_left E b)
  have hb0 := Nat.eq_zero_of_dvd_of_lt hbd hb
  have ha0 : a = 0 := by rw [hb0, zero_mul] at hr'; exact (mul_eq_zero.mp hr').resolve_right he.ne'
  intro i hi
  rcases hd i hi with hm|hm|hm
  · exact hm.1
  · exact False.elim ((card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hm.1⟩⟩).ne' ha0)
  · exact False.elim ((card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hm.1⟩⟩).ne' hb0)

private theorem isolate (h : Full s d H) (mark : ι → ℕ) (hc : Fintype.card ι < E)
    (hL : E * E < L) (hH : L ∣ H) (he : ∃ i, s i + d i = L)
    (hd : ∀ i, L ≤ s i → (mark i = 0 ∧ L ∣ d i) ∨ (mark i = 1 ∧ L ∣ d i + E) ∨
      (mark i = 2 ∧ d i ≡ E - 1 [MOD L]))
    (hz : L + ∑ i ∈ univ with mark i = 0, d i = H) :
    Apart s d (univ.filter fun i => mark i = 0) ∧
    ∀ i, mark i = 0 → L ≤ s i ∧ L ∣ s i := by
  classical
  have hle : L ≤ H := by obtain ⟨i, hi⟩ := he; rw [← hi]; exact h.bound i
  obtain ⟨A, hA, hdj, hs, hst⟩ := h.path L hle he
  have ht : L ∣ ∑ i ∈ A, d i := (Nat.dvd_add_iff_right (dvd_refl L)).mpr (hs.symm ▸ hH)
  have hm := mark_zero A mark hc hL ht (fun i hi => hd i (hA i hi))
  have hsub : A ⊆ univ.filter fun i => mark i = 0 := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, hm i hi⟩
  have hEq : A = univ.filter fun i => mark i = 0 := by
    refine Subset.antisymm hsub ?_
    intro i hi
    by_contra hn
    have hsum := sum_le_sum_of_subset (show insert i A ⊆ univ.filter fun j => mark j = 0 from
      insert_subset hi hsub) (f := d)
    rw [sum_insert hn] at hsum
    have := h.pos i
    omega
  rw [← hEq]
  refine ⟨hdj, fun i hi => ?_⟩
  have hmem : i ∈ A := hEq.symm ▸ mem_filter.mpr ⟨mem_univ _, hi⟩
  refine ⟨hA i hmem, ?_⟩
  rw [hst i hmem]
  refine dvd_add (dvd_refl _) (Finset.dvd_sum fun j hj => ?_)
  have hj' := (mem_filter.mp hj).1
  have hj0 := hm j hj'
  rcases hd j (hA j hj') with h | h | h
  · exact h.2
  · omega
  · omega

end Windows

/-! ## Runs of the shop instance -/

namespace Windows
open Finset

public structure Data where
  xs : List ℕ
  B : ℕ
  p : ℕ

namespace Data
variable (g : Data)
public abbrev Item := Fin g.xs.length
public abbrev Bin := Fin g.p
public abbrev Run := Fin 3 ⊕ (g.Bin × Fin 5) ⊕ g.Item

private def root (k : Fin 3) : g.Run := .inl k
private def atBin (q : g.Bin) (k : Fin 5) : g.Run := .inr (.inl (q, k))
private def item (j : g.Item) : g.Run := .inr (.inr j)

@[expose] public def E := 5 * g.p + g.xs.length + 5
@[expose] public def L := g.E * g.E + 2 * g.E + 1
@[expose] public def D := 3 * (g.B + 1) + g.B
@[expose] public def X := g.D * g.L
@[expose] public def P := 2 * g.X + g.L
@[expose] public def H := g.L + g.p * g.P
private def base (i : ℕ) := g.L + i * g.P
@[expose] public def width (j : g.Item) := 2 * (g.xs.get j + (g.B + 1)) * g.L

@[expose]
public def rootLen (k : ℕ) := if k = 0 then g.L else if k = 1 then g.L + g.p else g.L + g.p + g.X

@[expose] public def partLen (q k : ℕ) :=
  if k < 2 then g.X - g.E else if k = 2 then g.L else
    (if k = 4 ∧ q + 1 = g.p then 0 else g.X) + g.L + (g.E - 1)

@[expose] public def dur : g.Run → ℕ
  | .inl k => g.rootLen k
  | .inr (.inl (q, k)) => g.partLen q k
  | .inr (.inr j) => g.width j

private def mark : g.Run → ℕ
  | .inl _ => 3
  | .inr (.inl (_, k)) => if k.val < 2 then 1 else if k.val = 2 then 0 else 2
  | .inr (.inr _) => 0

private def Packed := ∃ b : g.Item → g.Bin, ∀ q, ∑ j ∈ univ with b j = q, g.width j = 2 * g.X

private theorem card_lt : Fintype.card g.Run < g.E := by
  simp [Run, Bin, Item, E]; omega

public theorem p_lt : g.p < g.E := by unfold E; omega
private theorem E_lt : 2 * g.E < g.L := by unfold L; omega
private theorem L_pos : 0 < g.L := by have := g.E_lt; omega
private theorem X_ge : g.L ≤ g.X := Nat.le_mul_of_pos_left _ (by unfold D; omega)
private theorem P_pos : 0 < g.P := by unfold P; have := g.L_pos; omega

private theorem dur_pos (r : g.Run) : 0 < g.dur r := by
  have := g.L_pos
  have := g.X_ge
  have := g.E_lt
  rcases r with k | ⟨q, k⟩ | j
  · simp only [dur, rootLen]; split_ifs <;> omega
  · simp only [dur, partLen]; split_ifs <;> omega
  · exact Nat.mul_pos (by omega) g.L_pos

private theorem d0 (q : g.Bin) : g.dur (g.atBin q 0) = g.X - g.E := rfl
private theorem d1 (q : g.Bin) : g.dur (g.atBin q 1) = g.X - g.E := rfl
private theorem d2 (q : g.Bin) : g.dur (g.atBin q 2) = g.L := rfl
private theorem d3 (q : g.Bin) : g.dur (g.atBin q 3) = g.X + g.L + (g.E - 1) := rfl
private theorem d4 (q : g.Bin) : g.dur (g.atBin q 4) =
    (if q.val + 1 = g.p then 0 else g.X) + g.L + (g.E - 1) := by
  simp [dur, atBin, partLen]

private theorem sum_red : ∑ r ∈ univ with g.mark r = 0, g.dur r =
    g.p * g.L + ∑ j, g.width j := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_five, mark, dur, partLen, Bin]

private theorem sum_dur (hp : 0 < g.p) : ∑ r, g.dur r =
    2 * g.H + g.L + g.p * g.L + ∑ j, g.width j := by
  let z : g.Bin := ⟨g.p - 1, by omega⟩
  have hpiece (q : g.Bin) :
      (∑ k, g.dur (g.atBin q k)) + (if q = z then g.X else 0) + 2 =
        2 * g.P + g.L := by
    rw [Fin.sum_univ_five, d0, d1, d2, d3, d4, P]
    have hz : q.val + 1 = g.p ↔ q = z := by rw [Fin.ext_iff]; dsimp [z]; omega
    have := g.E_lt
    have := g.p_lt
    have := g.X_ge
    simp only [hz]; split <;> omega
  have ht := sum_congr (s₁ := univ) rfl fun q (_ : q ∈ (univ : Finset g.Bin)) => hpiece q
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at ht
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  change g.L + (g.L + g.p) + (g.L + g.p + g.X) +
      ((∑ q, ∑ k, g.dur (g.atBin q k)) + ∑ j, g.width j) = _
  unfold H
  nlinarith

private theorem total_iff (hp : 0 < g.p) : (∑ r, g.dur r) = 3 * g.H ↔
    (∑ j, g.width j) = g.p * (2 * g.X) := by
  rw [g.sum_dur hp, H, P, Nat.mul_add]; constructor <;> intro h <;> nlinarith

private theorem Packed.total {g : Data} (hb : g.Packed) : ∑ j, g.width j = g.p * (2 * g.X) := by
  obtain ⟨b, hb⟩ := hb
  rw [← sum_fiberwise univ b g.width, sum_congr rfl (fun q _ => hb q)]
  simp [Bin]

private structure Ordered (s : g.Run → ℕ) : Prop where
  roots : ∀ k, s (g.root k) = 0
  first : ∀ q, s (g.atBin q 0) + (g.X - g.E) ≤ s (g.atBin q 1)
  second : ∀ q, s (g.atBin q 1) + (g.X - g.E) ≤ s (g.atBin q 2)
  next : ∀ q r : g.Bin, q.val + 1 = r.val → s (g.atBin q 2) + g.L ≤ s (g.atBin r 0)

private theorem red_only (hp : 0 < g.p) {s : g.Run → ℕ} (h : Full s g.dur g.H) (ho : g.Ordered s)
    (ht : (∑ r, g.dur r) = 3 * g.H) :
    Apart s g.dur (univ.filter fun i => g.mark i = 0) ∧
    ∀ i, g.mark i = 0 → g.L ≤ s i ∧ g.L ∣ s i := by
  have hX : g.L ∣ g.X := dvd_mul_left _ _
  have hP : g.L ∣ g.P := dvd_add (dvd_mul_of_dvd_right hX 2) (dvd_refl _)
  have hH : g.L ∣ g.H := dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hP _)
  apply isolate h g.mark g.card_lt (by unfold L; omega) hH
  · exact ⟨g.root 0, by rw [ho.roots, zero_add]; rfl⟩
  · intro i hi
    rcases i with k | ⟨q, k⟩ | j
    · have hk := ho.roots k; unfold root at hk; have := g.L_pos; omega
    · simp only [mark, dur, partLen]
      by_cases hk : k.val < 2
      · right; left
        have := g.X_ge; have := g.E_lt
        simp only [hk, ↓reduceIte, Nat.sub_add_cancel (show g.E ≤ g.X by omega), hX, and_self]
      · by_cases he : k = 2
        · subst k; exact Or.inl ⟨rfl, dvd_refl _⟩
        · right; right
          have hne : k.val ≠ 2 := fun hh => he (Fin.ext hh)
          simp only [hk, hne, ↓reduceIte, true_and]
          have hd : g.L ∣ (if k.val = 4 ∧ q.val + 1 = g.p then 0 else g.X) + g.L := by
            split <;> exact dvd_add (by first | exact dvd_zero _ | exact hX) (dvd_refl _)
          simpa using hd.modEq_zero_nat.add_right (g.E - 1)
    · exact Or.inl ⟨rfl, dvd_mul_left _ _⟩
  · rw [sum_red, (g.total_iff hp).mp ht, H, P]; ring

end Data
end Windows

/-! ## Reading a packing from the separators -/

namespace Windows
open Finset

private theorem grid_eq {p P : ℕ} (t : Fin p → ℕ)
    (h0 : ∀ i, i.val = 0 → P ≤ t i)
    (hstep : ∀ i j, i.val + 1 = j.val → t i + P ≤ t j)
    (hbound : ∀ i, t i ≤ p * P) : ∀ i, t i = (i.val + 1) * P := by
  have hpair (k : ℕ) : ∀ i j : Fin p, i.val + k = j.val → t i + k * P ≤ t j := by
    induction k with
    | zero =>
      intro i j hij
      have : i = j := Fin.ext (by omega)
      simp [this]
    | succ k ih =>
      intro i j hij
      let r : Fin p := ⟨i.val + k, by omega⟩
      have h := ih i r rfl
      have h' := hstep r j (by dsimp [r]; omega)
      rw [Nat.succ_mul]; omega
  intro i
  have hpos := i.isLt
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨p - 1, by omega⟩
  have h := hpair i.val a i (by simp [a])
  have h' := hpair (p - 1 - i.val) i b (by dsimp [b]; omega)
  have hab := h0 a rfl
  have hbb := hbound b
  have e : (p - 1 - i.val) * P + (i.val + 1) * P = p * P := by rw [← add_mul]; congr 1; omega
  rw [Nat.succ_mul] at e ⊢
  omega

private theorem bound_sum {ι : Type} {s d : ι → ℕ} {A : Finset ι} {a b : ℕ}
    (ha : ∀ i ∈ A, a ≤ s i ∧ s i + d i ≤ a + b)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → s i + d i ≤ s j ∨ s j + d j ≤ s i) :
    ∑ i ∈ A, d i ≤ b := by
  let f (i : ι) := Ico (s i) (s i + d i)
  have hsub : A.biUnion f ⊆ Ico a (a + b) := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp ht
    have := ha i hi
    simp only [f, mem_Ico] at ht ⊢
    omega
  have hdis : (A : Set ι).PairwiseDisjoint f := by
    intro i hi j hj hij
    have := hd i hi j hj hij
    apply disjoint_left.mpr
    intro t h1 h2
    simp only [f, mem_Ico] at h1 h2
    omega
  have hc := card_le_card hsub
  rw [card_biUnion hdis] at hc
  simpa [f] using hc

namespace Data
variable (g : Data) {s : g.Run → ℕ}

private theorem start_ge (h : Full s g.dur g.H) (ho : g.Ordered s) (q : g.Bin) :
    g.L ≤ s (g.atBin q 0) := by
  by_contra! hl
  let t := s (g.atBin q 0)
  have ht : t < g.H := hl.trans_le (Nat.le_add_right _ _)
  have hm (k : Fin 3) : g.root k ∈ busy s g.dur t := by
    have hk : g.L ≤ g.dur (g.root k) := by simp only [dur, root, rootLen]; split_ifs <;> omega
    simp only [busy, mem_filter, mem_univ, true_and, ho.roots, t]; omega
  have hmem : g.atBin q 0 ∈ busy s g.dur t := by
    simp only [busy, mem_filter, mem_univ, true_and, t]; have := g.dur_pos (g.atBin q 0); omega
  let A := univ.image g.root
  have hc : A.card = 3 := by
    rw [show A = _ from rfl, card_image_of_injective _ (show Function.Injective g.root from
      fun _ _ hh => Sum.inl.inj hh)]
    simp
  have hn : g.atBin q 0 ∉ A := by simp [A, root, atBin]
  have hle := card_le_card (insert_subset hmem (show A ⊆ busy s g.dur t from by
    intro k hk; obtain ⟨i, _, rfl⟩ := mem_image.mp hk; exact hm i))
  rw [card_insert_of_notMem hn, hc, h.slots t ht] at hle
  omega

private theorem separator (h : Full s g.dur g.H) (ho : g.Ordered s)
    (hm : ∀ i, g.mark i = 0 → g.L ≤ s i ∧ g.L ∣ s i) :
    ∀ q : g.Bin, s (g.atBin q 2) = (q.val + 1) * g.P := by
  have hd (i : g.Bin) := (hm (g.atBin i 2) rfl).2
  have hdp : g.L ∣ g.P := dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_refl _)
  have round (a : ℕ) (q : g.Bin) (ha : g.L ∣ a)
      (hle : a + g.L ≤ s (g.atBin q 0)) : a + g.P ≤ s (g.atBin q 2) := by
    have h1 := ho.first q
    have h2 := ho.second q
    have := g.E_lt
    have := g.X_ge
    have hl : a + g.P < s (g.atBin q 2) + g.L := by unfold P; omega
    exact ((dvd_add ha hdp).modEq_zero_nat.trans (hd q).modEq_zero_nat.symm).le_of_lt_add hl
  apply grid_eq (fun q => s (g.atBin q 2))
  · intro q _
    simpa using round 0 q (dvd_zero _) (by simpa using g.start_ge h ho q)
  · exact fun i j hij => round _ j (hd i) (ho.next i j hij)
  · intro q
    have hb := h.bound (g.atBin q 2)
    rw [d2, H] at hb
    omega

private theorem backward (hp : 0 < g.p) (h : Full s g.dur g.H) (ho : g.Ordered s)
    (ht : (∑ r, g.dur r) = 3 * g.H) : g.Packed := by
  obtain ⟨hdis, hm⟩ := g.red_only hp h ho ht
  have hsep := g.separator h ho hm
  have hred (j : g.Item) : g.item j ∈ univ.filter fun r => g.mark r = 0 :=
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hin (j : g.Item) : ∃ q : g.Bin, g.base q ≤ s (g.item j) ∧
      s (g.item j) + g.width j ≤ g.base q + 2 * g.X := by
    have h0 := (hm (g.item j) rfl).1
    have h1 := h.bound (g.item j)
    have h2 := g.dur_pos (g.item j)
    unfold H at h1
    let x := s (g.item j) - g.L
    let q := x / g.P
    have hq : q < g.p := (Nat.div_lt_iff_lt_mul g.P_pos).mpr (by dsimp [x]; omega)
    have hlow : q * g.P ≤ x := Nat.div_mul_le_self _ _
    have hhigh : x < (q + 1) * g.P := (Nat.div_lt_iff_lt_mul g.P_pos).mp (Nat.lt_succ_self q)
    let r : g.Bin := ⟨q, hq⟩
    have hD := hdis _ (hred j) (g.atBin r 2) (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (by simp [item, atBin])
    rw [hsep, d2, Nat.succ_mul] at hD
    change s (g.item j) + g.width j ≤ q * g.P + g.P ∨ q * g.P + g.P + g.L ≤ s (g.item j) at hD
    refine ⟨r, ?_⟩
    change g.L + q * g.P ≤ _ ∧ _ ≤ g.L + q * g.P + 2 * g.X
    rw [Nat.succ_mul] at hhigh
    dsimp only [x] at hlow hhigh
    have : g.P = 2 * g.X + g.L := rfl
    omega
  choose b hb using hin
  refine ⟨b, ?_⟩
  have hle (q : g.Bin) (_ : q ∈ univ) : (∑ j ∈ univ with b j = q, g.width j) ≤ 2 * g.X := by
    apply bound_sum (s := fun j => s (g.item j)) (a := g.base q)
    · intro i hi
      rw [← (mem_filter.mp hi).2]; exact hb i
    · intro i _ j _ hij
      exact hdis _ (hred i) _ (hred j) (by simpa [item] using hij)
  have heq := (sum_eq_sum_iff_of_le hle).mp (by
    rw [sum_fiberwise, (g.total_iff hp).mp ht]; simp [Bin])
  exact fun q => heq q (mem_univ q)

end Data
end Windows

/-! ## Times and lanes from a packing -/

namespace Windows.Data
open Finset
variable (g : Data) (b : g.Item → g.Bin)

private def offset (j : g.Item) : ℕ := ∑ i ∈ univ with b i = b j ∧ i < j, g.width i

private theorem offset_le (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X) (j : g.Item) :
    g.offset b j + g.width j ≤ 2 * g.X := by
  let A := univ.filter fun i => b i = b j ∧ i < j
  have h : insert j A ⊆ univ.filter fun i => b i = b j := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
  rw [← hb (b j), add_comm, offset, ← sum_insert (by simp [A] : j ∉ A)]
  exact sum_le_sum_of_subset h

private theorem offset_step {i j : g.Item} (h : b i = b j) (hij : i < j) :
    g.offset b i + g.width i ≤ g.offset b j := by
  let before := univ.filter fun k => b k = b j ∧ k < j
  have hi : i ∈ before := mem_filter.mpr ⟨mem_univ i, h, hij⟩
  have hsub : (univ.filter fun k => b k = b i ∧ k < i) ⊆ before.erase i := by
    intro k hk
    obtain ⟨hu, hb, hki⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨hki.ne, mem_filter.mpr ⟨hu, hb.trans h, hki.trans hij⟩⟩
  exact (Nat.add_le_add_right (sum_le_sum_of_subset (f := g.width) hsub) _).trans_eq
    (sum_erase_add before g.width hi)

private def lane : g.Run → Fin 3
  | .inl k => k
  | .inr (.inl (_, k)) => if k = 2 then 0 else if k = 0 ∨ k = 3 then 1 else 2
  | .inr (.inr _) => 0

private def epoch (k : Fin 3) (i : ℕ) := g.base i + (if k = 0 then 0 else g.p - i) +
    (if k = 2 then g.X else 0)

private def time : g.Run → ℕ
  | .inl _ => 0
  | .inr (.inl (q, k)) =>
    g.epoch (g.lane (g.atBin q k)) q + (if k < 2 then 0 else if k = 2 then 2 * g.X else g.X - g.E)
  | .inr (.inr j) => g.base (b j) + g.offset b j

private def period : g.Run → ℕ
  | .inl _ => 0
  | .inr (.inl (q, _)) => q.val + 1
  | .inr (.inr j) => (b j).val + 1

private def cut (k : Fin 3) (i : ℕ) := if i = 0 then 0 else g.epoch k (i - 1)

private theorem epoch_mono (k : Fin 3) : Monotone (g.epoch k) := by
  apply monotone_nat_of_le_succ
  intro i
  have := g.P_pos
  unfold epoch base
  rw [Nat.succ_mul]; split_ifs <;> omega

private theorem cut_mono (k : Fin 3) : Monotone (g.cut k) := by
  intro i j hij
  unfold cut
  split_ifs with hi hj
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact g.epoch_mono k (by omega)

private theorem time_order : g.Ordered (g.time b) := by
  have := g.X_ge
  have := g.E_lt
  have := g.p_lt
  constructor
  · intro k; rfl
  · intro q
    change g.base q + (g.p - q.val) + 0 + 0 + (g.X - g.E) ≤
      g.base q + (g.p - q.val) + g.X + 0
    omega
  · intro q
    change g.base q + (g.p - q.val) + g.X + 0 + (g.X - g.E) ≤
      g.base q + 0 + 0 + 2 * g.X
    omega
  · intro q r h
    change g.base q + 0 + 0 + 2 * g.X + g.L ≤ g.base r + (g.p - r.val) + 0 + 0
    unfold base
    rw [← h, add_mul, one_mul]
    have : g.P = 2 * g.X + g.L := rfl
    omega

variable {g b}

private theorem time_range {g : Data} {b : g.Item → g.Bin} (hp : 0 < g.p)
    (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X) (r : g.Run) :
    g.cut (g.lane r) (g.period b r) ≤ g.time b r ∧
    g.time b r + g.dur r ≤ g.cut (g.lane r) (g.period b r + 1) ∧
    g.time b r + g.dur r ≤ g.H := by
  have := g.X_ge
  have := g.E_lt
  have := g.p_lt
  have hP : g.P = 2 * g.X + g.L := rfl
  rcases r with k | ⟨q, k⟩ | j
  · have hpp : g.P ≤ g.p * g.P := Nat.le_mul_of_pos_left _ hp
    fin_cases k <;> simp [cut, epoch, base, period, time, lane, dur, rootLen, H] <;> omega
  · have hq := q.isLt
    have hqp := Nat.mul_le_mul_right g.P hq
    rw [Nat.succ_mul] at hqp
    have hmore : q.val + 1 < g.p → q.val * g.P + g.P + g.P ≤ g.p * g.P := by
      intro h; simpa only [Nat.succ_mul] using Nat.mul_le_mul_right g.P h
    have hpad : ((if q.val + 1 = g.p then 0 else g.X) = 0 ∧ q.val + 1 = g.p) ∨
        ((if q.val + 1 = g.p then 0 else g.X) = g.X ∧ q.val + 1 < g.p) := by
      split <;> omega
    fin_cases k <;>
      simp [time, atBin, lane, period, cut, epoch, base, dur, partLen, H, Nat.succ_mul] <;> omega
  · have hq := (b j).isLt
    have hqp := Nat.mul_le_mul_right g.P hq
    rw [Nat.succ_mul] at hqp
    have := g.offset_le b hb j
    simp [time, lane, period, cut, epoch, base, dur, H, Nat.succ_mul]
    omega

end Windows.Data

/-! ## Uniqueness within a lane -/

namespace Windows.Data
open Finset
variable {g : Data} {b : g.Item → g.Bin}

private theorem time_unique (hp : 0 < g.p)
    (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X)
    (r w : g.Run) (hl : g.lane r = g.lane w)
    (hr : g.time b r < g.time b w + g.dur w) (hw : g.time b w < g.time b r + g.dur r) : r = w := by
  have hid : g.period b r = g.period b w := by
    obtain ⟨h1, h2, _⟩ := time_range hp hb r
    obtain ⟨h3, h4, _⟩ := time_range hp hb w
    rw [hl] at h1 h2
    rcases lt_trichotomy (g.period b r) (g.period b w) with h | h | h
    · exact (hw.not_ge ((h2.trans (g.cut_mono (g.lane w) h)).trans h3)).elim
    · exact h
    · exact (hr.not_ge ((h4.trans (g.cut_mono (g.lane w) h)).trans h1)).elim
  have hmix (q : g.Bin) (k : Fin 5) (j : g.Item)
      (he : g.lane (g.atBin q k) = 0) (hq : q.val + 1 = (b j).val + 1)
      (h : g.time b (g.atBin q k) < g.time b (g.item j) + g.dur (g.item j)) : False := by
    have hq' : q = b j := Fin.ext (by omega)
    have hk : k = 2 := by fin_cases k <;> simp [lane, atBin] at he ⊢
    subst k q
    have := g.offset_le b hb j
    simp [time, lane, epoch, atBin, item, dur] at h
    omega
  rcases r with a | ⟨q, k⟩ | i <;> rcases w with c | ⟨r, l⟩ | j <;>
    simp only [period, Nat.succ_ne_zero, Nat.zero_ne_add_one, Nat.add_right_cancel_iff] at hid
  · exact congrArg Sum.inl hl
  · have hq : q = r := Fin.ext hid
    subst r
    fin_cases k <;> fin_cases l <;> first | rfl | (simp [lane] at hl; done) |
      (simp [time, lane, atBin, dur, partLen] at hr hw)
  · exact (hmix q k j hl (by omega) hr).elim
  · exact (hmix r l i hl.symm (by omega) hw).elim
  · have he : b i = b j := Fin.ext hid
    change g.base (b i) + g.offset b i < g.base (b j) + g.offset b j + g.width j at hr
    change g.base (b j) + g.offset b j < g.base (b i) + g.offset b i + g.width i at hw
    rw [he] at hr hw
    rcases lt_trichotomy i j with hij | hij | hij
    · have := g.offset_step b he hij; omega
    · rw [hij]
    · have := g.offset_step b he.symm hij; omega

end Windows.Data

/-! ## Unit jobs and the chain relation -/

namespace Windows
open Finset

public abbrev RunCode := (ℕ × ℕ) × ℕ
public abbrev Cell := RunCode × ℕ

@[expose] public def extra (x : Cell) : ℕ :=
  (if x.1.1.1 = 0 ∨ x.2 ≠ 0 then 1 else 0) + (if x.2 + 1 = x.1.2 then 1 else 0)

@[expose] public def follows (x y : Cell) : Bool :=
  if x.2 + 1 = x.1.2 then
    x.1.1.1 == 1 && y.1.1.1 == 1 && x.1.1.2 + 1 == y.1.1.2 && y.2 == 0
  else x.1.1.1 == y.1.1.1 && x.1.1.2 == y.1.1.2 && x.2 + 1 == y.2

namespace Data
variable (g : Data)

private abbrev Job := Σ i : g.Run, Fin (g.dur i)

public def stamp : g.Run → ℕ × ℕ
  | .inl k => (0, k.val)
  | .inr (.inl (q, k)) => if k.val < 3 then (1, 3 * q.val + k.val) else (2, 5 * q.val + k.val)
  | .inr (.inr i) => (3, i.val)

@[expose] public def code (r : g.Run) : RunCode := (g.stamp r, g.dur r)
private def cell (x : g.Job) : Cell := (g.code x.1, x.2.val)

private theorem stamp_inj : Function.Injective g.stamp := by
  rintro (k | ⟨q, i⟩ | j) (l | ⟨r, u⟩ | v) h <;> simp only [stamp] at h <;>
    (try split_ifs at h) <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢ <;> omega

private theorem cell_inj : Function.Injective g.cell := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  simp only [cell, code, Prod.mk.injEq] at h
  have := g.stamp_inj h.1.1
  subst j
  rw [Fin.ext h.2]

private theorem follows_iff (i j : g.Run) (k : Fin (g.dur i)) (l : Fin (g.dur j)) :
    follows (g.cell ⟨i, k⟩) (g.cell ⟨j, l⟩) = true ↔
      (i = j ∧ k.val + 1 = l.val) ∨ (k.val + 1 = g.dur i ∧ l.val = 0 ∧
        (g.stamp i).1 = 1 ∧ (g.stamp j).1 = 1 ∧ (g.stamp i).2 + 1 = (g.stamp j).2) := by
  simp only [follows, cell, code]
  by_cases he : k.val + 1 = g.dur i
  · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    have hn : i = j → k.val + 1 ≠ l.val := by intro h; subst j; omega
    grind
  · simp only [he, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, false_and, or_false]
    rw [← Prod.ext_iff, g.stamp_inj.eq_iff]

private theorem single {x y z : g.Job} (h : follows (g.cell x) (g.cell y))
    (h' : follows (g.cell x) (g.cell z)) : y = z := by
  rcases x with ⟨i, k⟩; rcases y with ⟨j, l⟩; rcases z with ⟨r, m⟩
  rw [follows_iff] at h h'
  rcases h with ⟨rfl, a⟩ | ⟨a, b, c, d, e⟩ <;> rcases h' with ⟨rfl, f⟩ | ⟨f, u, v, w, y⟩
  · rw [show l = m by ext; omega]
  · omega
  · omega
  · have hr := g.stamp_inj (show g.stamp j = g.stamp r from
      Prod.ext (d.trans w.symm) (e.symm.trans y))
    subst r; rw [show l = m by ext; omega]

private theorem single' {x y z : g.Job} (h : follows (g.cell y) (g.cell x))
    (h' : follows (g.cell z) (g.cell x)) : y = z := by
  rcases x with ⟨i, k⟩; rcases y with ⟨j, l⟩; rcases z with ⟨r, m⟩
  rw [follows_iff] at h h'
  rcases h with ⟨rfl, a⟩ | ⟨a, b, c, d, e⟩ <;> rcases h' with ⟨rfl, f⟩ | ⟨f, u, v, w, y⟩
  · rw [show l = m by ext; omega]
  · omega
  · omega
  · have hr := g.stamp_inj (show g.stamp j = g.stamp r from Prod.ext (c.trans v.symm) (by omega))
    subst r; rw [show l = m by ext; omega]

variable {g}

private theorem Ordered.link {s : g.Run → ℕ} (h : g.Ordered s) {i j : g.Run}
    (hi : (g.stamp i).1 = 1) (hj : (g.stamp j).1 = 1)
    (he : (g.stamp i).2 + 1 = (g.stamp j).2) : s i + g.dur i ≤ s j := by
  rcases i with k | ⟨q, k⟩ | a <;> rcases j with l | ⟨r, l⟩ | b <;>
    simp only [stamp] at hi hj he <;> try omega
  have hk : k.val < 3 := by by_contra hn; simp [hn] at hi
  have hl : l.val < 3 := by by_contra hn; simp [hn] at hj
  simp only [hk, hl, ↓reduceIte] at he
  rcases show (k = 0 ∧ l = 1 ∧ q = r) ∨ (k = 1 ∧ l = 2 ∧ q = r) ∨
      (k = 2 ∧ l = 0 ∧ q.val + 1 = r.val) by
    simp only [Fin.ext_iff]; omega with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hqr⟩
  · exact h.first q
  · exact h.second q
  · exact h.next q r hqr

private def legal (g : Data) (b : g.Job → ℕ) := ∀ x y, follows (g.cell x) (g.cell y) → b x < b y

private def place (g : Data) (s : g.Run → ℕ) (x : g.Job) := s x.1 + x.2.val

private theorem place_legal {s : g.Run → ℕ} (ho : g.Ordered s) : g.legal (g.place s) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  rcases (g.follows_iff i j k l).mp h with ⟨rfl, h⟩ | ⟨h, _, hi, hj, he⟩
  · simp only [place]; omega
  · have := ho.link hi hj he
    simp only [place]; omega

private theorem of_legal {s : g.Run → ℕ} (h : g.legal (g.place s))
    (hr : ∀ k, s (g.root k) = 0) : g.Ordered s := by
  have link (i j : g.Run) (hi : (g.stamp i).1 = 1) (hj : (g.stamp j).1 = 1)
      (he : (g.stamp i).2 + 1 = (g.stamp j).2) : s i + g.dur i ≤ s j := by
    have hp := g.dur_pos i
    have hn := h ⟨i, ⟨g.dur i - 1, by omega⟩⟩ ⟨j, ⟨0, g.dur_pos j⟩⟩
      ((g.follows_iff _ _ _ _).mpr (Or.inr ⟨by dsimp; omega, rfl, hi, hj, he⟩))
    simp only [place] at hn; omega
  exact ⟨hr, fun q => link (g.atBin q 0) (g.atBin q 1) rfl rfl rfl,
    fun q => link (g.atBin q 1) (g.atBin q 2) rfl rfl rfl,
    fun q r he => link (g.atBin q 2) (g.atBin r 0) rfl rfl (by simp [atBin, stamp]; omega)⟩

end Data
end Windows

/-! ## Completion cost of one run -/

namespace Windows.Data
open Finset
variable {g : Data} {b : g.Job → ℕ}

private def start (g : Data) (b : g.Job → ℕ) (r : g.Run) := b ⟨r, ⟨0, g.dur_pos r⟩⟩
private def finish (g : Data) (b : g.Job → ℕ) (r : g.Run) :=
  b ⟨r, ⟨g.dur r - 1, Nat.sub_lt (g.dur_pos r) Nat.one_pos⟩⟩

private def cost (g : Data) (b : g.Job → ℕ) (i : g.Run) :=
  ∑ k : Fin (g.dur i), extra (g.cell ⟨i, k⟩) * (3 * b ⟨i, k⟩ + 3)

private def raw (g : Data) (b : g.Job → ℕ) (i : g.Run) :=
  ∑ k : Fin (g.dur i), (3 * b ⟨i, k⟩ + 3)

private def fee (g : Data) (i : g.Run) := if (g.stamp i).1 = 0 then g.dur i else g.dur i - 1

private theorem cost_identity (g : Data) (b : g.Job → ℕ) (i : g.Run) :
    g.cost b i + (if (g.stamp i).1 = 0 then 0 else 3 * g.start b i + 3) =
      g.raw b i + (3 * g.finish b i + 3) := by
  let a : Fin (g.dur i) := ⟨0, g.dur_pos i⟩
  let z : Fin (g.dur i) := ⟨g.dur i - 1, Nat.sub_lt (g.dur_pos i) Nat.one_pos⟩
  let f (k : Fin (g.dur i)) := 3 * b ⟨i, k⟩ + 3
  let sub (k : Fin (g.dur i)) := if k = a then (if (g.stamp i).1 = 0 then 0 else f k) else 0
  have h : ∀ k : Fin (g.dur i), extra (g.cell ⟨i, k⟩) * f k + sub k =
      f k + (if k = z then f k else 0) := by
    intro k
    have ha : k = a ↔ k.val = 0 := Fin.ext_iff
    have hz : k = z ↔ k.val + 1 = g.dur i := by rw [Fin.ext_iff]; dsimp [z]; omega
    simp only [extra, cell, code, sub, ha, hz, add_mul]
    grind
  have hsum := sum_congr (s₁ := univ) rfl fun k (_ : k ∈ univ) => h k
  unfold sub at hsum
  rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq'] at hsum
  exact hsum

private theorem legal.span (h : g.legal b) (i : g.Run) (k l : Fin (g.dur i)) (hk : k ≤ l) :
    b ⟨i, k⟩ + l.val ≤ b ⟨i, l⟩ + k.val := by
  suffices ∀ n (hn : k.val + n < g.dur i), b ⟨i, k⟩ + n ≤ b ⟨i, ⟨k.val + n, hn⟩⟩ by
    have e : k.val + (l.val - k.val) = l.val := by omega
    have := this (l.val - k.val) (by omega)
    rw [show (⟨k.val + (l.val - k.val), _⟩ : Fin (g.dur i)) = l from Fin.ext e] at this
    omega
  intro n
  induction n with
  | zero => intro; simp
  | succ n ih =>
    intro hn
    have ha : k.val + n < g.dur i := by omega
    have hh := h ⟨i, ⟨k.val + n, ha⟩⟩ ⟨i, ⟨k.val + n.succ, hn⟩⟩
      ((g.follows_iff _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    exact (Nat.succ_le_succ (ih ha)).trans hh

private theorem cost_bound (h : g.legal b) (i : g.Run) :
    g.raw b i + 3 * g.fee i ≤ g.cost b i ∧
    (g.raw b i + 3 * g.fee i = g.cost b i ↔
      (∀ k : Fin (g.dur i), b ⟨i, k⟩ = g.start b i + k.val) ∧
      ((g.stamp i).1 = 0 → g.start b i = 0)) := by
  let a : Fin (g.dur i) := ⟨0, g.dur_pos i⟩
  let z : Fin (g.dur i) := ⟨g.dur i - 1, Nat.sub_lt (g.dur_pos i) Nat.one_pos⟩
  have hi := g.dur_pos i
  have ha (k : Fin (g.dur i)) : g.start b i + k.val ≤ b ⟨i, k⟩ := by
    simpa only [start, a, add_zero] using h.span i a k (Nat.zero_le k.val)
  have hz (k : Fin (g.dur i)) : b ⟨i, k⟩ + (g.dur i - 1) ≤ g.finish b i + k.val :=
    h.span i k z (show k.val ≤ g.dur i - 1 by omega)
  have he : g.start b i + (g.dur i - 1) ≤ g.finish b i := ha z
  have hid := g.cost_identity b i
  unfold fee
  constructor
  · split_ifs at hid ⊢ <;> omega
  constructor
  · intro heq
    constructor
    · intro k
      have := ha k; have := hz k
      split_ifs at hid heq <;> omega
    · intro hi
      simp only [hi, ↓reduceIte] at heq hid
      omega
  · rintro ⟨hk, hr⟩
    have hs : g.finish b i = g.start b i + (g.dur i - 1) := hk z
    by_cases hv : (g.stamp i).1 = 0
    · have := hr hv; simp only [hv, ↓reduceIte] at hid ⊢; omega
    · simp only [hv, ↓reduceIte] at hid ⊢; omega

private theorem fee_eq (g : Data) : ∑ i, g.fee i = (∑ i, g.dur i) - (5 * g.p + g.xs.length) := by
  have h (i : g.Run) : g.fee i + (if (g.stamp i).1 = 0 then 0 else 1) = g.dur i := by
    have := g.dur_pos i; unfold fee; split <;> omega
  have ht := sum_congr (s₁ := univ) rfl fun i (_ : i ∈ univ) => h i
  rw [sum_add_distrib] at ht
  have hm : ∑ i, (if (g.stamp i).1 = 0 then 0 else 1 : ℕ) = 5 * g.p + g.xs.length := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_five, stamp, Bin, Item, Nat.mul_comm]
  rw [hm] at ht
  rw [← ht, Nat.add_sub_cancel]

private theorem cost_iff (h : g.legal b) :
    (∑ x, extra (g.cell x) * (3 * b x + 3)) ≤
      (∑ x, (3 * b x + 3)) + 3 * ((∑ i, g.dur i) - (5 * g.p + g.xs.length)) ↔
    ∃ s, g.Ordered s ∧ b = g.place s := by
  rw [← fee_eq, Fintype.sum_sigma, Fintype.sum_sigma, mul_sum, ← sum_add_distrib]
  have hle (i : g.Run) (_ : i ∈ univ) := (cost_bound h i).1
  change (∑ i, g.cost b i) ≤ (∑ i, (g.raw b i + 3 * g.fee i)) ↔ _
  rw [(sum_le_sum hle).ge_iff_eq, sum_eq_sum_iff_of_le hle]
  constructor
  · intro heq
    have hp i := (cost_bound h i).2.mp (heq i (mem_univ i))
    have hb : b = g.place (g.start b) := by funext ⟨i, k⟩; exact (hp i).1 k
    exact ⟨_, of_legal (hb ▸ h) (fun k => (hp (g.root k)).2 rfl), hb⟩
  · rintro ⟨s, ho, rfl⟩ i _
    apply (cost_bound h i).2.mpr
    constructor
    · intro k; simp [start, place]
    · intro hi
      rcases i with k | ⟨q, k⟩ | j
      · simpa [start, place, root] using ho.roots k
      · simp [stamp] at hi; split at hi <;> simp at hi
      · simp [stamp] at hi

end Windows.Data

/-! ## The occupancy of the three lanes -/

namespace Windows.Data
open Finset
variable {g : Data}

private theorem total_card (g : Data) : Fintype.card g.Job = ∑ i, g.dur i := by
  simp [Job, Fintype.card_sigma]

private theorem full_of_place {s : g.Run → ℕ} {l : g.Job → Fin 3}
    (ht : (∑ i, g.dur i) = 3 * g.H) (hlt : ∀ x, g.place s x < g.H)
    (hinj : Function.Injective fun x => (g.place s x, l x)) : Full s g.dur g.H := by
  have hbd (i) : s i + g.dur i ≤ g.H := by
    have := g.dur_pos i
    have h := hlt ⟨i, ⟨g.dur i - 1, by omega⟩⟩
    simp only [place] at h; omega
  let f (x : g.Job) : Fin g.H × Fin 3 := (⟨g.place s x, hlt x⟩, l x)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, total_card, ht]
    refine ⟨fun x y h => hinj ?_, by simp [Nat.mul_comm]⟩
    simpa only [f, Prod.mk.injEq, Fin.mk.injEq] using h
  refine ⟨g.dur_pos, hbd, fun t ht' => ?_⟩
  let inv := (Equiv.ofBijective _ hf).symm
  let jk (k : Fin 3) := inv (⟨t, ht'⟩, k)
  have hslot (k : Fin 3) : s (jk k).1 + (jk k).2.val = t ∧ l (jk k) = k := by
    have he : f (jk k) = (⟨t, ht'⟩, k) := (Equiv.ofBijective _ hf).apply_symm_apply _
    simpa only [f, place, Prod.mk.injEq, Fin.mk.injEq] using he
  refine Eq.trans (Eq.symm ?_) (card_fin 3)
  apply card_bij (fun k _ => (jk k).1)
  · intro k _
    have := (hslot k).1
    have := (jk k).2.isLt
    simp only [busy, mem_filter, mem_univ, true_and]; omega
  · intro k _ m _ he
    have hh : jk k = jk m := by
      have h1 := (hslot k).1; have h2 := (hslot m).1
      have hs := congrArg s he
      apply g.cell_inj
      exact Prod.ext (congrArg g.code he) (show (jk k).2.val = (jk m).2.val by omega)
    rw [← (hslot k).2, ← (hslot m).2, hh]
  · intro i hi
    simp only [busy, mem_filter, mem_univ, true_and] at hi
    let x : g.Job := ⟨i, ⟨t - s i, by omega⟩⟩
    refine ⟨l x, mem_univ _, ?_⟩
    have h : x = jk (l x) := by
      apply hinj
      rw [Prod.mk.injEq, (hslot _).2]
      refine ⟨?_, rfl⟩
      exact (Nat.add_sub_of_le hi.1).trans (hslot _).1.symm
    rw [← h]

private theorem placed {b : g.Item → g.Bin} (hp : 0 < g.p)
    (hb : ∀ q, ∑ i ∈ univ with b i = q, g.width i = 2 * g.X) :
    (∀ x, g.place (g.time b) x < g.H) ∧
    Function.Injective (fun x => (g.place (g.time b) x, g.lane x.1)) := by
  constructor
  · rintro ⟨i, k⟩
    have h := (time_range hp hb i).2.2
    simp only [place]; omega
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [place, Prod.mk.injEq] at h
    have he := time_unique hp hb i j h.2 (by omega) (by omega)
    subst j
    rw [show k = l by ext; omega]

end Windows.Data

/-! ## Listing the jobs and the arcs -/

namespace Windows
open Finset

private theorem indexed {α β : Type} [Fintype α] (l : List β) (f : α → β)
    (hinj : Function.Injective f) (hcard : l.length = Fintype.card α)
    (hmem : ∀ x, f x ∈ l) : ∃ e : α ≃ Fin l.length, ∀ i, l.get (e i) = f i := by
  choose u hu using fun i => List.get_of_mem (hmem i)
  have h : Function.Bijective u := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
    exact ⟨fun i j hij => hinj (by rw [← hu i, ← hu j, hij]), hcard.symm⟩
  exact ⟨Equiv.ofBijective u h, hu⟩

private theorem zip_mem {α : Type} (xs : List α) (i : Fin xs.length) :
    (xs.get i, i.val) ∈ xs.zipIdx := by
  have hi : i.val < xs.zipIdx.length := by simp
  simpa [List.get_eq_getElem] using List.getElem_mem hi

private theorem zip_get {α : Type} {xs : List α} {x : α} {n : ℕ} (h : (x, n) ∈ xs.zipIdx) :
    ∃ i : Fin xs.length, n = i.val ∧ x = xs.get i := by
  obtain ⟨_, h1, h2⟩ := List.mem_zipIdx h
  exact ⟨⟨n, by omega⟩, rfl, by simpa using h2⟩

@[expose] public def expand (runs : List RunCode) : List Cell :=
  runs.flatMap fun r => (List.range r.2).map fun k => (r, k)

@[expose] public def edges (xs : List Cell) : List (ℕ × ℕ) :=
  ((xs.zipIdx ×ˢ xs.zipIdx).filter fun t => follows t.1.1 t.2.1).map fun t => (t.1.2, t.2.2)

private theorem edges_nodup (xs : List Cell) : (edges xs).Nodup := by
  have hz : xs.zipIdx.Nodup := List.Nodup.of_map Prod.snd (by
    rw [List.zipIdx_map_snd, ← List.range_eq_range']; exact List.nodup_range)
  refine List.Nodup.map_on ?_ ((hz.product hz).filter _)
  rintro ⟨⟨x, i⟩, ⟨y, j⟩⟩ h ⟨⟨z, k⟩, ⟨w, m⟩⟩ h' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hx, hy⟩ := List.mem_product.mp (List.mem_filter.mp h).1
  obtain ⟨hz, hw⟩ := List.mem_product.mp (List.mem_filter.mp h').1
  rw [(List.mem_zipIdx hx).2.2, (List.mem_zipIdx hy).2.2,
    (List.mem_zipIdx hz).2.2, (List.mem_zipIdx hw).2.2]

private theorem edge_iff (xs : List Cell) (a b : ℕ) : (a, b) ∈ edges xs ↔
    ∃ i j : Fin xs.length, a = i.val ∧ b = j.val ∧ follows (xs.get i) (xs.get j) := by
  constructor
  · intro h
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, h, he⟩ := List.mem_map.mp h
    obtain ⟨hmem, hf⟩ := List.mem_filter.mp h
    obtain ⟨hx, hy⟩ := List.mem_product.mp hmem
    obtain ⟨u, rfl, rfl⟩ := zip_get hx
    obtain ⟨v, rfl, rfl⟩ := zip_get hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨u, v, rfl, rfl, hf⟩
  · rintro ⟨i, j, rfl, rfl, h⟩
    exact List.mem_map.mpr ⟨((xs.get i, i.val), (xs.get j, j.val)),
      List.mem_filter.mpr ⟨List.mem_product.mpr ⟨zip_mem xs i, zip_mem xs j⟩, h⟩, rfl⟩

namespace Data
variable (g : Data)

@[expose] public def runs : List RunCode :=
  ((List.range 3).map fun k => ((0, k), g.rootLen k)) ++
  ((List.range g.p).flatMap fun q => (List.range 5).map fun k =>
    ((if k < 3 then (1, 3 * q + k) else (2, 5 * q + k)), g.partLen q k)) ++
  (g.xs.zipIdx.map fun a => ((3, a.2), 2 * (a.1 + (g.B + 1)) * g.L))

public theorem runs_index : ∃ e : g.Run ≃ Fin g.runs.length, ∀ i, g.runs.get (e i) = g.code i := by
  apply indexed _ _ (fun i j h => g.stamp_inj (congrArg Prod.fst h))
  · simp [runs, Run, Bin, Item, List.length_flatMap, List.map_const', List.sum_replicate]
  rintro (k | ⟨q, k⟩ | j)
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩))))
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨q.val, List.mem_range.mpr q.isLt,
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩⟩))))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, zip_mem g.xs j, rfl⟩))

@[expose] public def cells := expand g.runs

private theorem cells_len : g.cells.length = ∑ i, g.dur i := by
  obtain ⟨e, he⟩ := g.runs_index
  simp only [cells, expand, List.length_flatMap, List.length_map, List.length_range]
  have h : (g.runs.map Prod.snd) = List.ofFn (fun i => (g.runs.get i).2) := by
    change g.runs.map Prod.snd = List.ofFn (Prod.snd ∘ g.runs.get)
    rw [← List.map_ofFn, List.ofFn_get]
  rw [h, List.sum_ofFn]
  exact (Fintype.sum_equiv e g.dur (fun i => (g.runs.get i).2) (by intro i; rw [he]; rfl)).symm

private theorem cells_index : ∃ e : g.Job ≃ Fin g.cells.length,
    ∀ i, g.cells.get (e i) = g.cell i := by
  obtain ⟨u, hu⟩ := g.runs_index
  apply indexed _ _ g.cell_inj (g.cells_len.trans g.total_card.symm)
  rintro ⟨i, k⟩
  exact List.mem_flatMap.mpr ⟨g.code i, List.mem_iff_get.mpr ⟨_, hu i⟩,
    List.mem_map.mpr ⟨_, List.mem_range.mpr k.isLt, rfl⟩⟩

end Data
end Windows

/-! ## The encoded weights and chains -/

namespace Windows
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance)
open F3UnitChainsLateJobs (ChainsWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)
open Finset

@[expose] public def minimum (h : ℕ) := 3 * h * (3 * h + 3)/2

namespace Data
variable (g : Data)

@[expose] public def budget := minimum g.H + 3 * (3 * g.H - (5 * g.p + g.xs.length))
@[expose] public def W := g.budget + 1
private def weights := g.cells.map fun x => g.W + extra x
private def shop : F3UnitChainsWeightedCompletionInstance :=
  (g.weights, edges g.cells, g.W * minimum g.H + g.budget)

private structure Labels (e : g.Job ≃ Fin g.weights.length) : Prop where
  weight : ∀ x, g.weights.get (e x) = g.W + extra (g.cell x)
  arc : ∀ i j, (i, j) ∈ edges g.cells ↔
    ∃ x y, i = (e x).val ∧ j = (e y).val ∧ follows (g.cell x) (g.cell y)

private theorem labels : ∃ e, g.Labels e := by
  obtain ⟨u, hu⟩ := g.cells_index
  let e := u.trans (finCongr (show g.cells.length = g.weights.length by simp [weights]))
  refine ⟨e, fun x => ?_, fun i j => ?_⟩
  · simp only [weights, List.get_eq_getElem, List.getElem_map]
    exact congrArg (fun c => g.W + extra c) (hu x)
  · rw [edge_iff]
    constructor
    · rintro ⟨a, b, rfl, rfl, h⟩
      obtain ⟨x, rfl⟩ := u.surjective a
      obtain ⟨y, rfl⟩ := u.surjective b
      exact ⟨x, y, rfl, rfl, by rwa [hu, hu] at h⟩
    · rintro ⟨x, y, rfl, rfl, h⟩
      exact ⟨u x, u y, rfl, rfl, by rwa [hu, hu]⟩

variable {g} {e : g.Job ≃ Fin g.weights.length}

private theorem Labels.prec (he : g.Labels e) (x y : g.Job) :
    Prec (edges g.cells) (e x) (e y) ↔ follows (g.cell x) (g.cell y) := by
  change ((e x).val, (e y).val) ∈ _ ↔ _
  rw [he.arc]
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]
  simp

private theorem Labels.chains (he : g.Labels e) {b : g.Job → ℕ} (h : g.legal b) :
    ChainsWellFormed g.weights.length (edges g.cells) := by
  let t (i : ℕ) := if hi : i < g.weights.length then b (e.symm ⟨i, hi⟩) else 0
  have te (i : g.Job) : t (e i).val = b i := by simp [t]
  have tinc {i j : ℕ} (hij : (i, j) ∈ edges g.cells) : t i < t j := by
    obtain ⟨x, y, rfl, rfl, ha⟩ := (he.arc _ _).mp hij
    rw [te, te]; exact h x y ha
  refine ⟨edges_nodup _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨x, y, rfl, rfl, _⟩ := (he.arc _ _).mp hij
    exact ⟨(e x).isLt, (e y).isLt⟩
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl hi
    obtain ⟨x, y, rfl, rfl, ha⟩ := (he.arc _ _).mp hij
    obtain ⟨z, w, rfl, rfl, hb⟩ := (he.arc _ _).mp hkl
    have hx : x = z := e.injective (Fin.ext hi)
    subst z; rw [g.single ha hb]
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl hi
    obtain ⟨x, y, rfl, rfl, ha⟩ := (he.arc _ _).mp hij
    obtain ⟨z, w, rfl, rfl, hb⟩ := (he.arc _ _).mp hkl
    have hx : y = w := e.injective (Fin.ext hi)
    subst w; rw [g.single' ha hb]
  · have htc : ∀ i j, Relation.TransGen (fun a b => (a, b) ∈ edges g.cells) i j → t i < t j := by
      intro i j hh
      induction hh with
      | single h => exact tinc h
      | tail _ h ih => exact ih.trans (tinc h)
    exact fun i hh => (lt_irrefl _ (htc i i hh))

end Data
end Windows

/-! ## Feasibility of the open shop -/

namespace Windows
open Finset Tight
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

public theorem heavy {n H : ℕ} (hn : n = 3 * H) {A : List (ℕ × ℕ)} (u v : Fin n → ℕ) {W K : ℕ}
    (hu : ∀ j, u j = W + v j) (hW : K < W) :
    (∃ σ : Fin 3 → Fin n → ℕ, IsUnitOpenShopSchedule 3 n A σ ∧
      ∑ j, u j * completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤ W * minimum H + K) ↔
    ∃ (b : Fin n → ℕ) (l : Fin n → Fin 3), (∀ j, b j < H) ∧
      Function.Injective (fun j => (b j, l j)) ∧ (∀ i j, Prec A i j → b i < b j) ∧
      ∑ j, v j * (3 * b j + 3) ≤ K := by
  subst hn
  simp_rw [hu]
  exact heavy_iff v hW

public theorem tightSum {n H : ℕ} (hn : n = 3 * H) {b : Fin n → ℕ} {l : Fin n → Fin 3}
    (hb : ∀ j, b j < H) (hi : Function.Injective fun j => (b j, l j)) :
    ∑ j, (3 * b j + 3) = minimum H := by
  subst hn
  have := sum_blocks hb hi
  unfold minimum; omega

namespace Data
variable {g : Data} {e : g.Job ≃ Fin g.weights.length}

private theorem cost_of_labels (e : g.Job ≃ Fin g.weights.length) (ht : (∑ i, g.dur i) = 3 * g.H)
    (hn : g.weights.length = 3 * g.H) (b : Fin g.weights.length → ℕ)
    (l : Fin g.weights.length → Fin 3)
    (hlt : ∀ i, b i < g.H) (hi : Function.Injective fun i => (b i, l i)) (hl : g.legal (b ∘ e)) :
    (∑ i, extra (g.cell (e.symm i)) * (3 * b i + 3)) ≤ g.budget ↔
      ∃ s, g.Ordered s ∧ b ∘ e = g.place s := by
  rw [← cost_iff hl, ht]
  have h1 : (∑ i, extra (g.cell (e.symm i)) * (3 * b i + 3)) =
      ∑ x, extra (g.cell x) * (3 * (b ∘ e) x + 3) := by
    symm
    apply Fintype.sum_equiv e
    intro x; simp
  have h2 : (∑ x, (3 * (b ∘ e) x + 3)) = minimum g.H := by
    rw [← tightSum hn hlt hi]
    apply Fintype.sum_equiv e
    intro x; rfl
  rw [h1, h2]; rfl

private theorem shop_iff (hp : 0 < g.p) (ht : (∑ i, g.dur i) = 3 * g.H) :
    (WellFormed g.shop ∧ O3UnitChainsWeightedCompletionFeasible g.shop) ↔ g.Packed := by
  obtain ⟨e, he⟩ := g.labels
  have hn : g.weights.length = 3 * g.H := by rw [weights, List.length_map, cells_len, ht]
  have hw (i : Fin g.weights.length) : g.weights.get i = g.W + extra (g.cell (e.symm i)) := by
    simpa using he.weight (e.symm i)
  have hheavy := heavy hn (A := edges g.cells) g.weights.get _ (W := g.W) (K := g.budget) hw
    (Nat.lt_succ_self _)
  change (WellFormed g.shop ∧ (∃ σ : Fin 3 → Fin g.weights.length → ℕ,
    IsUnitOpenShopSchedule 3 g.weights.length (edges g.cells) σ ∧
    ∑ j, g.weights.get j * completionTime (fun _ _ => 1) (fun j k => σ k j) j ≤
      g.W * minimum g.H + g.budget)) ↔ _
  rw [hheavy]
  constructor
  · rintro ⟨_, b, l, hlt, hi, hprec, hcost⟩
    have hl : g.legal (b ∘ e) := fun x y h => hprec _ _ ((he.prec _ _).mpr h)
    obtain ⟨s, ho, hs⟩ := (cost_of_labels e ht hn b l hlt hi hl).mp hcost
    apply g.backward hp _ ho ht
    apply full_of_place (l := l ∘ e) ht
    · rw [← hs]; exact fun x => hlt (e x)
    · rw [← hs]; exact hi.comp e.injective
  · rintro ⟨a, ha⟩
    have hs := g.time_order a
    have hl := place_legal hs
    obtain ⟨hlt, hi⟩ := placed hp ha
    let b := g.place (g.time a) ∘ e.symm
    let l (i : Fin g.weights.length) := g.lane (e.symm i).1
    have hb : b ∘ e = g.place (g.time a) := by ext; simp [b]
    have hlt' (i) : b i < g.H := hlt (e.symm i)
    have hi' : Function.Injective (fun i => (b i, l i)) := hi.comp e.symm.injective
    refine ⟨he.chains hl, b, l, hlt', hi', ?_, ?_⟩
    · intro i j
      obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      rw [he.prec]; intro hx
      simpa [b] using hl x y hx
    · exact (cost_of_labels e ht hn b l hlt' hi' (hb.symm ▸ hl)).mpr ⟨_, hs, hb⟩

end Data
end Windows

/-! ## The three-partition assignment -/

namespace Windows
open ThreePartition (ThreePartitionFeasible ThreePartitionInstance)
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open Finset

namespace Data
variable (g : Data)

private def Triples := ∃ b : g.Item → g.Bin, ∀ q,
    (univ.filter fun i => b i = q).card = 3 ∧
    ∑ i ∈ univ with b i = q, g.xs.get i = g.B

private theorem packed_iff (hn : g.xs.length = 3 * g.p) : g.Packed ↔ g.Triples := by
  have hw (A : Finset g.Item) : (∑ i ∈ A, g.width i) = 2 * g.X ↔
      (∑ i ∈ A, g.xs.get i) + A.card * (g.B + 1) = g.D := by
    simp only [width, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, X]
    rw [← mul_assoc 2 g.D g.L, Nat.mul_left_inj g.L_pos.ne', Nat.mul_right_inj (by decide : 2 ≠ 0)]
    simp only [mul_add]
  constructor
  · rintro ⟨b, hb⟩
    have ht q := (hw _).mp (hb q)
    have hle (q : g.Bin) (_ : q ∈ univ) : (univ.filter fun i => b i = q).card ≤ 3 := by
      have h := ht q
      unfold D at h
      by_contra! hgt
      have := Nat.mul_le_mul_right (g.B + 1) (show 4 ≤ (univ.filter fun i => b i = q).card from hgt)
      omega
    have he := (sum_eq_sum_iff_of_le hle).mp (by
      rw [sum_card_fiberwise_eq_card_filter]; simp [Bin, Item, hn, Nat.mul_comm])
    refine ⟨b, fun q => ⟨he q (mem_univ q), ?_⟩⟩
    have h := ht q
    rw [D, he q (mem_univ q)] at h
    omega
  · rintro ⟨b, hb⟩
    refine ⟨b, fun q => (hw _).mpr ?_⟩
    rw [(hb q).1, (hb q).2, D, add_comm]

private theorem assign_eq (b : g.Item → g.Bin) (ys : List ℕ)
    (hy : ∀ i : g.Item, ys.getD i.val 0 = (b i).val) (q : g.Bin) :
    ((List.range g.xs.length).filter (fun j => ys.getD j 0 == q.val)).length =
      (univ.filter fun i => b i = q).card ∧
    (∑ j ∈ range g.xs.length, if ys.getD j 0 = q.val then g.xs.getD j 0 else 0) =
      ∑ i ∈ univ with b i = q, g.xs.get i := by
  constructor
  · rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      List.toFinset_filter, List.toFinset_range, card_filter, card_filter, sum_range]
    exact sum_congr rfl fun i _ => by simp only [hy, beq_iff_eq, Fin.val_inj]
  · rw [sum_range, sum_filter]
    exact sum_congr rfl fun i _ => by simp only [hy, List.getD_eq_get, Fin.val_inj]

private theorem triples_iff (hp : g.p = g.xs.length / 3) :
    g.Triples ↔ ThreePartitionFeasible (g.xs, g.B) := by
  unfold ThreePartitionFeasible
  simp only [← hp]
  constructor
  · rintro ⟨b, hb⟩
    let ys := List.ofFn fun i => (b i).val
    have hy (i : g.Item) : ys.getD i.val 0 = (b i).val := by
      rw [List.getD_eq_getElem _ _ (by simp [ys]), List.getElem_ofFn]
    refine ⟨ys, by simp [ys], fun i hi => ?_, fun q hq => ?_⟩
    · exact (hy ⟨i, hi⟩).trans_lt (b ⟨i, hi⟩).isLt
    · obtain ⟨h1, h2⟩ := g.assign_eq b ys hy ⟨q, hq⟩
      exact ⟨h1.trans (hb ⟨q, hq⟩).1, h2.trans (hb ⟨q, hq⟩).2⟩
  · rintro ⟨ys, _, hy, hq⟩
    let b : g.Item → g.Bin := fun i => ⟨ys.getD i.val 0, hy _ i.isLt⟩
    refine ⟨b, fun q => ?_⟩
    obtain ⟨h1, h2⟩ := g.assign_eq b ys (fun _ => rfl) q
    exact ⟨h1.symm.trans (hq _ q.isLt).1, h2.symm.trans (hq _ q.isLt).2⟩

end Data

@[expose] public def data (i : ThreePartitionInstance) : Data := ⟨i.1, i.2, i.1.length/3⟩

@[expose] public def yes : F3UnitChainsWeightedCompletionInstance := ([], [], 0)
@[expose] public def no : F3UnitChainsWeightedCompletionInstance := ([], [(0, 0)], 0)

private theorem yes_ok : o3UnitChainsWeightedCompletionDec (bitEncode yes) = true := by
  simp only [o3UnitChainsWeightedCompletionDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  simp only [yes, F3UnitChainsWeightedCompletion.WellFormed, F3UnitChainsLateJobs.ChainsWellFormed,
    O3UnitChainsWeightedCompletion.O3UnitChainsWeightedCompletionFeasible, List.length_nil]
  refine ⟨⟨by simp, by simp, by simp, by simp, fun i h => ?_⟩, fun _ _ => 0,
    ⟨fun _ j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, by simp⟩
  cases h with
  | single h => simp at h
  | tail _ h => simp at h

private theorem no_bad : o3UnitChainsWeightedCompletionDec (bitEncode no) ≠ true := by
  simp [o3UnitChainsWeightedCompletionDec, no, F3UnitChainsWeightedCompletion.WellFormed,
    F3UnitChainsLateJobs.ChainsWellFormed]

@[expose]
public def chooseShop (g : Data) (xs : List Cell) : F3UnitChainsWeightedCompletionInstance :=
  if g.xs.length = 3 * g.p then
    if g.p = 0 then yes else
    if xs.length = 3 * g.H then
      (xs.map fun x => g.W + extra x, edges xs, g.W * minimum g.H + g.budget)
    else no
  else no

public theorem correct (i : ThreePartitionInstance) :
    o3UnitChainsWeightedCompletionDec (bitEncode (chooseShop (data i) (data i).cells)) = true ↔
    ThreePartition.WellFormed i ∧ ThreePartitionFeasible i := by
  let g := data i
  have hp : g.p = g.xs.length/3 := rfl
  have hw : ThreePartition.WellFormed i ↔ g.xs.length = 3 * g.p := by
    change g.xs.length % 3 = 0 ↔ _; omega
  change o3UnitChainsWeightedCompletionDec (bitEncode (chooseShop g g.cells)) = true ↔
    ThreePartition.WellFormed i ∧ ThreePartitionFeasible (g.xs, g.B)
  rw [hw, ← g.triples_iff hp]
  unfold chooseShop
  by_cases hn : g.xs.length = 3 * g.p
  · rw [ite_eq_left hn, and_iff_right hn, ← g.packed_iff hn]
    by_cases hz : g.p = 0
    · rw [ite_eq_left hz, yes_ok]
      have hem : g.xs.length = 0 := by omega
      exact iff_of_true rfl ⟨fun j => False.elim (by have := j.isLt; omega),
        fun q => False.elim (by have := q.isLt; omega)⟩
    rw [ite_eq_right hz, g.cells_len]
    by_cases ht : (∑ r, g.dur r) = 3 * g.H
    · rw [ite_eq_left ht]
      change o3UnitChainsWeightedCompletionDec (bitEncode g.shop) = true ↔ _
      simp only [o3UnitChainsWeightedCompletionDec,
        MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
        decide_eq_true_eq]
      exact Data.shop_iff (by omega) ht
    · rw [ite_eq_right ht]
      exact iff_of_false no_bad (fun h => ht ((g.total_iff (by omega)).mpr h.total))
  · rw [ite_eq_right hn]; exact iff_of_false no_bad (fun h => hn h.1)

end Windows

end Internal
end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
