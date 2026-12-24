/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.UniformSparsestCutSatDecPolyManyOneRedUniformSparsestCut
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to SIMPLE MAX CUT for claw-free graphs

Use the balanced cuts in the reduction to UNIFORM SPARSEST CUT, where the budget `j` is
less than the order `n`. Make two cliques of size `m = n * n`, each with `n` rows of `n`
vertices. Across the cliques omit every pair in the same column, and one pair in the first
rows for each input edge. The target is `m * m - j`.

A cut reaching the target misses fewer than `n` crossing pairs. In each clique some row
meets none of them, forcing each column to lie entirely on one side of the cut. Imbalance
then costs at least `n * n` pairs. For balanced columns the missing crossing pairs count
exactly the crossing edges of the input. The construction and proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree

open BitstringEncoding Cslib.Complexity.Karp
open MaxCut (MaxCutInstance MaxCutFeasible)

private abbrev Edge := ℕ × ℕ
private abbrev Edges := List Edge
private abbrev Paint := ℕ → Bool

private def allPairs (r : ℕ) : Edges :=
  ((List.range r) ×ˢ (List.range r)).filter fun e => decide (e.1 < e.2)

private def missing (n : ℕ) (es : Edges) (e : Edge) : Bool :=
  decide (e.1 < n * n ∧ n * n ≤ e.2 ∧ (e.1 % n = e.2 % n ∨ (e.1, e.2 - n * n) ∈ es))

private def edges (n : ℕ) (es : Edges) :=
  (allPairs (n * n + n * n)).filter fun e => !missing n es e

private def target (n : ℕ) (es : Edges) (j : ℕ) : MaxCutInstance :=
  (n * n + n * n, edges n es, n * n * (n * n) - j)

private theorem nodup (r : ℕ) : (allPairs r).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

private theorem mem_allPairs {r x y : ℕ} : (x, y) ∈ allPairs r ↔ x < y ∧ y < r := by
  simp only [allPairs, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  omega

variable {n j : ℕ} {es : Edges} {f g : Paint}

private theorem good (hj : j < n) (es : Edges) : WellFormed (target n es j) := by
  have bounds (x y : ℕ) (h : (x, y) ∈ edges n es) : x < y ∧ y < n * n + n * n :=
    mem_allPairs.mp (List.mem_filter.mp h).1
  refine ⟨⟨(nodup _).filter _, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩ he
    obtain ⟨h, hy⟩ := bounds x y he
    exact ⟨h.trans hy, hy, h.ne, fun hr => h.not_gt (bounds y x hr).1⟩
  · have apart (x y : Fin (n * n + n * n)) (hne : x ≠ y)
        (ha : ¬(edgeGraph _ (edges n es)).Adj x y) :
        (x.val < n * n ∧ n * n ≤ y.val) ∨ (y.val < n * n ∧ n * n ≤ x.val) := by
      by_contra h
      apply ha
      refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, ?_⟩
      simp only [edges, List.mem_filter, mem_allPairs, Bool.not_eq_true', missing,
        decide_eq_false_iff_not]
      omega
    rintro ⟨_, a, b, c, _, _, _, hab, hac, hbc, _, _, _, nab, nac, nbc⟩
    have := apart a b hab nab
    have := apart a c hac nac
    have := apart b c hbc nbc
    omega
  · have hn : 0 < n := by omega
    have h := Nat.le_mul_of_pos_right n hn
    exact Nat.sub_pos_of_lt (hj.trans_le (h.trans (Nat.le_mul_of_pos_right _ (hn.trans_le h))))

/-! ### Counting the missing pairs of a cut -/

private def crosses (f : Paint) (e : Edge) := f e.1 != f e.2
private def marked (f : Paint) (r : ℕ) := (List.range r).countP f
private def cutPairs (r : ℕ) (f : Paint) := ((allPairs r).filter (crosses f)).toFinset
private def lost (n : ℕ) (es : Edges) (f : Paint) :=
  (cutPairs (n * n + n * n) f).filter fun e => missing n es e = true

private theorem mem_cutPairs {r x y : ℕ} :
    (x, y) ∈ cutPairs r f ↔ (x < y ∧ y < r) ∧ f x ≠ f y := by
  simp [cutPairs, mem_allPairs, crosses]

private theorem mem_lost {x y : ℕ} : (x, y) ∈ lost n es f ↔
    x < n * n ∧ n * n ≤ y ∧ y < n * n + n * n ∧
      (x % n = y % n ∨ (x, y - n * n) ∈ es) ∧ f x ≠ f y := by
  simp only [lost, Finset.mem_filter, mem_cutPairs, missing, decide_eq_true_eq]
  grind

-- Orient each crossing pair from the marked vertex to the unmarked one.
private theorem cutPairs_card (r : ℕ) (f : Paint) :
    (cutPairs r f).card = marked f r * (r - marked f r) := by
  let s := (Finset.range r).filter fun i => f i = true
  let t := (Finset.range r).filter fun i => f i ≠ true
  have hs : s.card = marked f r := by
    rw [marked, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range]
  have ht : s.card + t.card = r := by
    rw [← Finset.card_range (n := r)]
    exact Finset.card_filter_add_card_filter_not _
  rw [← hs, show r - s.card = t.card by omega, ← Finset.card_product]
  refine Finset.card_bij' (fun e _ => if f e.1 then e else e.swap)
    (fun e _ => if e.1 < e.2 then e else e.swap) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    rw [mem_cutPairs] at h
    simp only [s, t, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    split <;> simp only [Prod.swap_prod_mk] <;> grind
  · rintro ⟨x, y⟩ h
    simp only [s, t, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h
    split <;> simp only [Prod.swap_prod_mk, mem_cutPairs] <;> grind
  · rintro ⟨x, y⟩ h
    rw [mem_cutPairs] at h
    split <;> simp [h.1.1, h.1.1.not_gt]
  · rintro ⟨x, y⟩ h
    simp only [s, t, Finset.mem_product, Finset.mem_filter] at h
    split <;> simp [h.1.2, h.2.2]

private theorem score (n : ℕ) (es : Edges) (f : Paint) :
    (edges n es).countP (crosses f) + (lost n es f).card =
      marked f (n * n + n * n) * (n * n + n * n - marked f (n * n + n * n)) := by
  have h : ((edges n es).filter (crosses f)).toFinset =
      (cutPairs (n * n + n * n) f).filter fun e => ¬missing n es e = true := by
    ext e
    simp [edges, cutPairs, and_assoc]
  have hd : (edges n es).Nodup := (nodup _).filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hd.filter _),
    h, Nat.add_comm, ← cutPairs_card]
  exact Finset.card_filter_add_card_filter_not _

private theorem feasible (n : ℕ) (es : Edges) (j : ℕ) :
    MaxCutFeasible (target n es j) ↔
      ∃ f, n * n * (n * n) - j ≤ (edges n es).countP (crosses f) := by
  constructor
  · rintro ⟨S, _, cs, hs, hk, hc⟩
    let f (i : ℕ) := decide (i ∈ S)
    refine ⟨f, hk.trans ?_⟩
    have he : cs.countP (crosses f) = cs.length := by
      apply List.countP_eq_length.mpr
      intro e h
      rcases hc e h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [crosses, f, ha, hb]
    rw [← he]
    exact hs.countP_le
  · rintro ⟨f, hf⟩
    refine ⟨(Finset.range (n * n + n * n)).filter fun i => f i = true,
      fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1,
      (edges n es).filter (crosses f), List.filter_sublist, ?_, ?_⟩
    · rwa [← List.countP_eq_length_filter]
    · rintro ⟨x, y⟩ he
      obtain ⟨h, hc⟩ := List.mem_filter.mp he
      obtain ⟨hxy, hy⟩ := mem_allPairs.mp (List.mem_filter.mp h).1
      simp only [Finset.mem_filter, Finset.mem_range, hy, hxy.trans hy, true_and]
      cases hx : f x <;> cases hy' : f y <;> simp_all [crosses]

/-! ### Columns of copies -/

private def Whole (n : ℕ) (f g : Paint) := ∀ x < n * n + n * n, f x = g (x % n)

-- Fewer than `n` lost pairs leave some row untouched on each side. An untouched row in
-- the left clique determines every column in the right clique, and conversely.
private theorem whole (h : (lost n es f).card < n) : ∃ g, Whole n f g := by
  have hn : 0 < n := by omega
  have row (p : Edge → ℕ) : ∃ k < n, ∀ e ∈ lost n es f, p e ≠ k := by
    have hlt : ((lost n es f).image p).card < (Finset.range n).card := by
      rw [Finset.card_range]
      exact Finset.card_image_le.trans_lt h
    obtain ⟨k, hk, hmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k, Finset.mem_range.mp hk, fun e he heq => hmem (Finset.mem_image.mpr ⟨e, he, heq⟩)⟩
  obtain ⟨a, ha, left⟩ := row fun e => e.1 / n
  obtain ⟨b, hb, right⟩ := row fun e => (e.2 - n * n) / n
  have pos (k : ℕ) (hk : k < n) (x : ℕ) :
      k * n + x % n < n * n ∧ (k * n + x % n) / n = k := by
    have ht : k * n + x % n < (k + 1) * n := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left (Nat.mod_lt x hn) _
    exact ⟨ht.trans_le (Nat.mul_le_mul_right _ hk), Nat.div_eq_of_lt_le (by omega) ht⟩
  let g (i : ℕ) := f (a * n + i)
  have hr (y : ℕ) (hy : n * n ≤ y) (hy' : y < n * n + n * n) : f y = g (y % n) := by
    by_contra hne
    obtain ⟨hlt, heq⟩ := pos a ha y
    apply left (a * n + y % n, y) _ heq
    exact mem_lost.mpr ⟨hlt, hy, hy', Or.inl (by simp [Nat.add_mod]), Ne.symm hne⟩
  refine ⟨g, fun x hx => ?_⟩
  by_cases hx' : n * n ≤ x
  · exact hr x hx' hx
  let y := n * n + (b * n + x % n)
  obtain ⟨hlt, heq⟩ := pos b hb x
  have hm : y % n = x % n := by simp [y, Nat.add_mod]
  have hy : f y = g (x % n) := by rw [hr y (by unfold y; omega) (by unfold y; omega), hm]
  rw [← hy]
  by_contra hne
  exact right (x, y) (mem_lost.mpr ⟨by omega, by unfold y; omega, by unfold y; omega,
    Or.inl hm.symm, hne⟩) (by simpa [y] using heq)

private theorem Whole.size (hw : Whole n f g) :
    marked f (n * n + n * n) = (2 * marked g n) * n := by
  have H (k : ℕ) (hk : k ≤ n + n) : marked f (k * n) = k * marked g n := by
    induction k with
    | zero => simp [marked]
    | succ k ih =>
      rw [Nat.succ_mul, marked, List.range_add, List.countP_append, List.countP_map]
      change marked f (k * n) + _ = _
      rw [ih (by omega), Nat.succ_mul]
      congr 1
      apply List.countP_congr
      intro i hi
      have hi' := List.mem_range.mp hi
      have hle := Nat.mul_le_mul_right n hk
      rw [Nat.succ_mul, Nat.add_mul] at hle
      rw [Function.comp_apply, hw _ (by omega), Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi']
  rw [← Nat.add_mul, H _ le_rfl]
  ring

private theorem Whole.loss (hw : Whole n f g) (hn : 0 < n) (hd : es.Nodup)
    (ho : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (lost n es f).card = es.countP (crosses g) := by
  let rep (e : Edge) := (e.1, n * n + e.2)
  have hrep : Function.Injective rep := by
    rintro ⟨u, v⟩ ⟨x, y⟩ h
    simpa [rep] using h
  have hn' := Nat.le_mul_of_pos_right n hn
  have h : lost n es f = ((es.filter (crosses g)).map rep).toFinset := by
    ext ⟨x, y⟩
    rw [mem_lost, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hx, hy, hy', hm, hc⟩
      rw [hw x (by omega), hw y hy'] at hc
      have he := hm.resolve_left (fun h => hc (congrArg g h))
      obtain ⟨hu, hv⟩ := ho _ he
      change x < y - n * n at hu
      change y - n * n < n at hv
      have hmod : y % n = y - n * n := by
        rw [← Nat.sub_add_cancel hy, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hv, Nat.add_sub_cancel]
      rw [Nat.mod_eq_of_lt (hu.trans hv), hmod] at hc
      exact ⟨(x, y - n * n), List.mem_filter.mpr ⟨he, by simpa [crosses] using hc⟩,
        by simp [rep, Nat.add_sub_of_le hy]⟩
    · rintro ⟨⟨u, v⟩, he, hxy⟩
      obtain ⟨he, hc⟩ := List.mem_filter.mp he
      obtain ⟨hu, hv⟩ := ho _ he
      simp only [rep, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      change u < v at hu
      change v < n at hv
      refine ⟨by omega, by omega, by omega, Or.inr (by simpa using he), ?_⟩
      rw [hw u (by omega), hw _ (by omega), Nat.mod_eq_of_lt (hu.trans hv),
        Nat.add_comm (n * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
      simpa [crosses] using hc
  rw [h, List.toFinset_card_of_nodup ((hd.filter _).map hrep), List.length_map,
    List.countP_eq_length_filter]

-- With whole columns, the product of the two part sizes is a multiple of `n * n`.
-- It cannot fall short of the maximum by a positive amount at most `j`.
private theorem balance {a : ℕ} (hj : j < n) (ha : a ≤ n + n)
    (h : n * n * (n * n) - j ≤ a * n * (n * n + n * n - a * n)) : a = n := by
  rw [← Nat.add_mul, ← Nat.sub_mul, mul_mul_mul_comm a n] at h
  have hp : n * n ≤ a * (n + n - a) := by
    by_contra! hlt
    have hle := Nat.mul_le_mul_right (n * n) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hle
    have := Nat.le_mul_of_pos_right n (by omega : 0 < n)
    omega
  have hi : (n : ℤ) * n ≤ (a : ℤ) * ((n + n - a : ℕ) : ℤ) := by exact_mod_cast hp
  rw [Int.ofNat_sub ha, Int.natCast_add] at hi
  by_contra hne
  have hne' : (a : ℤ) ≠ n := by exact_mod_cast hne
  nlinarith only [hi, sq_pos_of_ne_zero (sub_ne_zero.mpr hne')]

private theorem correct (hj : j < n) (hd : es.Nodup) (ho : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    simpleMaxCutClawFreeDec (bitEncode (target n es j)) = true ↔
      ∃ g, 2 * marked g n = n ∧ es.countP (crosses g) ≤ j := by
  simp only [simpleMaxCutClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq, good hj es,
    true_and, feasible]
  have hn : 0 < n := by omega
  have bound (f : Paint) (r : ℕ) : marked f r ≤ r := by
    simpa [marked] using (List.countP_le_length (l := List.range r) (p := f))
  constructor
  · rintro ⟨f, hf⟩
    have hs := score n es f
    have hl : (lost n es f).card ≤ j := by
      have hp := four_mul_le_sq_add (marked f (n * n + n * n))
        (n * n + n * n - marked f (n * n + n * n))
      rw [Nat.add_sub_of_le (bound _ _)] at hp
      rw [mul_assoc 4, ← hs] at hp
      have : (edges n es).countP (crosses f) + (lost n es f).card ≤ n * n * (n * n) := by
        nlinarith only [hp]
      omega
    obtain ⟨g, hw⟩ := whole (hl.trans_lt hj)
    rw [hw.size] at hs
    refine ⟨g, balance hj (by have := bound g n; omega) (hf.trans ?_), ?_⟩
    · exact hs ▸ Nat.le_add_right _ _
    · rwa [hw.loss hn hd ho] at hl
  · rintro ⟨g, hg, hc⟩
    let f (x : ℕ) := g (x % n)
    have hw : Whole n f g := fun _ _ => rfl
    have hs := score n es f
    rw [hw.size, hg, Nat.add_sub_cancel, hw.loss hn hd ho] at hs
    exact ⟨f, by omega⟩

/-! ### Polynomial time on the encoded layout -/

open Cslib.Complexity.PolynomialEncoding
open Polynomial (X)

private abbrev Input := List ℕ × Edges × ℕ

private theorem polyFilter {α : Type} [BitstringEncoding α] {l : α → Edges}
    {p : α → Edge → Bool} (hl : PolyRaw l) (hp : PolyRaw fun q : α × Edge => p q.1 q.2) :
    PolyRaw fun x => (l x).filter (p x) := by
  refine (hl.listFlatMap (f := fun x e => if p x e then [e] else [])
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons e es ih => cases h : p x e <;> simp [h, ih]

private theorem polyMem : PolyRaw fun q : Edges × Edge => decide (q.2 ∈ q.1) := by
  have test : PolyRaw (fun q : (Edges × Edge) × Edge => decide (q.2 = q.1.2)) := by
    have hx := (PolyRaw.snd_fst.pair (PolyRaw.fst.comp PolyRaw.snd_fst)).comp PolyRaw.natEq
      (α := (Edges × Edge) × Edge)
    have hy := (PolyRaw.snd_snd.pair (PolyRaw.fst.comp PolyRaw.snd_snd)).comp PolyRaw.natEq
      (α := (Edges × Edge) × Edge)
    exact (PolyRaw.boolOp (· && ·) hx hy).congr fun q => by simp [Prod.ext_iff]
  have len := (polyFilter (p := fun q e => decide (e = q.2)) PolyRaw.fst test).comp PolyRaw.length
  refine (((PolyRaw.const 0).pair len).comp PolyRaw.natLt).congr ?_
  rintro ⟨es, x, y⟩
  apply Bool.eq_iff_iff.mpr
  simp [List.length_pos_iff]

private theorem polyMissing :
    PolyRaw fun q : Input × Edge => missing q.1.1.length q.1.2.1 q.2 := by
  have hn : PolyRaw (fun q : Input × Edge => q.1.1.length) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length)
  have hm := hn.natMul hn
  have hx : PolyRaw (fun q : Input × Edge => q.2.1) := PolyRaw.snd_fst
  have hy : PolyRaw (fun q : Input × Edge => q.2.2) := PolyRaw.snd_snd
  have he : PolyRaw (fun q : Input × Edge => q.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have rem : PolyRaw (fun e : Edge => e.1 % e.2) := BinaryNatArith.natMod_raw
  have col := (((hx.pair hn).comp rem).pair ((hy.pair hn).comp rem)).comp PolyRaw.natEq
  have link := (he.pair (hx.pair (hy.natSub hm))).comp polyMem
  have le : PolyRaw (fun e : Edge => decide (e.1 ≤ e.2)) := BinaryNatArith.natLe_raw
  refine (PolyRaw.boolOp (· && ·) ((hx.pair hm).comp PolyRaw.natLt)
    (PolyRaw.boolOp (· && ·) ((hm.pair hy).comp le) (PolyRaw.boolOp (· || ·) col link))).congr
    fun q => ?_
  exact Bool.eq_iff_iff.mpr (by simp [missing])

private theorem polyTarget : PolyRaw fun x : Input => target x.1.length x.2.1 x.2.2 := by
  have hn : PolyRaw (fun x : Input => x.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hm := hn.natMul hn
  have hr := (hm.natAdd hm).range (X * X + X * X) fun x => by
    have h : x.1.length ≤ (bitEncode x).length := by
      have := PolyRaw.length_le_encode_list x.1
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.add_le_add (Nat.mul_self_le_mul_self h) (Nat.mul_self_le_mul_self h)
  have prod := hr.listFlatMap (f := fun x i =>
      (List.range (x.1.length * x.1.length + x.1.length * x.1.length)).map fun j => (i, j))
    ((PolyRaw.fst.comp hr).listMap (f := fun q j => (q.2, j))
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  have pairs := polyFilter (p := fun _ e => decide (e.1 < e.2)) prod
    (PolyRaw.snd.comp PolyRaw.natLt)
  have out := polyFilter (p := fun x e => !missing x.1.length x.2.1 e) pairs
    (PolyRaw.boolOp (fun b _ => !b) polyMissing (PolyRaw.const false))
  exact (hm.natAdd hm).pair (out.pair ((hm.natMul hm).natSub PolyRaw.snd_snd))

/-- **SAT reduces to SIMPLE MAX CUT for claw-free graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender and Jansen (2000). -/
public theorem satDec_polyManyOneRed_simpleMaxCutClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutClawFreeDec := by
  obtain ⟨F, hF, h⟩ := polyTarget
  apply UniformSparsestCut.satDec_polyManyOneRed_of_bisection rfl hF
  intro n es j hj hd ho
  simp only [h, List.length_range]
  exact correct hj hd ho

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree
