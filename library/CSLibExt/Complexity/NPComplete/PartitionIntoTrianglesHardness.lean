/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to PARTITION INTO TRIANGLES
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)

section Tripartite

variable {I : Type} {d : PartitionIntoTrianglesInstance}

private def Matching (v : Fin 3 × I ≃ Fin d.1) :=
  ∃ f g : I → I, Function.Injective f ∧ Function.Injective g ∧ ∀ x,
    (Graph d).Adj (v (0, x)) (v (1, f x)) ∧ (Graph d).Adj (v (0, x)) (v (2, g x)) ∧
      (Graph d).Adj (v (1, f x)) (v (2, g x))

private theorem of_matching (v : Fin 3 × I ≃ Fin d.1) (h : Matching (d := d) v) :
    PartitionIntoTrianglesFeasible d := by
  classical
  let _ := Fintype.ofInjective (fun x : I => v (0, x)) fun _ _ e => (Prod.mk.inj (v.injective e)).2
  obtain ⟨f, g, hf, hg, ha⟩ := h
  let t (x : I) := [v (0, x), v (1, f x), v (2, g x)]
  let ts := Finset.univ.toList.map t
  have nd (x : I) : (t x).Nodup := by simp [t, v.injective.eq_iff]
  have hd : ts.flatten.Nodup := by
    rw [List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
      exact nd x
    · apply List.pairwise_map.mpr
      refine (Finset.nodup_toList _).pairwise_of_forall_ne fun x _ y _ hxy => ?_
      simp [t, List.disjoint_left, v.injective.eq_iff, hf.eq_iff, hg.eq_iff, hxy]
  refine ⟨ts, (List.perm_ext_iff_of_nodup hd (List.nodup_finRange _)).mpr ?_, ?_, ?_⟩
  · intro a
    obtain ⟨⟨p, x⟩, rfl⟩ := v.surjective a
    simp only [List.mem_finRange, iff_true, List.mem_flatten, ts, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and]
    fin_cases p
    · exact ⟨t x, ⟨x, rfl⟩, by simp [t]⟩
    · obtain ⟨y, rfl⟩ := Finite.surjective_of_injective hf x
      exact ⟨t y, ⟨y, rfl⟩, by simp [t]⟩
    · obtain ⟨y, rfl⟩ := Finite.surjective_of_injective hg x
      exact ⟨t y, ⟨y, rfl⟩, by simp [t]⟩
  · intro l hl
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨rfl, nd x⟩
  · intro l hl a ha' b hb hne
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨h01, h02, h12⟩ := ha x
    simp only [t, List.mem_cons, List.not_mem_nil, or_false] at ha' hb
    rcases ha' with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | assumption | exact h01.symm | exact h02.symm | exact h12.symm

private theorem to_matching (v : Fin 3 × I ≃ Fin d.1)
    (apart : ∀ p x y, ¬(Graph d).Adj (v (p, x)) (v (p, y)))
    (h : PartitionIntoTrianglesFeasible d) : Matching (d := d) v := by
  classical
  obtain ⟨ts, hp, ht, ha⟩ := h
  let part (a : Fin d.1) := (v.symm a).1
  have sep (l) (hl : l ∈ ts) (a) (ha' : a ∈ l) (b) (hb : b ∈ l)
      (he : part a = part b) : a = b := by
    obtain ⟨⟨p, x⟩, rfl⟩ := v.surjective a
    obtain ⟨⟨q, y⟩, rfl⟩ := v.surjective b
    simp only [part, Equiv.symm_apply_apply] at he
    subst q
    exact by_contra fun hn => apart p x y (ha l hl _ ha' _ hb hn)
  have full (l) (hl : l ∈ ts) (p : Fin 3) : ∃ x, v (p, x) ∈ l := by
    have nd := (ht l hl).2.map_on (f := part) (sep l hl)
    have hu := (l.map part).toFinset.eq_univ_of_card (by
      rw [List.toFinset_card_of_nodup nd, List.length_map, (ht l hl).1, Fintype.card_fin])
    have hm : p ∈ l.map part := List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ p)
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm
    exact ⟨(v.symm a).2, by simpa [part] using ha'⟩
  have cover (x : I) := List.mem_flatten.mp (hp.mem_iff.mpr (List.mem_finRange (v (0, x))))
  choose t ht' hx using cover
  have unique (p : Fin 3) (f : I → I) (hf : ∀ x, v (p, f x) ∈ t x) : Function.Injective f := by
    intro x y hxy
    have hd := (List.nodup_flatten.mp (hp.nodup_iff.mpr (List.nodup_finRange _))).2
    have he : t x = t y := by
      by_contra hn
      exact List.disjoint_left.mp (hd.forall (ht' x) (ht' y) hn) (hf x) (by rw [hxy]; exact hf y)
    have eq := sep (t x) (ht' x) _ (hx x) (v (0, y)) (he.symm ▸ hx y) (by simp [part])
    exact (Prod.mk.inj (v.injective eq)).2
  choose f hf using fun x => full (t x) (ht' x) 1
  choose g hg using fun x => full (t x) (ht' x) 2
  refine ⟨f, g, unique 1 f hf, unique 2 g hg, fun x => ?_⟩
  exact ⟨ha _ (ht' x) _ (hx x) _ (hf x) (by simp), ha _ (ht' x) _ (hx x) _ (hg x) (by simp),
    ha _ (ht' x) _ (hf x) _ (hg x) (by simp)⟩

end Tripartite

private abbrev Bits := List Bool
private def rows (w : Bits) := (decodeCNF w).length
private def cols (w : Bits) := w.length + 1

-- A separate bit matrix for each sign, with one frame per row and per entry.
private def entry (b : Bool) (s : Option Bool) := delimit [decide (s = some b)]
private def matrixStep (b : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, a => (some a, [])
  | some false, false => (none, [false])
  | some false, true => (none, (entry b none).flatMap fun a => [true, a])
  | some true, a => (none, (entry b (some (!a))).flatMap fun c => [true, c])

private def matrix (b : Bool) := scan (matrixStep b) (fun _ => [false]) none

private theorem matrix_spec (b : Bool) (w : Bits) :
    ∃ r, matrix b w =
      (((decodeCNF w).map (List.flatMap (entry b)) ++ [r]).map delimit).flatten := by
  let pending (c : Clause) := (c.reverse.flatMap (entry b)).flatMap fun a => [true, a]
  have aux (u : Bits) (c : Clause) : ∃ r, pending c ++ matrix b u =
      (((decodeAux u c).map (List.flatMap (entry b)) ++ [r]).map delimit).flatten := by
    induction u, c using decodeAux.induct with
    | case1 u c ih =>
      obtain ⟨r, hr⟩ := ih
      have e : pending c ++ [false] = delimit (c.reverse.flatMap (entry b)) := by
        simpa [pending, delimit] using (delimit_append (c.reverse.flatMap (entry b)) []).symm
      refine ⟨r, ?_⟩
      change pending c ++ ([false] ++ matrix b u) = _
      rw [← List.append_assoc, e, decodeAux]
      exact congrArg (delimit (c.reverse.flatMap (entry b)) ++ ·) hr
    | case2 u c ih | case3 _ u c ih =>
      simpa only [pending, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc, decodeAux, matrix, scan,
        matrixStep, List.nil_append] using ih
    | case4 u c h₁ h₂ h₃ =>
      have hu : matrix b u = [false] := by
        cases u with
        | nil => rfl
        | cons a u =>
          cases u with
          | nil => rfl
          | cons d u => cases a <;> cases d <;> grind
      refine ⟨c.reverse.flatMap (entry b), ?_⟩
      rw [hu, decodeAux.eq_4 u c h₁ h₂ h₃]
      simpa [pending, delimit] using (delimit_append (c.reverse.flatMap (entry b)) []).symm
  exact aux w []

private def hit (w : Bits) (b : Bool) (j i : ℕ) :=
  (frameAt (encodeNat i) (frameAt (encodeNat j) (matrix b w))).headD false

private theorem hit_iff (w : Bits) (b : Bool) (j : Fin (rows w)) (i : ℕ) :
    hit w b j i ↔ (decodeCNF w)[j.val][i]? = some (some b) := by
  obtain ⟨r, hr⟩ := matrix_spec b w
  have lookup (l : List Bits) (k : ℕ) :
      frameAt (encodeNat k) (l.map delimit).flatten = l[k]?.getD [] := by
    simp [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat, List.getD_eq_getElem?_getD]
  have hj : j.val < (decodeCNF w).length := j.isLt
  rw [hit, hr, lookup, List.getElem?_append_left (by simpa using hj), List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  have eq (c : Clause) : c.flatMap (entry b) =
      ((c.map fun s => [decide (s = some b)]).map delimit).flatten := by
    rw [List.flatMap_def, List.map_map]
    rfl
  rw [eq, lookup, List.getElem?_map]
  cases (decodeCNF w)[j.val][i]? <;> simp

-- Tags record the part and a Boolean. Coordinates are a clause and a variable index.
private abbrev Tag := Fin 3 × Bool
private abbrev Site := Tag × ℕ × ℕ
private abbrev Idx (w : Bits) := Bool × Fin (rows w) × Fin (cols w)
private abbrev Point (w : Bits) := Fin 3 × Idx w

private def size (w : Bits) := 3 * (2 * (rows w * cols w))
private def number (w : Bits) : Point w ≃ Fin (size w) :=
  ((Equiv.refl _).prodCongr ((finTwoEquiv.symm.prodCongr finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

private abbrev raw {w : Bits} (x : Point w) : Site := ((x.1, x.2.1), x.2.2.1, x.2.2.2)
private def label (w : Bits) (x : Site) :=
  x.2.2 + cols w * x.2.1 + rows w * cols w * (finTwoEquiv.symm x.1.2).val +
    2 * (rows w * cols w) * x.1.1.val

private theorem label_raw {w : Bits} (x : Point w) : label w (raw x) = (number w x).val := rfl

private def tags : List Tag := List.finRange 3 ×ˢ [false, true]
private def sites (w : Bits) := tags ×ˢ (List.range (rows w) ×ˢ List.range (cols w))

private theorem site_iff {w : Bits} {a : Site} : a ∈ sites w ↔ ∃ x : Point w, raw x = a := by
  rcases a with ⟨⟨p, b⟩, j, i⟩
  have ht : (p, b) ∈ tags := List.mem_product.mpr ⟨List.mem_finRange p, by cases b <;> simp⟩
  simp only [sites, List.mem_product, List.mem_range, ht, true_and]
  exact ⟨fun h => ⟨(p, b, ⟨j, h.1⟩, ⟨i, h.2⟩), rfl⟩, by
    rintro ⟨⟨q, c, k, l⟩, h⟩
    simp only [raw, Prod.mk.injEq] at h
    exact ⟨h.2.1 ▸ k.isLt, h.2.2 ▸ l.isLt⟩⟩

private def shift (w : Bits) (j : ℕ) := if j + 1 = rows w then 0 else j + 1

private def allow (w : Bits) (a b : Site) : Bool :=
  if a.1.1 = 0 then
    if b.1.1 = 1 then decide (a.1.2 = b.1.2)
    else decide (a.2.1 = b.2.1) && (if a.1.2 then
      decide (a.2.2 ≠ 0) || hit w b.1.2 b.2.1 b.2.2 else decide (a.2.2 = b.2.2))
  else if a.1.2 then true else
    decide (a.2.2 = b.2.2) && decide (a.2.1 = if b.1.2 then shift w b.2.1 else b.2.1)

private def keep (w : Bits) (e : Site × Site) :=
  decide (e.1.1.1 < e.2.1.1) && allow w e.1 e.2

private def edges (w : Bits) :=
  (((sites w) ×ˢ (sites w)).filter (keep w)).map (Prod.map (label w) (label w))
private abbrev target (w : Bits) : PartitionIntoTrianglesInstance := (size w, edges w)

private theorem wellFormed (w : Bits) : WellFormed (target w) := by
  have nd : (sites w).Nodup := (show tags.Nodup by decide).product
    (List.nodup_range.product List.nodup_range)
  have inj (a) (ha : a ∈ sites w) (b) (hb : b ∈ sites w) (he : label w a = label w b) :
      a = b := by
    obtain ⟨x, rfl⟩ := site_iff.mp ha
    obtain ⟨y, rfl⟩ := site_iff.mp hb
    rw [label_raw, label_raw] at he
    exact congrArg raw ((number w).injective (Fin.ext he))
  constructor
  · apply ((nd.product nd).filter (keep w)).map_on
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_filter.mp hab).1
    obtain ⟨hc, hd⟩ := List.mem_product.mp (List.mem_filter.mp hcd).1
    exact Prod.ext (inj a ha c hc (congrArg Prod.fst h)) (inj b hb d hd (congrArg Prod.snd h))
  · intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
    simp only [List.mem_filter, List.mem_product, keep, Bool.and_eq_true, decide_eq_true_eq] at hab
    have bound (a) (ha : a ∈ sites w) : label w a < size w := by
      obtain ⟨x, rfl⟩ := site_iff.mp ha
      exact (number w x).isLt
    obtain ⟨⟨ha, hb⟩, hlt, _⟩ := hab
    refine ⟨bound _ ha, bound _ hb, fun h => hlt.ne (congrArg (·.1.1) (inj _ ha _ hb h)), ?_⟩
    intro rev
    obtain ⟨⟨c, d⟩, hcd, eq⟩ := List.mem_map.mp rev
    simp only [List.mem_filter, List.mem_product, keep, Bool.and_eq_true, decide_eq_true_eq] at hcd
    have ec := inj _ hcd.1.1 _ hb (congrArg Prod.fst eq)
    have ed := inj _ hcd.1.2 _ ha (congrArg Prod.snd eq)
    subst c d
    exact hlt.asymm hcd.2.1

private theorem mem_edges {w : Bits} (x y : Point w) :
    ((number w x).val, (number w y).val) ∈ edges w ↔ x.1 < y.1 ∧ allow w (raw x) (raw y) := by
  rw [edges, List.mem_map, Prod.exists]
  simp only [List.mem_filter, List.mem_product, site_iff, keep, Bool.and_eq_true,
    decide_eq_true_eq, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, h⟩, hx, hy⟩
    obtain rfl := (number w).injective (show number w u = number w x from Fin.ext hx)
    obtain rfl := (number w).injective (show number w v = number w y from Fin.ext hy)
    exact h
  · exact fun h => ⟨raw x, raw y, ⟨⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, h⟩, rfl, rfl⟩

private theorem adj {w : Bits} (x y : Point w) (h : x.1 ≤ y.1) :
    (Graph (target w)).Adj (number w x) (number w y) ↔
      x.1 < y.1 ∧ allow w (raw x) (raw y) := by
  change (Cslib.Complexity.Karp.edgeGraph (size w) (edges w)).Adj _ _ ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_edges, mem_edges]
  exact ⟨fun a => a.2.resolve_right (fun b => h.not_gt b.1),
    fun b => ⟨fun he => b.1.ne (congrArg Prod.fst ((number w).injective he)), .inl b⟩⟩

private def turn {m : ℕ} (j : Fin m) (b : Bool) := if b then finRotate m j else j

private theorem turn_val {w : Bits} (j : Fin (rows w)) (b : Bool) :
    (turn j b).val = if b then shift w j else j.val := by
  cases b with
  | false => rfl
  | true =>
    change (finRotate (rows w) j).val = if j.val + 1 = rows w then 0 else j.val + 1
    generalize rows w = m at *
    cases m with
    | zero => exact j.elim0
    | succ m => rw [coe_finRotate]; simp [Fin.ext_iff]

-- In parts zero and one, false marks a variable position and true a clause or filler position.
-- In part two the Boolean is a literal sign.
private def Fits {w : Bits} (x y z : Idx w) : Prop :=
  x.1 = y.1 ∧ x.2.1 = z.2.1 ∧
    (if x.1 then x.2.2.val ≠ 0 ∨ hit w z.1 z.2.1 z.2.2 else
      x.2.2 = z.2.2 ∧ y.2.2 = z.2.2 ∧ y.2.1 = turn z.2.1 z.1)

private theorem feasible_iff (w : Bits) : PartitionIntoTrianglesFeasible (target w) ↔
    ∃ f g : Idx w → Idx w, Function.Injective f ∧ Function.Injective g ∧
      ∀ x, Fits (w := w) x (f x) (g x) := by
  have apart (p : Fin 3) (x y : Idx w) :
      ¬(Graph (target w)).Adj (number w (p, x)) (number w (p, y)) := by
    rw [adj (w := w) (p, x) (p, y) le_rfl]
    exact fun h => (lt_irrefl p) h.1
  rw [show PartitionIntoTrianglesFeasible (target w) ↔ Matching (d := target w) (number w) from
    ⟨to_matching (d := target w) (number w) apart,
      of_matching (d := target w) (number w)⟩, Matching]
  refine exists_congr fun f => exists_congr fun g => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun x => ?_
  rw [adj (w := w) (0, x) (1, f x) (show (0 : Fin 3) ≤ 1 by decide),
    adj (w := w) (0, x) (2, g x) (show (0 : Fin 3) ≤ 2 by decide),
    adj (w := w) (1, f x) (2, g x) (show (1 : Fin 3) ≤ 2 by decide)]
  generalize f x = y, g x = z
  rcases x with ⟨a, j, i⟩
  rcases y with ⟨b, k, l⟩
  rcases z with ⟨c, r, s⟩
  cases a <;> cases b <;>
    simp [allow, Fits, Fin.ext_iff, turn_val, show (0 : Fin 3) < 2 by decide, and_assoc]

private theorem feasible_of_sat {w : Bits} (h : SAT w) :
    PartitionIntoTrianglesFeasible (target w) := by
  obtain ⟨a, ha⟩ := h
  let value (i : Fin (cols w)) := a.getD i.val false
  have witness (j : Fin (rows w)) : ∃ i : Fin (cols w), hit w (value i) j i := by
    have hj : j.val < (decodeCNF w).length := j.isLt
    have hc := List.getElem_mem hj
    obtain ⟨k, b, hk, hb⟩ := ha _ hc
    have hlen := length_le_of_mem_decodeAux w [] _ hc
    have hlt := (List.getElem?_eq_some_iff.mp hk).1
    let i : Fin (cols w) := ⟨k, by unfold cols; simp at hlen; omega⟩
    exact ⟨i, (hit_iff w _ j _).mpr (by simpa [value, i, List.getD_eq_getElem?_getD, hb] using hk)⟩
  choose pick hp using witness
  let swap (j : Fin (rows w)) := Equiv.swap (⟨0, Nat.succ_pos _⟩ : Fin (cols w)) (pick j)
  let f : Idx w → Idx w := fun (b, j, i) => (b, if b then j else turn j (!value i), i)
  let g : Idx w → Idx w := fun (b, j, i) =>
    if b then (value (swap j i), j, swap j i) else (!value i, j, i)
  refine (feasible_iff w).mpr ⟨f, g, ?_, ?_, ?_⟩
  · rintro ⟨b, j, i⟩ ⟨c, k, l⟩ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨rfl, hj, rfl⟩ := he
    cases b <;> cases hv : value i <;> simp [turn, hv] at hj <;> simp [hj]
  · rintro ⟨b, j, i⟩ ⟨c, k, l⟩ he
    cases b <;> cases c <;>
      simp only [g, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, Prod.mk.injEq,
        true_and, false_and] at he ⊢
    · exact he.2
    · obtain ⟨h, rfl, rfl⟩ := he
      simp at h
    · obtain ⟨h, rfl, rfl⟩ := he
      simp at h
    · obtain ⟨_, rfl, h⟩ := he
      exact ⟨rfl, (swap j).injective h⟩
  · rintro ⟨b, j, i⟩
    cases b with
    | false => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      refine ⟨rfl, rfl, or_iff_not_imp_left.mpr fun hi => ?_⟩
      have hi' : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext (not_not.mp hi)
      simpa [g, hi', swap] using hp j

private theorem constant_of_turn {m : ℕ} (b : Fin m → Bool)
    (h : Function.Injective fun j => turn j (b j)) (j k : Fin m) : b j = b k := by
  have := j.neZero
  have step (x : Fin m) (hx : b x) : b (finRotate m x) := by
    by_contra! hn
    have he : x = finRotate m x := h (by simp only [turn, hx, hn]; rfl)
    exact hn ((congrArg b he).symm.trans hx)
  have all (x y : Fin m) (hx : b x) : b y := by
    have iter (n : ℕ) : b ((finRotate m)^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
    simpa only [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] using
      iter (y - x).val
  exact Bool.eq_iff_iff.mpr ⟨all j k, all k j⟩

private theorem sat_of_feasible {w : Bits} (h : PartitionIntoTrianglesFeasible (target w)) :
    SAT w := by
  obtain ⟨f, g, hf, hg, ht⟩ := (feasible_iff w).mp h
  let bit (i : Fin (cols w)) (j : Fin (rows w)) := (g (false, j, i)).1
  have forced (i : Fin (cols w)) (j : Fin (rows w)) :
      f (false, j, i) = (false, turn j (bit i j), i) ∧
      g (false, j, i) = (bit i j, j, i) := by
    have H := ht (false, j, i)
    simp only [Fits, Bool.false_eq_true, ite_false] at H
    obtain ⟨hb, hj, hi, hl, hk⟩ := H
    exact ⟨Prod.ext hb.symm
      (Prod.ext (hk.trans (congrArg (turn · (bit i j)) hj.symm)) (hl.trans hi.symm)),
      Prod.ext rfl (Prod.ext hj.symm hi.symm)⟩
  have consistent (i : Fin (cols w)) := constant_of_turn (bit i) (by
    intro j k he
    dsimp only at he
    have eq := hf (show f (false, j, i) = f (false, k, i) by
      rw [(forced i j).1, (forced i k).1, he])
    exact (Prod.mk.inj (Prod.mk.inj eq).2).1)
  let value (i : Fin (cols w)) := decide (∃ j, bit i j = false)
  refine ⟨List.ofFn value, fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  let j : Fin (rows w) := ⟨k, hk⟩
  let x : Idx w := (true, j, ⟨0, Nat.succ_pos _⟩)
  let z := g x
  have hj : j = z.2.1 := (ht x).2.1
  have hitz : hit w z.1 z.2.1 z.2.2 := (show (0 : ℕ) ≠ 0 ∨ hit w z.1 z.2.1 z.2.2 from
    (ht x).2.2).resolve_left (not_not.mpr rfl)
  have hne : bit z.2.2 z.2.1 ≠ z.1 := by
    intro he
    have heq := (forced z.2.2 z.2.1).2
    rw [he] at heq
    have bad : (false, z.2.1, z.2.2) = x := hg heq
    exact Bool.noConfusion (congrArg Prod.fst bad)
  have hv : value z.2.2 = z.1 := by
    apply Bool.eq_iff_iff.mpr
    rw [show value z.2.2 = true ↔ ∃ r, bit z.2.2 r = false from decide_eq_true_iff]
    constructor
    · rintro ⟨r, hr⟩
      rw [consistent _ r z.2.1] at hr
      grind
    · exact fun hz => ⟨z.2.1, by grind⟩
  refine ⟨z.2.2.val, z.1, ?_, by simp [hv]⟩
  have hh := (hit_iff w z.1 z.2.1 z.2.2).mp hitz
  rw [← hj] at hh
  exact hh

-- Binary vertex labels and unary loop bounds.
private def Bin (n : Bits → ℕ) := IsPolyTime fun s => encodeNat (n s)

private theorem binConst (k : ℕ) : Bin (fun _ => k) := polyConst _

private theorem binLength {u : Bits → Bits} (hu : IsPolyTime u) : Bin (fun s => (u s).length) := by
  have h := (hu.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have he (s : Bits) : firstFrame (delimit s) = s := by simpa using firstFrame_delimit s []
  simpa only [Bin, Function.comp_def, he] using h

private theorem Bin.add {i j : Bits → ℕ} (hi : Bin i) (hj : Bin j) : Bin fun s => i s + j s := by
  simpa only [Bin, decode_encodeNat] using polyEncodeAdd hi hj

private theorem Bin.mul {i j : Bits → ℕ} (hi : Bin i) (hj : Bin j) : Bin fun s => i s * j s := by
  simpa only [Bin, decode_encodeNat] using polyEncodeMul hi hj

private theorem Bin.eq {i j : Bits → ℕ} (hi : Bin i) (hj : Bin j) :
    IsPolyTime fun s => decide (i s = j s) := by
  simpa only [decode_encodeNat] using polyNatEq hi hj

private theorem Bin.pre {i : Bits → ℕ} {u : Bits → Bits} (hi : Bin i) (hu : IsPolyTime u) :
    Bin fun s => i (u s) := hu.comp hi

private theorem rowCount {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => List.replicate (rows (u s)) false := by
  have len (w : Bits) : (frameMarks (matrix false w)).tail.length = rows w := by
    obtain ⟨r, hr⟩ := matrix_spec false w
    rw [hr, frameMarks_frames]
    simp [rows]
  have hm : IsPolyTime (matrix false) := polyScan _ _ _
  have hc : IsPolyTime frameMarks := polyScan _ _ _
  simpa [Function.comp_def, len] using
    (((hu.comp hm).comp hc).comp polyTail).comp (polySize Polynomial.X)

private theorem colCount {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun s => List.replicate (cols (u s)) false := by
  simpa [Function.comp_def, cols, List.replicate_add] using
    polyAppend (hu.comp (polySize Polynomial.X)) (polyConst [false])

private theorem binRows {u : Bits → Bits} (hu : IsPolyTime u) : Bin fun s => rows (u s) := by
  simpa only [List.length_replicate] using binLength (rowCount hu)

private theorem binCols {u : Bits → Bits} (hu : IsPolyTime u) : Bin fun s => cols (u s) :=
  (binLength hu).add (binConst 1)

private theorem binShift {u : Bits → Bits} {j : Bits → ℕ} (hu : IsPolyTime u) (hj : Bin j) :
    Bin fun s => shift (u s) (j s) := by
  have hn := hj.add (binConst 1)
  have h := polyIte (hn.eq (binRows hu)) (binConst 0) hn
  simpa only [Bin, shift, decide_eq_true_eq, apply_ite encodeNat] using h

private theorem polyKeep (a b : Tag) {u : Bits → Bits} {j i k l : Bits → ℕ}
    (hu : IsPolyTime u) (hj : Bin j) (hi : Bin i) (hk : Bin k) (hl : Bin l) :
    IsPolyTime fun s => keep (u s) ((a, j s, i s), (b, k s, l s)) := by
  have const (v : Bool) : IsPolyTime (fun _ : Bits => v) := polyDecode (polyConst _)
  have hm : IsPolyTime (matrix b.2) := polyScan _ _ _
  have hh : IsPolyTime (fun s => hit (u s) b.2 (k s) (l s)) :=
    polyHead (polyFrameAt hl (polyFrameAt hk (hu.comp hm)))
  have nz : IsPolyTime (fun s => decide (i s ≠ 0)) := by
    simpa using polyNotB (hi.eq (binConst 0))
  simp only [keep, allow]
  apply IsPolyTime.combine Bool.and (const (decide (a.1 < b.1)))
  split
  · split
    · exact const (decide (a.2 = b.2))
    · apply IsPolyTime.combine Bool.and (hj.eq hk)
      split
      · exact IsPolyTime.combine Bool.or nz hh
      · exact hi.eq hl
  · split
    · exact const _
    · apply IsPolyTime.combine Bool.and (hi.eq hl)
      split
      · exact hj.eq (binShift hu hk)
      · exact hj.eq hk

private theorem binLabel (a : Tag) {u : Bits → Bits} {j i : Bits → ℕ}
    (hu : IsPolyTime u) (hj : Bin j) (hi : Bin i) : Bin fun s => label (u s) (a, j s, i s) := by
  have area := (binRows hu).mul (binCols hu)
  exact ((hi.add ((binCols hu).mul hj)).add (area.mul (binConst (finTwoEquiv.symm a.2).val))).add
    (((binConst 2).mul area).mul (binConst a.1.val))

private theorem visit {u : Bits → Bits} (hu : IsPolyTime u) (f : Bits → Site → Bits)
    (hf : ∀ (a : Tag) {s : Bits → Bits} {j i : Bits → ℕ}, IsPolyTime s → Bin j → Bin i →
      IsPolyTime (fun x => f (s x) (a, j x, i x))) :
    IsPolyTime fun x => (sites (u x)).flatMap (f x) := by
  change IsPolyTime fun x => (List.product tags (List.product (List.range (rows (u x)))
    (List.range (cols (u x))))).flatMap (f x)
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  generalize tags = ts
  induction ts with
  | nil => exact polyConst []
  | cons a ts ih =>
    simp only [List.flatMap_cons]
    refine polyAppend ?_ ih
    apply polyFlatMapRange (rowCount hu)
    apply polyFlatMapRange (colCount (polyAfterFrame.comp hu))
    exact hf a (polyAfterFrame.comp polyAfterFrame) (binLength (polyAfterFrame.comp polyFirstFrame))
      (binLength polyFirstFrame)

private def emit (w : Bits) (x y : Site) :=
  if keep w (x, y) then delimit (delimit (encodeNat (label w x)) ++ encodeNat (label w y)) else []

private theorem encode_edges (w : Bits) : bitEncode (edges w) =
    (sites w).flatMap fun x => (sites w).flatMap (emit w x) := by
  have aux (l : List (Site × Site)) :
      bitEncode ((l.filter (keep w)).map (Prod.map (label w) (label w))) =
        l.flatMap fun e => emit w e.1 e.2 := by
    induction l with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨x, y⟩
      rw [List.filter_cons, List.flatMap_cons]
      unfold emit
      split
      · exact congrArg (delimit (delimit (encodeNat (label w x)) ++ encodeNat (label w y)) ++ ·) ih
      · exact ih
  rw [edges, aux]
  change List.flatMap _ (List.product _ _) = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]

private theorem target_poly : IsPolyTime (fun w => bitEncode (target w)) := by
  have hid : IsPolyTime (fun w : Bits => w) := polyDecode polyEncode
  have he : IsPolyTime (fun w => bitEncode (edges w)) := by
    simp only [encode_edges]
    apply visit hid
    intro a s j i hs hj hi
    apply visit hs
    intro b t k l ht hk hl
    have hu := ht.comp hs
    have ha := binLabel a hu (hj.pre ht) (hi.pre ht)
    have hb := binLabel b hu hk hl
    exact polyIte (polyKeep a b hu (hj.pre ht) (hi.pre ht) hk hl)
      ((polyPack ha hb).comp polyDelimit) (polyConst [])
  exact polyPack ((binConst 3).mul ((binConst 2).mul ((binRows hid).mul (binCols hid)))) he

/-- **SAT reduces to PARTITION INTO TRIANGLES.** There is a polynomial-time map on bit strings
whose output is accepted by PARTITION INTO TRIANGLES exactly when its input is accepted by SAT.
The equivalence includes malformed inputs. The reduction for these encodings is proved here.

Sources:
- [M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979, GT11, PARTITION INTO
  TRIANGLES)][gareyJohnson1979] (not read; unverified).
- [D. G. Kirkpatrick and P. Hell, *On the Complexity of General Graph Factor Problems*, SIAM
  Journal on Computing 12 (1983, pp. 601–609)][kirkpatrickHell1983] (not read; unverified). -/
public theorem satDec_polyManyOneRed_partitionIntoTriangles :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoTrianglesDec := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1).trans
  refine ⟨fun w => bitEncode (target w), target_poly, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, partitionIntoTrianglesDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed, true_and]
  exact ⟨feasible_of_sat, sat_of_feasible⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles
