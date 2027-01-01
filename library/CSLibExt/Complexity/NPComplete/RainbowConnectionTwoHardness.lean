/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.RainbowConnectionTwoDefs
import CSLibExt.Complexity.NPComplete.RainbowConnectionTwoMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# SAT reduces to rainbow connection number at most two

This module proves `satDec_polyManyOneRed_rainbowConnectionTwo` for the decision problem on
bit strings encoding nonempty connected simple graphs with an edge list.

The reduction starts with a three-coloring instance. Each vertex gets two edges to hubs,
so its pair of edge colors has four possible values. An extra terminal reserves one value.
Adjacent vertices must differ at a hub, while nonadjacent ones can use a separate common
neighbor. The hubs and all these extra neighbors form a clique.

## References

For the underlying hardness result for rainbow connection number exactly two,
[S. Chakraborty, E. Fischer, A. Matsliah and R. Yuster, *Hardness and algorithms for rainbow
connection*, Journal of Combinatorial Optimization 21(3) (2011) (pp. 330-347)
(not read; unverified)][chakraborty2011rainbow].
-/

namespace MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private abbrev Edges := List (ℕ × ℕ)

-- `r` is the extra terminal. Hubs are `r + 1` and `r + 2`.
private def order (r : ℕ) : ℕ := r + 3 + (r + 1) * (r + 1)

private def marker (r i j : ℕ) : ℕ := r + 3 + (i * (r + 1) + j)

private def Free (r : ℕ) (E : Edges) (i j : ℕ) : Prop :=
  i < r ∧ j < r ∧ (i, j) ∉ E ∧ (j, i) ∉ E

-- Orient all edges towards the larger endpoint. Each marker is adjacent to its first
-- terminal, and also to its second terminal if that pair needs no color constraint.
private def Emit (r : ℕ) (E : Edges) (u v : ℕ) : Prop :=
  u < v ∧ (r < u ∨ v = r + 1 ∨ v = r + 2 ∨ ∃ j, j < r + 1 ∧
    (v = marker r u j ∨ v = marker r j u ∧ Free r E u j))

open Classical in
private noncomputable def yes (P : Prop) : Bool := decide P

@[simp] private theorem yes_iff {P : Prop} : yes P = true ↔ P := by simp [yes]

private noncomputable abbrev target (r : ℕ) (E : Edges) : RainbowConnectionTwoInstance :=
  let V := List.range (order r)
  (order r, (V.product V).filter fun e => yes (Emit r E e.1 e.2))

private abbrev V (r : ℕ) := Fin (order r)
private noncomputable abbrev G (r : ℕ) (E : Edges) := Graph (target r E)

variable {r u v i j k l : ℕ} {E : Edges}

private theorem mem_edges : (u, v) ∈ (target r E).2 ↔
    u < order r ∧ v < order r ∧ Emit r E u v := by
  simp [and_assoc]

private theorem adj {a b : V r} : (G r E).Adj a b ↔ Emit r E a b ∨ Emit r E b a := by
  constructor
  · rintro ⟨-, h | h⟩
    · exact .inl (mem_edges.mp h).2.2
    · exact .inr (mem_edges.mp h).2.2
  · rintro (h | h)
    · exact ⟨(show a < b from h.1).ne, .inl (mem_edges.mpr ⟨a.isLt, b.isLt, h⟩)⟩
    · exact ⟨(show b < a from h.1).ne', .inr (mem_edges.mpr ⟨b.isLt, a.isLt, h⟩)⟩

private theorem hub_lt (r : ℕ) : r + 2 < order r := by unfold order; omega

private def hub (r : ℕ) (b : Bool) : V r :=
  ⟨if b then r + 2 else r + 1, by have := hub_lt r; split <;> omega⟩

private theorem hub_adj (a : V r) (ha : a.val ≤ r) (b : Bool) : (G r E).Adj a (hub r b) := by
  rw [adj]
  left
  cases b
  · exact ⟨by change a.val < r + 1; omega, Or.inr (Or.inl rfl)⟩
  · exact ⟨by change a.val < r + 2; omega, Or.inr (Or.inr (Or.inl rfl))⟩

private theorem core_adj {a b : V r} (ha : r < a.val) (hb : r < b.val) (hne : a ≠ b) :
    (G r E).Adj a b := by
  rw [adj]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h, Or.inl ha⟩
  · exact Or.inr ⟨h, Or.inl hb⟩

private theorem marker_lt (hi : i ≤ r) (hj : j ≤ r) : marker r i j < order r := by
  have h := Nat.mul_le_mul_right (r + 1) hi
  unfold order marker
  rw [Nat.succ_mul r (r + 1)]
  omega

private theorem marker_inj (hj : j ≤ r) (hl : l ≤ r) (h : marker r i j = marker r k l) :
    i = k ∧ j = l := by
  have eq := Nat.add_left_cancel h
  have decomp (a b : ℕ) (hb : b ≤ r) :
      (a * (r + 1) + b) / (r + 1) = a ∧ (a * (r + 1) + b) % (r + 1) = b :=
    (Nat.div_mod_unique (by omega : 0 < r + 1)).mpr ⟨by ring, by omega⟩
  have hk := decomp k l hl
  rw [← eq] at hk
  exact ⟨(decomp i j hj).1.symm.trans hk.1, (decomp i j hj).2.symm.trans hk.2⟩

private theorem ordered {a b : V r} (ha : a.val ≤ r) (hab : (G r E).Adj a b) :
    r < b.val ∧ (b = hub r false ∨ b = hub r true ∨ ∃ j, j < r + 1 ∧
      (b.val = marker r a j ∨ b.val = marker r j a ∧ Free r E a j)) := by
  rcases adj.mp hab with ⟨-, h | h | h | ⟨j, hj, he⟩⟩ | ⟨h, h'⟩
  · omega
  · exact ⟨by omega, Or.inl (Fin.ext h)⟩
  · exact ⟨by omega, Or.inr (Or.inl (Fin.ext h))⟩
  · refine ⟨?_, Or.inr (Or.inr ⟨j, hj, he⟩)⟩
    rcases he with h | ⟨h, -⟩ <;> unfold marker at h <;> omega
  · rcases h' with h' | h' | h' | ⟨_, _, he | ⟨he, -⟩⟩ <;>
      first | omega | unfold marker at he; omega

private theorem common_hub {a b z : V r} (ha : a.val ≤ r) (hb : b.val ≤ r) (hne : a ≠ b)
    (hf : ¬Free r E a b) (haz : (G r E).Adj a z) (hbz : (G r E).Adj b z) :
    z = hub r false ∨ z = hub r true := by
  rcases (ordered ha haz).2 with h | h | ⟨j, hj, he⟩
  · exact .inl h
  · exact .inr h
  rcases (ordered hb hbz).2 with h | h | ⟨l, hl, he'⟩
  · exact .inl h
  · exact .inr h
  exfalso
  rcases he with h | ⟨h, hfree⟩ <;> rcases he' with h' | ⟨h', hfree'⟩
  · exact hne (Fin.ext (marker_inj (by omega) (by omega) (h.symm.trans h')).1)
  · have heq := (marker_inj (by omega) hb (h.symm.trans h')).1
    rw [← heq] at hfree'
    exact hf ⟨hfree'.2.1, hfree'.1, hfree'.2.2.2, hfree'.2.2.1⟩
  · have heq := (marker_inj ha (by omega) (h.symm.trans h')).1
    rw [heq] at hfree
    exact hf hfree
  · exact hne (Fin.ext (marker_inj ha hb (h.symm.trans h')).2)

private theorem wellFormed (r : ℕ) (E : Edges) : WellFormed (target r E) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hab, -⟩ := mem_edges.mp he
    exact ⟨ha, hb, hab.ne, fun h => hab.not_ge (mem_edges.mp h).2.2.1.le⟩
  · let c := hub r false
    have reach (a : V r) : (G r E).Reachable a c := by
      by_cases h : a = c
      · rw [h]
      by_cases ha : a.val ≤ r
      · exact (hub_adj a ha false).reachable
      · exact (core_adj (by omega) (by change r < r + 1; omega) h).reachable
    have : Nonempty (Fin (target r E).1) := ⟨c⟩
    exact ⟨fun a b => (reach a).trans (reach b).symm⟩

/-! ### Reading three colors from two hub edges -/

private abbrev Code := Fin 2 × Fin 2

private def decode (d w : Code) : Fin 3 :=
  if w.1 = d.1 then 0 else if w.2 = d.2 then 1 else 2

private theorem decode_ne : ∀ d x y : Code, x ≠ d → y ≠ d → x ≠ y → decode d x ≠ decode d y := by
  decide

private noncomputable def signature (c : (G r E).EdgeLabeling (Fin 2)) (i : ℕ) : Code :=
  if hi : i ≤ r then
    let a : V r := ⟨i, by have := hub_lt r; omega⟩
    (c.get a _ (hub_adj a hi false), c.get a _ (hub_adj a hi true))
  else (0, 0)

private theorem signature_ne {c : (G r E).EdgeLabeling (Fin 2)} (hc : IsRainbowConnected c)
    (hi : i ≤ r) (hj : j ≤ r) (hne : i ≠ j) (hf : ¬Free r E i j) :
    signature c i ≠ signature c j := by
  let a : V r := ⟨i, by have := hub_lt r; omega⟩
  let b : V r := ⟨j, by have := hub_lt r; omega⟩
  have hab : a ≠ b := fun h => hne (congrArg Fin.val h)
  rcases (rainbow_iff c).mp hc a b with h | h | ⟨z, haz, hzb, hdiff⟩
  · exact (hab h).elim
  · exact (hj.not_gt (ordered hi h).1).elim
  · rw [SimpleGraph.EdgeLabeling.get_comm b z hzb] at hdiff
    simp only [signature, hi, hj, dite_true]
    rcases common_hub hi hj hab hf haz hzb.symm with rfl | rfl
    · exact fun h => hdiff (congrArg Prod.fst h)
    · exact fun h => hdiff (congrArg Prod.snd h)

private theorem proper_of_rainbow (he : ∀ e ∈ E, e.1 < r ∧ e.2 < r ∧ e.1 ≠ e.2)
    (h : RainbowConnectionTwoFeasible (target r E)) : ∃ c, ColProper c E := by
  obtain ⟨c, hc⟩ := h
  have hr {i : ℕ} (hi : i < r) : signature c i ≠ signature c r :=
    signature_ne hc hi.le le_rfl hi.ne (fun h => lt_irrefl _ h.2.1)
  refine ⟨fun i => decode (signature c r) (signature c i), fun e hm => ?_⟩
  obtain ⟨ha, hb, hn⟩ := he e hm
  exact decode_ne _ _ _ (hr ha) (hr hb) (signature_ne hc ha.le hb.le hn (fun h => h.2.2.1 hm))

/-! ### Coloring the constructed graph -/

private def encode (i : Fin 3) : Code :=
  if i = 0 then (0, 0) else if i = 1 then (0, 1) else (1, 0)

private def bits (r : ℕ) (f : ℕ → Fin 3) (i : ℕ) : Code :=
  if i = r then (1, 1) else encode (f i)

private theorem free_of_eq {f : ℕ → Fin 3} (hf : ColProper f E) (hi : i ≤ r) (hj : j ≤ r)
    (hne : i ≠ j) (he : bits r f i = bits r f j) : Free r E i j := by
  have hnot : ∀ x, encode x ≠ (1, 1) := by decide
  have hinj : Function.Injective encode := by unfold Function.Injective; decide
  unfold bits at he
  split_ifs at he with h h'
  · omega
  · exact (hnot _ he.symm).elim
  · exact (hnot _ he).elim
  · exact ⟨by omega, by omega, fun hm => hf (i, j) hm (hinj he),
      fun hm => hf (j, i) hm (hinj he.symm)⟩

-- The clique is monochromatic. At a marker the first terminal gets 0, the second gets 1.
open Classical in
private noncomputable def tint (r : ℕ) (f : ℕ → Fin 3) (a b : ℕ) : Fin 2 :=
  if r < a then 1 else if b = r + 1 then (bits r f a).1 else if b = r + 2 then (bits r f a).2
  else if ∃ j, j ≤ r ∧ b = marker r a j then 0 else 1

private noncomputable def paint (r : ℕ) (E : Edges) (f : ℕ → Fin 3) :
    (G r E).EdgeLabeling (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk (fun a b _ => tint r f (min a.val b.val) (max a.val b.val))
    (fun a b _ => by rw [min_comm, max_comm])

private theorem paint_get {a b : V r} {f : ℕ → Fin 3} (h : (G r E).Adj a b) (hab : a.val < b.val) :
    (paint r E f).get a b h = tint r f a b := by
  change tint r f (min a.val b.val) (max a.val b.val) = _
  rw [min_eq_left hab.le, max_eq_right hab.le]

private def Bridge (c : (G r E).EdgeLabeling (Fin 2)) (a b : V r) : Prop :=
  ∃ z, ∃ h : (G r E).Adj a z, ∃ k : (G r E).Adj z b, c.get a z h ≠ c.get z b k

private theorem Bridge.symm {a b : V r} {c : (G r E).EdgeLabeling (Fin 2)} (h : Bridge c a b) :
    Bridge c b a := by
  obtain ⟨z, ha, hb, hd⟩ := h
  exact ⟨z, hb.symm, ha.symm, by
    rw [SimpleGraph.EdgeLabeling.get_comm z b hb.symm,
      SimpleGraph.EdgeLabeling.get_comm a z ha.symm]
    exact hd.symm⟩

private theorem left_marker (f : ℕ → Fin 3) {a z : V r} (ha : a.val ≤ r) (hj : j ≤ r)
    (hz : z.val = marker r a j) :
    ∃ h : (G r E).Adj a z, (paint r E f).get a z h = 0 := by
  have hgt : r + 2 < z.val := by rw [hz, marker]; omega
  refine ⟨adj.mpr (.inl ⟨by omega, .inr (.inr (.inr ⟨j, by omega, .inl hz⟩))⟩), ?_⟩
  rw [paint_get _ (by omega), tint, ite_eq_right ha.not_gt, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left ⟨j, hj, hz⟩]

private theorem terminal_bridge {a b : V r} {f : ℕ → Fin 3} (hf : ColProper f E)
    (ha : a.val ≤ r) (hb : b.val ≤ r) (hne : a ≠ b) : Bridge (paint r E f) a b := by
  by_cases hx : (bits r f a).1 = (bits r f b).1
  · by_cases hy : (bits r f a).2 = (bits r f b).2
    · have hfree := free_of_eq hf ha hb (fun h => hne (Fin.ext h)) (Prod.ext hx hy)
      let z : V r := ⟨marker r a b, marker_lt ha hb⟩
      have hz : z.val = marker r a b := rfl
      have hgt : r + 2 < z.val := by rw [hz, marker]; omega
      obtain ⟨h, hh⟩ := left_marker (E := E) f ha hb hz
      have h' : (G r E).Adj b z := adj.mpr (.inl ⟨by omega, .inr (.inr (.inr
        ⟨a, by omega, .inr ⟨hz, hfree.2.1, hfree.1, hfree.2.2.2, hfree.2.2.1⟩⟩))⟩)
      have hn : ¬∃ j, j ≤ r ∧ z.val = marker r b j := by
        rintro ⟨j, hj, hj'⟩
        exact hne (Fin.ext (marker_inj hb hj (hz.symm.trans hj')).1)
      refine ⟨z, h, h'.symm, ?_⟩
      rw [hh, SimpleGraph.EdgeLabeling.get_comm b z h'.symm, paint_get _ (by omega), tint,
        ite_eq_right hb.not_gt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hn]
      decide
    · refine ⟨hub r true, hub_adj a ha true, (hub_adj b hb true).symm, ?_⟩
      rw [SimpleGraph.EdgeLabeling.get_comm b _ (hub_adj b hb true).symm,
        paint_get _ (by change a.val < r + 2; omega), paint_get _ (by change b.val < r + 2; omega)]
      simpa [tint, hub, ha.not_gt, hb.not_gt] using hy
  · refine ⟨hub r false, hub_adj a ha false, (hub_adj b hb false).symm, ?_⟩
    rw [SimpleGraph.EdgeLabeling.get_comm b _ (hub_adj b hb false).symm,
      paint_get _ (by change a.val < r + 1; omega), paint_get _ (by change b.val < r + 1; omega)]
    simpa [tint, hub, ha.not_gt, hb.not_gt] using hx

private theorem core_bridge (f : ℕ → Fin 3) {a b : V r} (ha : a.val ≤ r) (hb : r < b.val)
    (hn : ¬(G r E).Adj a b) : Bridge (paint r E f) a b := by
  let z : V r := ⟨marker r a a, marker_lt ha ha⟩
  have hz : r < z.val := by change r < marker r a a; unfold marker; omega
  obtain ⟨h, hh⟩ := left_marker (E := E) (z := z) f ha ha rfl
  have hzb : z ≠ b := fun he => hn (he ▸ h)
  refine ⟨z, h, core_adj hz hb hzb, ?_⟩
  rw [hh]
  change (0 : Fin 2) ≠ tint r f (min z.val b.val) (max z.val b.val)
  rw [tint, ite_eq_left (lt_min hz hb)]
  decide

private theorem rainbow_of_proper (r : ℕ) {f : ℕ → Fin 3} (hf : ColProper f E) :
    RainbowConnectionTwoFeasible (target r E) := by
  refine ⟨paint r E f, (rainbow_iff _).mpr fun a b => ?_⟩
  by_cases h : a = b
  · exact .inl h
  by_cases he : (G r E).Adj a b
  · exact .inr (.inl he)
  right; right
  rcases le_or_gt a.val r with ha | ha <;> rcases le_or_gt b.val r with hb | hb
  · exact terminal_bridge hf ha hb h
  · exact core_bridge f ha hb he
  · exact (core_bridge f hb ha (fun h => he h.symm)).symm
  · exact (he (core_adj ha hb h)).elim

/-! ### Polynomial-time construction on bit strings -/

open Computability Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Word := List Bool

-- Indices are counted in unary by the loops. Arithmetic inside a loop uses binary payloads.
private def Number (a : Word → ℕ) : Prop := IsPolyTime fun x => encodeNat (a x)
private def Test (P : Word → Prop) : Prop := IsPolyTime fun x => yes (P x)

variable {a b : Word → ℕ} {P Q : Word → Prop}

private theorem Number.length {w : Word → Word} (h : IsPolyTime w) :
    Number fun x => (w x).length := h.comp polyLength

private theorem Number.const (n : ℕ) : Number fun _ => n := polyConst _

private theorem Number.add (ha : Number a) (hb : Number b) : Number fun x => a x + b x := by
  unfold Number at *
  simpa only [decode_encodeNat] using polyEncodeAdd ha hb

private theorem Number.mul (ha : Number a) (hb : Number b) : Number fun x => a x * b x := by
  unfold Number at *
  simpa only [decode_encodeNat] using polyEncodeMul ha hb

private theorem Number.lift (ha : Number a) : Number fun x => a (afterFrame x) :=
  polyAfterFrame.comp ha

private theorem test_of_bool {f : Word → Bool} (h : IsPolyTime f) (he : ∀ x, f x = true ↔ P x) :
    Test P := by
  have hfun : f = fun x => yes (P x) := funext fun x =>
    Bool.eq_iff_iff.mpr ((he x).trans yes_iff.symm)
  rw [hfun] at h
  exact h

private theorem Number.eq (ha : Number a) (hb : Number b) : Test fun x => a x = b x := by
  unfold Number at *
  exact test_of_bool (polyNatEq ha hb) fun x => by simp [decode_encodeNat]

private theorem Number.lt (ha : Number a) (hb : Number b) : Test fun x => a x < b x := by
  unfold Number at *
  exact test_of_bool (polyNatLt ha hb) fun x => by simp [decode_encodeNat]

private theorem Test.and (hp : Test P) (hq : Test Q) : Test fun x => P x ∧ Q x := by
  unfold Test at hp hq
  exact test_of_bool (IsPolyTime.combine Bool.and hp hq) fun x => by simp

private theorem Test.or (hp : Test P) (hq : Test Q) : Test fun x => P x ∨ Q x := by
  unfold Test at hp hq
  exact test_of_bool (IsPolyTime.combine Bool.or hp hq) fun x => by simp

private theorem Test.not (hp : Test P) : Test fun x => ¬P x := by
  unfold Test at hp
  exact test_of_bool (polyNotB hp) fun x => by simp [← Bool.not_eq_true]

-- Emit a bit for each successful test; the result is nonempty exactly when a witness exists.
private theorem bounded {n : Word → ℕ} {p : Word → ℕ → Prop}
    (hn : IsPolyTime fun x => List.replicate (n x) false)
    (hp : Test fun x => p (afterFrame x) (firstFrame x).length) :
    Test fun x => ∃ i, i < n x ∧ p x i := by
  unfold Test at hp
  have h := polyFlatMapRange (f := fun x i => if yes (p x i) then [true] else []) hn
    (polyIte hp (polyConst [true]) (polyConst []))
  refine test_of_bool (polyNotB (h.comp polyIsEmpty)) fun x => ?_
  simp [List.flatMap_eq_nil_iff, ← Bool.not_eq_true]

private theorem member {es : Word → Edges} {i j : Word → Word}
    (he : IsPolyTime fun x => bitEncode (es x)) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    Test fun x => ((i x).length, (j x).length) ∈ es x :=
  test_of_bool (UnaryGraph.polyMem (.length hi) (.length hj) he) fun _ => by simp

private theorem polyMarker {n : Word → ℕ} (hn : Number n) (ha : Number a) (hb : Number b) :
    Number fun x => marker (n x) (a x) (b x) :=
  (hn.add (.const 3)).add ((ha.mul (hn.add (.const 1))).add hb)

private theorem polyEmit {n : Word → ℕ} {es : Word → Edges} {i : Word → Word}
    (hw : IsPolyTime fun x => bitEncode (es x)) (hn : Number n)
    (hr : IsPolyTime fun x => List.replicate (n x + 1) false) (hi : IsPolyTime i) (hb : Number b) :
    Test fun x => Emit (n x) (es x) (i x).length (b x) := by
  have ha := Number.length hi
  refine (ha.lt hb).and ((hn.lt ha).or ((hb.eq (hn.add (.const 1))).or
    ((hb.eq (hn.add (.const 2))).or ?_)))
  apply bounded hr
  have hj := Number.length polyFirstFrame
  have he : IsPolyTime fun x => bitEncode (es (afterFrame x)) := polyAfterFrame.comp hw
  have hrow := polyAfterFrame.comp hi
  have hfree := (member he hrow polyFirstFrame).not.and (member he polyFirstFrame hrow).not
  exact (hb.lift.eq (polyMarker hn.lift ha.lift hj)).or
    ((hb.lift.eq (polyMarker hn.lift hj ha.lift)).and ((ha.lift.lt hn.lift).and
      ((hj.lt hn.lift).and hfree)))

private def bound (x : Word) := x.length + x.length
private def field (x : Word) := firstFrame (afterFrame (convF x))
private def sourceEdges (x : Word) : Edges := (bitDecode (field x)).getD []

private noncomputable def cell (x : Word) (i j : ℕ) : Word :=
  if yes (Emit (bound x) (sourceEdges x) i j) then delimit (bitEncode (i, j)) else []

private noncomputable def reduce (x : Word) : Word :=
  bitEncode (target (bound x) (sourceEdges x))

private theorem grid (x : Word) :
    reduce x = delimit (encodeNat (order (bound x))) ++
      (List.range (order (bound x))).flatMap fun i =>
        (List.range (order (bound x))).flatMap (cell x i) := by
  let L := List.range (order (bound x))
  let test (e : ℕ × ℕ) := yes (Emit (bound x) (sourceEdges x) e.1 e.2)
  have h (es : Edges) : bitEncode (es.filter test) = es.flatMap fun e => cell x e.1 e.2 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.filter_cons, ← ih]
      unfold cell
      split <;> rfl
  change delimit (encodeNat (order (bound x))) ++ bitEncode ((L.product L).filter test) = _
  simp only [h, L, List.product, List.flatMap_assoc, List.flatMap_map]

private theorem field_encodeE (n : ℕ) (es : Edges) :
    field (encodeE n es) = bitEncode (GraphColoring.Hardness.gad n es) := by
  rw [field, GraphColoring.Hardness.convF_encodeE]
  change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (GraphColoring.Hardness.gad n es)) ++ bitEncode (3 : ℕ)))) = _
  simp

-- Even on malformed SAT inputs, reduceCol returns a graph encoding. Its converted edge field
-- is therefore canonical, as required by UnaryGraph.polyMem.
private theorem polyReduce : IsPolyTime (reduce ∘ reduceCol) := by
  have hw : IsPolyTime fun x => bitEncode (sourceEdges (reduceCol x)) := by
    have hf : IsPolyTime field := (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
    convert isPolyTime_reduceCol.comp hf using 2 with x
    obtain ⟨n, es, hx, -⟩ := GraphColoring.Hardness.reduceCol_range x
    simp [hx, sourceEdges, field_encodeE]
  have hl := Number.length isPolyTime_reduceCol
  have hn : Number fun x => bound (reduceCol x) := hl.add hl
  have hr : IsPolyTime fun x => List.replicate (bound x + 1) false := by
    convert polySize (Polynomial.X + Polynomial.X + 1) using 2 with x
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rfl
  have ho : IsPolyTime fun x => List.replicate (order (bound x)) false := by
    let p : Polynomial ℕ := Polynomial.X + Polynomial.X
    convert polySize (p + Polynomial.C 3 + (p + 1) * (p + 1)) using 2 with x
    unfold p
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    rfl
  have size : Number fun x => order (bound (reduceCol x)) :=
    (hn.add (.const 3)).add ((hn.add (.const 1)).mul (hn.add (.const 1)))
  have horder : IsPolyTime fun x => List.replicate (order (bound (reduceCol x))) false :=
    isPolyTime_reduceCol.comp ho
  simp only [Function.comp_def, grid]
  unfold Number at size
  refine polyPack size (polyFlatMapRange horder ?_)
  refine polyFlatMapRange (n := fun x => order (bound (reduceCol (afterFrame x))))
    (f := fun x j => cell (reduceCol (afterFrame x)) (firstFrame x).length j)
    (polyAfterFrame.comp horder) ?_
  have row := polyAfterFrame.comp polyFirstFrame
  have hi := Number.length row
  have hj := Number.length polyFirstFrame
  have h := polyEmit (es := fun x => sourceEdges (reduceCol (afterFrame (afterFrame x))))
    ((polyAfterFrame.comp polyAfterFrame).comp hw) hn.lift.lift
    ((polyAfterFrame.comp polyAfterFrame).comp (isPolyTime_reduceCol.comp hr)) row hj
  unfold Test at h
  unfold Number at hi hj
  exact polyIte h ((polyPack hi hj).comp polyDelimit) (polyConst [])

private theorem correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = rainbowConnectionTwoDec (reduce (encodeE n es)) := by
  let gs := GraphColoring.Hardness.gad n es
  have hs : n + 3 * es.length ≤ bound (encodeE n es) := by
    -- Sum the contribution of the two unary terminators in each edge block.
    have hbits : es.length * 2 ≤ (edgeBits es).length := calc
      es.length * 2 = (es.map fun _ => (2 : ℕ)).sum := by simp
      _ ≤ (edgeBits es).length := by
        rw [edgeBits, List.length_flatMap]
        apply List.sum_le_sum
        intro e _
        simp
        omega
    simp only [bound, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hg : sourceEdges (encodeE n es) = gs := by simp [sourceEdges, field_encodeE, gs]
  have wf := GraphColoring.Hardness.wellFormed_target (n := n) (es := es)
    (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)
  have hgs : ∀ e ∈ gs, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨hu, hv, hne, -⟩ := wf.2 e he
    exact ⟨hu, hv, hne⟩
  rw [← GraphColoring.Hardness.graphColoringDec_target hb, Bool.eq_iff_iff, reduce, hg]
  simp only [GraphColoring.graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq, wf, true_and]
  change (edgeGraph (n + 3 * es.length) gs).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hgs]
  simp only [rainbowConnectionTwoDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed, true_and]
  exact ⟨fun ⟨_, hc⟩ => rainbow_of_proper _ hc, proper_of_rainbow fun e h =>
    ⟨(hgs e h).1.trans_le hs, (hgs e h).2.1.trans_le hs, (hgs e h).2.2⟩⟩

/-- **SAT reduces to RAINBOW CONNECTION NUMBER AT MOST 2.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Chakraborty, Fischer, Matsliah, and Yuster (2011). -/
public theorem satDec_polyManyOneRed_rainbowConnectionTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rainbowConnectionTwoDec := by
  refine ⟨reduce ∘ reduceCol, polyReduce, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact correct hb

end MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo
