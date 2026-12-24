/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# Hierarchic parallel scheduling belongs to NP

`precedenceConstrainedSchedulingHierarchicParallel_mem_NP` uses two interval tables
for the graph grammar and a row per task giving its position, start time and processor.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel

open PrecedenceConstrainedScheduling (Task Prec taskLength running
  PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le size_decodeNat_le)

private abbrev Inst := PrecedenceConstrainedSchedulingInstance
private abbrev Pair := ℕ × ℕ
private abbrev Row := Pair × Pair
private abbrev Cert := ℕ × List Row × List Pair × List Pair
private abbrev Bits := List Bool

private def has (E : List Pair) (x y : ℕ) := ∃ p ∈ E, p.1 = x ∧ p.2 = y

private theorem has_iff {E : List Pair} {x y : ℕ} : has E x y ↔ (x, y) ∈ E := by
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨_, h, rfl, rfl⟩

-- Compare all pairs straddling the cut, in both directions.
private def cut (E : List Pair) (R : List Row) (l m r k : ℕ) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, l ≤ a.1.2 → a.1.2 < m → m ≤ b.1.2 → b.1.2 < r →
    (has E a.1.1 b.1.1 ↔ k = 1) ∧ ¬has E b.1.1 a.1.1

private def graphStep (E : List Pair) (R : List Row) (G B : List Pair) (l r : ℕ) :=
  (l + 1 = r ∧ ∀ a ∈ R, ∀ b ∈ R, a.1.2 = l → b.1.2 = l → ¬has E a.1.1 b.1.1) ∨
  (∃ p ∈ G, p.1 = l ∧ has G p.2 r ∧ cut E R l p.2 r 1) ∨
  ∃ p ∈ G, ∃ q ∈ B, p.1 = l ∧ p.2 = q.1 ∧ has G q.2 r ∧
    cut E R l p.2 r 1 ∧ cut E R p.2 q.2 r 1

private def branchStep (E : List Pair) (R : List Row) (G B : List Pair) (l r : ℕ) :=
  has G l r ∨ ∃ p ∈ G, p.1 = l ∧ has B p.2 r ∧ cut E R l p.2 r 0

private def chart (E : List Pair) (R : List Row) (G B : List Pair) (n : ℕ) :=
  has G 0 n ∧
  (∀ p ∈ G, p.1 < p.2 ∧ graphStep E R G B p.1 p.2) ∧
  ∀ p ∈ B, p.1 < p.2 ∧ branchStep E R G B p.1 p.2

private def valid (i : Inst) (n : ℕ) (R : List Row) :=
  i.1.length = n ∧ (∀ l ∈ i.1, l = 1) ∧ 0 < i.2.1 ∧ 0 < i.2.2.2 ∧
  (∀ p ∈ i.2.2.1, p.1 < n ∧ p.2 < n ∧
    ∀ q ∈ i.2.2.1, p.2 = q.1 → has i.2.2.1 p.1 q.2) ∧
  (∃ a ∈ R, a.1.1 = 0) ∧
  ∀ a ∈ R, a.1.2 < n ∧ a.2.1 < i.2.2.2 ∧ a.2.2 < i.2.1 ∧
    (a.1.1 + 1 = n ∨ ∃ b ∈ R, a.1.1 + 1 = b.1.1) ∧
    ∀ b ∈ R, (a.1.2 = b.1.2 → a.1.1 = b.1.1) ∧
      (a.2.1 = b.2.1 → a.2.2 = b.2.2 → a.1.1 = b.1.1) ∧
      (has i.2.2.1 a.1.1 b.1.1 → a.2.1 < b.2.1)

private def accept (i : Inst) (w : Cert) :=
  valid i w.1 w.2.1 ∧ chart i.2.2.1 w.2.1 w.2.2.1 w.2.2.2 w.1

/-! ### Compiling the table checks -/

private structure ReadField {A D : Type} [BitstringEncoding A] [BitstringEncoding D]
    (f : A → D) where
  run : Bits → Bits
  time : IsPolyTime run
  spec : ∀ {s a}, bitDecode s = some a → bitDecode (run s) = some (f a)

private structure Judge {A : Type} [BitstringEncoding A] (P : A → Prop) where
  run : Bits → Bool
  time : IsPolyTime run
  spec : ∀ {s a}, bitDecode s = some a → (run s = true ↔ P a)

section Compiler

variable {A D F : Type} [BitstringEncoding A] [BitstringEncoding D] [BitstringEncoding F]
  {P Q : A → Prop} {f g : A → ℕ}

private def base : ReadField (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

private def literal (n : ℕ) : ReadField (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ => bitDecode_bitEncode _⟩

private def leftField {u : A → D × F} (v : ReadField u) : ReadField fun a => (u a).1 :=
  ⟨_, v.time.comp polyFirstFrame, fun h => (decode_pair_fields (v.spec h)).1⟩

private def rightField {u : A → D × F} (v : ReadField u) : ReadField fun a => (u a).2 :=
  ⟨_, v.time.comp polyAfterFrame, fun h => (decode_pair_fields (v.spec h)).2⟩

private theorem valSpec (u : ReadField f) {s a} (h : bitDecode s = some a) :
    decodeNat (u.run s) = f a := Option.some.inj (u.spec h)

private def less (u : ReadField f) (v : ReadField g) : Judge fun a => f a < g a :=
  ⟨_, polyNatLt u.time v.time, fun h => by simp [valSpec u h, valSpec v h]⟩

private def equal (u : ReadField f) (v : ReadField g) : Judge fun a => f a = g a :=
  ⟨_, polyNatEq u.time v.time, fun h => by simp [valSpec u h, valSpec v h]⟩

private def nextVal (u : ReadField f) (v : ReadField g) : Judge fun a => f a + 1 = g a :=
  ⟨_, polyNatAdd u.time (polyConst (bitEncode (1 : ℕ))) v.time, fun h => by
    rw [decide_eq_true_eq, valSpec u h, valSpec v h]
    rfl⟩

private def countVal {l : A → List D} (u : ReadField l) (v : ReadField g) :
    Judge fun a => (l a).length = g a :=
  ⟨_, polyFrameCountEq v.time u.time, fun h => by
    rw [frameCountEq_decode (u.spec h), valSpec v h, decide_eq_true_eq]⟩

private def neg (p : Judge P) : Judge fun a => ¬P a :=
  ⟨_, polyNotB p.time, fun h => by simp [← p.spec h]⟩

private def atMost (u : ReadField f) (v : ReadField g) : Judge fun a => f a ≤ g a :=
  ⟨_, (neg (less v u)).time, fun h => ((neg (less v u)).spec h).trans not_lt⟩

private def both (p : Judge P) (q : Judge Q) : Judge fun a => P a ∧ Q a :=
  ⟨_, p.time.combine Bool.and q.time, fun h =>
    Bool.and_eq_true_iff.trans (and_congr (p.spec h) (q.spec h))⟩

private def either (p : Judge P) (q : Judge Q) : Judge fun a => P a ∨ Q a :=
  ⟨_, p.time.combine Bool.or q.time, fun h =>
    Bool.or_eq_true_iff.trans (or_congr (p.spec h) (q.spec h))⟩

private def implies (p : Judge P) (q : Judge Q) : Judge fun a => P a → Q a :=
  ⟨_, (either (neg p) q).time, fun h =>
    ((either (neg p) q).spec h).trans imp_iff_not_or.symm⟩

private def equivTest (p : Judge P) (q : Judge Q) : Judge fun a => P a ↔ Q a :=
  ⟨_, (both (implies p q) (implies q p)).time, fun h =>
    ((both (implies p q) (implies q p)).spec h).trans iff_iff_implies_and_implies.symm⟩

private theorem pack {s t : Bits} {a : A} {d : D} (h : bitDecode s = some a)
    (k : bitDecode t = some d) : bitDecode (delimit s ++ t) = some (a, d) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, h, k]

variable {l : A → List D} {S : A → D → Prop}

private def each (u : ReadField l) (p : Judge fun z : A × D => S z.1 z.2) :
    Judge fun a => ∀ d ∈ l a, S a d := by
  classical
  refine ⟨_, polyAllF (P := fun s t => p.run (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp p.time) (base (A := A)).time u.time, ?_⟩
  intro s a h
  change allF _ s _ = true ↔ _
  rw [allF_decode (Q := fun d => decide (S a d)) (u.spec h) (fun t d k =>
    Bool.eq_iff_iff.mpr ((p.spec (pack h k)).trans decide_eq_true_iff.symm))]
  simp

private def existsIn (u : ReadField l) (p : Judge fun z : A × D => S z.1 z.2) :
    Judge fun a => ∃ d ∈ l a, S a d :=
  let q := neg (each (S := fun a d => ¬S a d) u (neg p))
  ⟨_, q.time, fun h => (q.spec h).trans (by simp)⟩

end Compiler

set_option maxHeartbeats 3000000 in
-- The checker elaborates nested scans over all task, edge and interval fields.
private def checker : Judge fun z : Inst × Cert => accept z.1 z.2 := by
  unfold accept valid chart graphStep branchStep cut has
  repeat' first
    | apply both | apply either | apply each | apply existsIn | apply neg
    | apply equivTest | apply implies | apply less | apply atMost
    | apply countVal | apply nextVal | apply equal
    | exact base | apply leftField | apply rightField | apply literal

/-! ### Decomposing intervals -/

variable {E G B : List (ℕ × ℕ)} {R : List ((ℕ × ℕ) × ℕ × ℕ)} {n l m r : ℕ}

private def fits (E : List Pair) (R : List Row) (l r : ℕ) (P : ℕ → ℕ → Prop) :=
  ∀ a ∈ R, ∀ b ∈ R, l ≤ a.1.2 → a.1.2 < r → l ≤ b.1.2 → b.1.2 < r →
    (has E a.1.1 b.1.1 ↔ P a.1.2 b.1.2)

private def joinAt (m k : ℕ) (P Q : ℕ → ℕ → Prop) (x y : ℕ) :=
  (x < m ∧ y < m ∧ P x y) ∨ (m ≤ x ∧ m ≤ y ∧ Q x y) ∨ (x < m ∧ m ≤ y ∧ k = 1)

private theorem splitFits (hl : l ≤ m) (hr : m ≤ r) (k : ℕ) (P Q : ℕ → ℕ → Prop) :
    fits E R l r (joinAt m k P Q) ↔ fits E R l m P ∧ fits E R m r Q ∧ cut E R l m r k := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb x y z w
      simpa [joinAt, y, w, not_le.mpr y, not_le.mpr w] using
        h a ha b hb x (y.trans_le hr) z (w.trans_le hr)
    · intro a ha b hb x y z w
      simpa [joinAt, x, z, not_lt.mpr x] using h a ha b hb (hl.trans x) y (hl.trans z) w
    · intro a ha b hb x y z w
      have f := h a ha b hb x (y.trans_le hr) (hl.trans z) w
      have g := h b hb a ha (hl.trans z) w x (y.trans_le hr)
      exact ⟨by simpa [joinAt, y, z, not_le.mpr y, not_lt.mpr z] using f,
        by simpa [joinAt, y, z, not_le.mpr y, not_lt.mpr z] using g⟩
  · rintro ⟨p,q,c⟩ a ha b hb x y z w
    unfold joinAt
    rcases lt_or_ge a.1.2 m with u | u <;> rcases lt_or_ge b.1.2 m with v | v
    · specialize p a ha b hb x u z v
      simpa [u,v,not_le.mpr u,not_le.mpr v] using p
    · specialize c a ha b hb x u v w
      simpa [u,v,not_le.mpr u,not_lt.mpr v] using c.1
    · specialize c b hb a ha z v u y
      simpa [u,v,not_lt.mpr u,not_le.mpr v] using c.2
    · specialize q a ha b hb u y v w
      simpa [u,v,not_lt.mpr u] using q

private theorem fits_congr {P Q : ℕ → ℕ → Prop}
    (h : ∀ x y, l ≤ x → x < r → l ≤ y → y < r → (P x y ↔ Q x y)) :
    fits E R l r P ↔ fits E R l r Q := by
  unfold fits
  constructor <;> intro u a ha b hb x y z w
  · exact (u a ha b hb x y z w).trans (h _ _ x y z w)
  · exact (u a ha b hb x y z w).trans (h _ _ x y z w).symm

private def shift (l : ℕ) (p : ℕ → ℕ → Bool) (x y : ℕ) :=
  p (x - l) (y - l) = true

private def goodG (E : List Pair) (R : List Row) (l r : ℕ) :=
  ∃ t : HPG, l + t.size = r ∧ fits E R l r (shift l t.before)

private def goodB (E : List Pair) (R : List Row) (l r : ℕ) :=
  ∃ t : Branches, l + t.size = r ∧ fits E R l r (shift l t.before)

mutual
private theorem graphFacts (t : HPG) :
    0 < t.size ∧ ∀ x y, t.before x y = true → x < t.size ∧ y < t.size := by
  cases t with
  | node => simp [HPG.size, HPG.before]
  | series a b =>
    obtain ⟨ha,_⟩ := graphFacts a
    obtain ⟨hb,h⟩ := graphFacts b
    simp only [HPG.size, HPG.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, fun x y => ?_⟩
    specialize h (x - a.size) (y - a.size)
    rintro ((h₁ | ⟨_,h₂⟩) | h₃)
    · omega
    · specialize h h₂
      omega
    · omega
  | diamond a b c =>
    obtain ⟨ha,_⟩ := graphFacts a
    obtain ⟨hb,h⟩ := branchFacts b
    obtain ⟨hc,j⟩ := graphFacts c
    simp only [HPG.size, HPG.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, fun x y => ?_⟩
    specialize h (x - a.size) (y - a.size)
    specialize j (x - (a.size + b.size)) (y - (a.size + b.size))
    rintro ((((h₁ | ⟨_,h₂⟩) | ⟨_,h₃⟩) | h₄) | h₅)
    · omega
    · specialize h h₂
      omega
    · specialize j h₃
      omega
    · omega
    · omega

private theorem branchFacts (t : Branches) :
    0 < t.size ∧ ∀ x y, t.before x y = true → x < t.size ∧ y < t.size := by
  cases t with
  | one a => simpa only [Branches.size, Branches.before] using graphFacts a
  | cons a b =>
    obtain ⟨ha,_⟩ := graphFacts a
    obtain ⟨hb,h⟩ := branchFacts b
    simp only [Branches.size, Branches.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, fun x y => ?_⟩
    specialize h (x - a.size) (y - a.size)
    rintro (h₁ | ⟨_,h₂⟩)
    · omega
    · specialize h h₂
      omega
end

private theorem nodeFits :
    fits E R l (l + 1) (shift l HPG.node.before) ↔
      ∀ a ∈ R, ∀ b ∈ R, a.1.2 = l → b.1.2 = l → ¬has E a.1.1 b.1.1 := by
  simp only [fits, shift, HPG.before, Bool.false_eq_true, iff_false]
  constructor
  · intro h a ha b hb x y
    exact h a ha b hb (by omega) (by omega) (by omega) (by omega)
  · intro h a ha b hb x y z w
    exact h a ha b hb (by omega) (by omega)

private theorem seriesFits (a b : HPG) (hm : l + a.size = m) (hr : m + b.size = r) :
    fits E R l r (shift l (HPG.series a b).before) ↔
      fits E R l m (shift l a.before) ∧ fits E R m r (shift m b.before) ∧ cut E R l m r 1 := by
  refine Iff.trans (fits_congr ?_) (splitFits (by omega) (by omega) _ _ _)
  intro x y hx hy hz hw
  subst m r
  simp only [shift, HPG.before, joinAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.sub_sub]
  grind (splits := 20)

private theorem consFits (a : HPG) (b : Branches) (hm : l + a.size = m)
    (hr : m + b.size = r) :
    fits E R l r (shift l (Branches.cons a b).before) ↔
      fits E R l m (shift l a.before) ∧ fits E R m r (shift m b.before) ∧ cut E R l m r 0 := by
  refine Iff.trans (fits_congr ?_) (splitFits (by omega) (by omega) _ _ _)
  intro x y hx hy hz hw
  subst m r
  simp only [shift, Branches.before, joinAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.sub_sub]
  grind (splits := 20)

private theorem diamondFits {j : ℕ} (a : HPG) (b : Branches) (c : HPG)
    (hm : l + a.size = m) (hj : m + b.size = j) (hr : j + c.size = r) :
    fits E R l r (shift l (HPG.diamond a b c).before) ↔
      fits E R l m (shift l a.before) ∧
      (fits E R m j (shift m b.before) ∧ fits E R j r (shift j c.before) ∧ cut E R m j r 1) ∧
      cut E R l m r 1 := by
  rw [← splitFits (show m ≤ j by omega) (show j ≤ r by omega),
    ← splitFits (show l ≤ m by omega) (show m ≤ r by omega)]
  apply fits_congr
  intro x y hx hy hz hw
  subst m j r
  have h := (branchFacts b).2 (x - (l + a.size)) (y - (l + a.size))
  simp only [shift, HPG.before, joinAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.sub_sub, Nat.add_assoc]
  grind (splits := 20)

private theorem chartSound (h : chart E R G B n) : goodG E R 0 n := by
  obtain ⟨root,gs,bs⟩ := h
  have all : ∀ d : ℕ, ∀ x y : ℕ, y - x ≤ d →
      ((x,y) ∈ G → goodG E R x y) ∧ ((x,y) ∈ B → goodB E R x y) := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      constructor
      · intro p
        have : x < y := (gs _ p).1
        omega
      · intro p
        have : x < y := (bs _ p).1
        omega
    | succ d ih =>
      intro x y hxy
      have g : (x,y) ∈ G → goodG E R x y := by
        intro p
        have step : graphStep E R G B x y := (gs _ p).2
        rcases step with ⟨rfl,h⟩ | ⟨⟨u,v⟩,hp,rfl,hq,hc⟩ |
          ⟨⟨u,v⟩,hp,⟨w,z⟩,hq,rfl,he,ht,hc,hd⟩
        · exact ⟨.node, by simp [HPG.size], nodeFits.mpr h⟩
        · have q : (v,y) ∈ G := has_iff.mp hq
          have h₁ : u < v := (gs _ hp).1
          have h₂ : v < y := (gs _ q).1
          obtain ⟨a,ha,fa⟩ := (ih u v (by omega)).1 hp
          obtain ⟨b,hb,fb⟩ := (ih v y (by omega)).1 q
          exact ⟨.series a b, by rw [HPG.size]; omega, (seriesFits a b ha hb).mpr ⟨fa,fb,hc⟩⟩
        · change v = w at he
          subst w
          have t : (z,y) ∈ G := has_iff.mp ht
          have h₁ : u < v := (gs _ hp).1
          have h₂ : v < z := (bs _ hq).1
          have h₃ : z < y := (gs _ t).1
          obtain ⟨a,ha,fa⟩ := (ih u v (by omega)).1 hp
          obtain ⟨b,hb,fb⟩ := (ih v z (by omega)).2 hq
          obtain ⟨c,ht,fc⟩ := (ih z y (by omega)).1 t
          exact ⟨.diamond a b c, by rw [HPG.size]; omega,
            (diamondFits a b c ha hb ht).mpr ⟨fa,⟨fb,fc,hd⟩,hc⟩⟩
      refine ⟨g, fun p => ?_⟩
      have step : branchStep E R G B x y := (bs _ p).2
      rcases step with h | ⟨⟨u,v⟩,hp,rfl,hq,hc⟩
      · obtain ⟨a,ha,fa⟩ := g (has_iff.mp h)
        exact ⟨.one a, by simpa only [Branches.size] using ha,
          by simpa only [Branches.before] using fa⟩
      · have q : (v,y) ∈ B := has_iff.mp hq
        have h₁ : u < v := (gs _ hp).1
        have h₂ : v < y := (bs _ q).1
        obtain ⟨a,ha,fa⟩ := (ih u v (by omega)).1 hp
        obtain ⟨b,hb,fb⟩ := (ih v y (by omega)).2 q
        exact ⟨.cons a b, by rw [Branches.size]; omega, (consFits a b ha hb).mpr ⟨fa,fb,hc⟩⟩
  exact (all n 0 n (by omega)).1 (has_iff.mp root)

open Classical in
private noncomputable def table (n : ℕ) (P : ℕ → ℕ → Prop) :=
  ((List.range (n + 1)) ×ˢ (List.range (n + 1))).filter fun p => decide (P p.1 p.2)

private theorem inTable {P : ℕ → ℕ → Prop} :
    (l,r) ∈ table n P ↔ l ≤ n ∧ r ≤ n ∧ P l r := by
  simp [table, and_assoc]

private theorem chartComplete (h : goodG E R 0 n) :
    chart E R (table n (goodG E R)) (table n (goodB E R)) n := by
  refine ⟨has_iff.mpr (inTable.mpr ⟨by omega, le_rfl, h⟩), ?_, ?_⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,t,ht,ft⟩ := inTable.mp hp
    have pos := (graphFacts t).1
    refine ⟨show x < y by omega, ?_⟩
    cases t with
    | node =>
      rw [HPG.size] at ht
      subst y
      exact .inl ⟨rfl,nodeFits.mp ft⟩
    | series a b =>
      rw [HPG.size] at ht
      have hb : x + a.size + b.size = y := by omega
      obtain ⟨fa,fb,hc⟩ := (seriesFits a b rfl hb).mp ft
      exact .inr (.inl ⟨(x,x+a.size), inTable.mpr ⟨hx,by omega,a,rfl,fa⟩, rfl,
        has_iff.mpr (inTable.mpr ⟨by dsimp; omega,hy,b,hb,fb⟩),hc⟩)
    | diamond a b c =>
      rw [HPG.size] at ht
      have hc : x + a.size + b.size + c.size = y := by omega
      obtain ⟨fa,⟨fb,fc,hd⟩,he⟩ := (diamondFits a b c rfl rfl hc).mp ft
      exact .inr (.inr ⟨(x,x+a.size),
        inTable.mpr ⟨hx,by omega,a,rfl,fa⟩,(x+a.size,x+a.size+b.size),
        inTable.mpr ⟨by omega,by omega,b,rfl,fb⟩,
        rfl,rfl,has_iff.mpr (inTable.mpr ⟨by dsimp; omega,hy,c,hc,fc⟩),he,hd⟩)
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,t,ht,ft⟩ := inTable.mp hp
    have pos := (branchFacts t).1
    refine ⟨show x < y by omega, ?_⟩
    cases t with
    | one a =>
      rw [Branches.size] at ht
      simp only [Branches.before] at ft
      exact .inl (has_iff.mpr (inTable.mpr ⟨hx,hy,a,ht,ft⟩))
    | cons a b =>
      rw [Branches.size] at ht
      have hb : x + a.size + b.size = y := by omega
      obtain ⟨fa,fb,hc⟩ := (consFits a b rfl hb).mp ft
      exact .inr ⟨(x,x+a.size),inTable.mpr ⟨hx,by omega,a,rfl,fa⟩,rfl,
        has_iff.mpr (inTable.mpr ⟨by dsimp; omega,hy,b,hb,fb⟩),hc⟩

/-! ### From rows to a schedule -/

private theorem unitTime {i : Inst} (h : ∀ l ∈ i.1, l = 1) (a : Task i) :
    taskLength i a = 1 := h _ (List.get_mem _ _)

private theorem sound {i : Inst} {w : Cert} (h : accept i w) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨⟨hn,hu,hm,hd,he,hz,rows⟩,hc⟩ := h
  obtain ⟨t,ht,ft⟩ := chartSound hc
  have hs : t.size = w.1 := by omega
  have cover : ∀ k : ℕ, k < w.1 → ∃ a ∈ w.2.1, a.1.1 = k := by
    intro k
    induction k with
    | zero => exact fun _ => hz
    | succ k ih =>
      intro hk
      obtain ⟨a,ha,ea⟩ := ih (by omega)
      rcases (rows a ha).2.2.2.1 with hlast | ⟨b,hb,eb⟩
      · omega
      · exact ⟨b,hb,by omega⟩
  choose f hf ef using fun a : Task i => cover a.val (hn ▸ a.isLt)
  have info (a : Task i) := rows (f a) (hf a)
  have pair (a b : Task i) := (info a).2.2.2.2 (f b) (hf b)
  have edge (a b : Task i) : has i.2.2.1 (f a).1.1 (f b).1.1 ↔ Prec i a b := by
    rw [has_iff, ef, ef]
    rfl
  have inc (a b : Task i) (p : Prec i a b) : (f a).2.1 < (f b).2.1 :=
    (pair a b).2.2 ((edge a b).mpr p)
  let pos : Task i → Fin t.size := fun a => ⟨(f a).1.2, hs.symm ▸ (info a).1⟩
  have bij : Function.Bijective pos := by
    refine (Fintype.bijective_iff_injective_and_card pos).mpr
      ⟨?_, by simp [PrecedenceConstrainedScheduling.Task, hn, hs]⟩
    intro a b h
    exact Fin.ext ((ef a).symm.trans (((pair a b).1 (congrArg Fin.val h)).trans (ef b)))
  refine ⟨⟨⟨hu,hm,?_,?_,hd⟩,⟨t,Equiv.ofBijective pos bij,?_⟩⟩,
    fun a => (f a).2.1, ?_, ?_, ?_⟩
  · intro p hp
    rw [hn]
    exact ⟨(he p hp).1,(he p hp).2.1⟩
  · exact { irrefl := fun a ha => (lt_irrefl _) (inc a a ha)
            trans := fun a b c hab hbc =>
              has_iff.mp ((he (a.val,b.val) hab).2.2 (b.val,c.val) hbc rfl) }
  · intro a b
    have hh := ft _ (hf a) _ (hf b) (Nat.zero_le _) (info a).1 (Nat.zero_le _) (info b).1
    simp only [shift, Nat.sub_zero] at hh
    exact (edge a b).symm.trans hh
  · intro u
    let S := running i (fun a => (f a).2.1) u
    let cpu : S → Fin i.2.1 := fun a => ⟨(f a.val).2.2,(info a.val).2.2.1⟩
    have time (a : S) : (f a.val).2.1 = u := by
      have hh := (Finset.mem_filter.mp a.property).2
      rw [unitTime hu] at hh
      dsimp only at hh
      omega
    have inj : Function.Injective cpu := by
      intro a b h
      have eq := (pair a.val b.val).2.1 ((time a).trans (time b).symm) (congrArg Fin.val h)
      rw [ef,ef] at eq
      exact Subtype.ext (Fin.ext eq)
    simpa [S] using Fintype.card_le_of_injective cpu inj
  · intro a
    rw [unitTime hu]
    exact (info a).2.1
  · intro a b p
    rw [unitTime hu]
    exact inc a b p

private theorem allocate {i : Inst} (hu : ∀ l ∈ i.1, l = 1) {s : Task i → ℕ}
    (cap : ∀ u, (running i s u).card ≤ i.2.1) :
    ∃ cpu : Task i → Fin i.2.1, ∀ a b, s a = s b → cpu a = cpu b → a = b := by
  have emb (u : ℕ) : Nonempty (↥(running i s u) ↪ Fin i.2.1) :=
    Function.Embedding.nonempty_of_card_le (by simpa using cap u)
  let f (u : ℕ) := Classical.choice (emb u)
  have mem (a : Task i) : a ∈ running i s (s a) := by
    simp [running, unitTime hu]
  refine ⟨fun a => f (s a) ⟨a,mem a⟩, fun a b e => ?_⟩
  have aux (x y : ℕ) (hx : a ∈ running i s x) (hy : b ∈ running i s y) (eq : x = y)
      (he : f x ⟨a,hx⟩ = f y ⟨b,hy⟩) : a = b := by
    subst y
    exact congrArg Subtype.val ((f x).injective he)
  exact aux _ _ (mem a) (mem b) e

private theorem makeRows {i : Inst} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingFeasible i) :
    ∃ R : List Row, valid i i.1.length R ∧ goodG i.2.2.1 R 0 i.1.length ∧
      R.length = i.1.length ∧ ∀ a ∈ R, a.1.1 < i.1.length := by
  obtain ⟨⟨hu,hm,hp,ho,hd⟩,t,e,he⟩ := hw
  obtain ⟨s,cap,dead,inc⟩ := hf
  obtain ⟨cpu,inj⟩ := allocate hu cap
  have hn : i.1.length = t.size := by
    simpa [PrecedenceConstrainedScheduling.Task] using Fintype.card_congr e
  have pos := (graphFacts t).1
  let row : Task i → Row := fun a => ((a.val,(e a).val),s a,(cpu a).val)
  have mem (a : Task i) : row a ∈ List.ofFn row := List.mem_ofFn.mpr ⟨a,rfl⟩
  refine ⟨List.ofFn row, ?_, ⟨t,by omega,?_⟩, List.length_ofFn, ?_⟩
  · refine ⟨rfl,hu,hm,hd,?_,⟨_,mem ⟨0,by omega⟩,rfl⟩,?_⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := hp _ hab
      refine ⟨ha,hb,?_⟩
      rintro ⟨c,d⟩ hcd eq
      change b = c at eq
      subst c
      exact has_iff.mpr (ho.trans (⟨a,ha⟩ : Task i) ⟨b,hb⟩ ⟨d,(hp _ hcd).2⟩ hab hcd)
    · intro r hr
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hr
      have h := dead a
      rw [unitTime hu] at h
      refine ⟨hn.symm ▸ (e a).isLt,h,(cpu a).isLt,?_,?_⟩
      · by_cases ha : a.val + 1 = i.1.length
        · exact .inl ha
        · exact .inr ⟨_,mem ⟨a.val+1,by omega⟩,rfl⟩
      · intro r hr
        obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hr
        refine ⟨fun h => congrArg Fin.val (e.injective (Fin.ext h)),
          fun h k => congrArg Fin.val (inj a b h (Fin.ext k)), fun h => ?_⟩
        have hh := inc a b (has_iff.mp h)
        rw [unitTime hu] at hh
        exact hh
  · intro r hr q hq _ _ _ _
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hq
    simp only [row, has_iff, shift, Nat.sub_zero]
    exact he a b
  · intro r hr
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hr
    exact a.isLt

/-! ### Certificate length -/

private theorem pairLen {A D : Type} [BitstringEncoding A] [BitstringEncoding D] (a : A) (d : D) :
    (bitEncode (a,d)).length = 2 * (bitEncode a).length + 1 + (bitEncode d).length := by
  change (delimit (bitEncode a) ++ bitEncode d).length = _
  rw [List.length_append, length_delimit]

private theorem small {a b : ℕ} (h : a ≤ b) : a.size ≤ b :=
  Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)

private theorem tableLen (P : ℕ → ℕ → Prop) {d : ℕ} (h : n ≤ d) :
    (bitEncode (table n P)).length ≤ (d + 1) * (d + 1) * (2 * (3 * d + 1) + 1) := by
  have count : (table n P).length ≤ (d + 1) * (d + 1) := by
    unfold table
    refine (List.length_filter_le ..).trans ?_
    simp only [List.length_product, List.length_range]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine (length_encode_list_le (3 * d + 1) _ ?_).trans (Nat.mul_le_mul_right _ count)
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb,_⟩ := inTable.mp hab
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only
  have := small ha
  have := small hb
  omega

private theorem inputBounds {x : Bits} {i : Inst} (h : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨ls,m,es,d⟩ := i
  obtain ⟨p,q,rfl,hp,hq⟩ := decoded_pair_parts h
  obtain ⟨a,b,rfl,ha,hb⟩ := decoded_pair_parts hq
  obtain ⟨c,e,rfl,_,he⟩ := decoded_pair_parts hb
  have hm : decodeNat a = m := Option.some.inj ha
  have hd : decodeNat e = d := Option.some.inj he
  have h₁ := size_decodeNat_le a
  have h₂ := size_decodeNat_le e
  rw [hm] at h₁
  rw [hd] at h₂
  have := decoded_list_length_le hp
  simp only [List.length_append, length_delimit]
  omega

private def budget {A : Type} [Semiring A] (d : A) :=
  2 * d + 1 + (2 * (d * (2 * (9 * d + 7) + 1)) + 1 +
    (3 * ((d + 1) * (d + 1) * (2 * (3 * d + 1) + 1)) + 1))

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : PrecedenceConstrainedSchedulingFeasible i) :
    ∃ w : Cert, accept i w ∧ (bitEncode w).length ≤ budget x.length := by
  obtain ⟨rows,hv,hg,hl,hi⟩ := makeRows hw hf
  obtain ⟨hn,hm,hd⟩ := inputBounds hx
  let g := goodG i.2.2.1 rows
  let b := goodB i.2.2.1 rows
  refine ⟨(i.1.length,rows,table i.1.length g,table i.1.length b),⟨hv,chartComplete hg⟩,?_⟩
  have hrow (a : Row) (ha : a ∈ rows) : (bitEncode a).length ≤ 9 * x.length + 7 := by
    obtain ⟨hp,ht,hc,_⟩ := hv.2.2.2.2.2.2 a ha
    have h₁ := small (hi a ha).le
    have h₂ := small hp.le
    have h₃ := Nat.size_le_size ht.le
    have h₄ := Nat.size_le_size hc.le
    rw [pairLen a.1 a.2, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hr := (length_encode_list_le _ rows hrow).trans
    (Nat.mul_le_mul_right _ (hl.le.trans hn))
  have h₁ := tableLen g hn
  have h₂ := tableLen b hn
  have h₃ := small hn
  rw [pairLen, pairLen, pairLen, BinaryNatEncoding.length_bitEncode]
  unfold budget
  omega

/-! ### Checking raw inputs -/

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) z.1).isSome && (bitDecode (α := Cert) z.2).isSome &&
    checker.run (delimit z.1 ++ z.2)

private theorem fast : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have input := polyFirstFrame.comp unframe
  have witness := polyAfterFrame.comp unframe
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have pairs := polyDecodable_list pair
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list nat)
    (polyDecodable_prod nat (polyDecodable_prod pairs nat))
  have hw : PolyDecodable Cert := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod pair pair))
      (polyDecodable_prod pairs pairs))
  have decoded := (hi _ input).combine Bool.and (hw _ witness)
  refine polyFromRaw (decoded.combine Bool.and ((polyPack input witness).comp checker.time)) ?_
  rintro ⟨x,y⟩
  simp only [verify, Function.comp_apply,
    show bitEncode (x,y) = delimit (bitEncode x) ++ bitEncode y from rfl,
    firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]

private theorem verifySpec {x y : Bits} {i : Inst} {w : Cert}
    (hx : bitDecode x = some i) (hy : bitDecode y = some w) :
    verify (x,y) = true ↔ accept i w := by
  simp only [verify, hx, hy, Option.isSome_some, Bool.true_and]
  exact checker.spec (pack hx hy)

end Helpers

open BitstringEncoding

/-- **PRECEDENCE CONSTRAINED SCHEDULING for hierarchic parallel graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSchedulingHierarchicParallel_mem_NP :
    precedenceConstrainedSchedulingHierarchicParallelDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨budget Polynomial.X, verify, fast, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [precedenceConstrainedSchedulingHierarchicParallelDec, hx, verify]
  | some i =>
    simp only [precedenceConstrainedSchedulingHierarchicParallelDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw,hf⟩
      obtain ⟨w,ha,hl⟩ := complete hx hw hf
      exact ⟨bitEncode w, by simpa [budget] using hl,
        (verifySpec hx (bitDecode_bitEncode w)).mpr ha⟩
    · rintro ⟨y,_,hy⟩
      cases h : bitDecode (α := Cert) y with
      | none => simp [verify, h] at hy
      | some w => exact sound ((verifySpec hx h).mp hy)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel
