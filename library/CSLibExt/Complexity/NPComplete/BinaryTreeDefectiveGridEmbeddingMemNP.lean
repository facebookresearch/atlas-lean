/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbeddingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.Preimage

/-!
# EMBEDDING BINARY TREES IN A DEFECTIVE GRID belongs to NP

The decision problem `binaryTreeDefectiveGridEmbeddingDec` belongs to `Cslib.Complexity.NP`.
It asks whether a tree in which each vertex has degree one or three admits a crossing-free
embedding in a rectangular grid with specified faulty points and segments. The language
uses the bitstring encoding of `BinaryTreeDefectiveGridEmbeddingInstance` and rejects both
undecodable strings and malformed instances.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Bits := List Bool
private abbrev I := BinaryTreeDefectiveGridEmbeddingInstance
private abbrev Point := ℕ × ℕ
private abbrev Cert := List Point × List (List Point)

/- ### Iterating over positions of decoded lists

`R` relates a raw context to its mathematical value. Extending it by a bounded index
introduces a dependent pair, so a test can use the actual `Fin` index of an entry.
-/

section

variable {A B C : Type} [BitstringEncoding B] [BitstringEncoding C]
  {R : Bits → A → Prop} {n : A → ℕ} {P Q : A → Prop}

private def Sees (R : Bits → A → Prop) (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, R s a → bitDecode (g s) = some (f a)

private def Tests (R : Bits → A → Prop) (P : A → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s a, R s a → (t s = true ↔ P a)

private def Count (R : Bits → A → Prop) (n : A → ℕ) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s a, R s a → (g s).length = n a

private def push (R : Bits → A → Prop) (n : A → ℕ) (s : Bits) (z : Σ a, Fin (n a)) :=
  R (afterFrame s) z.1 ∧ (firstFrame s).length = z.2.val

private theorem Sees.up {f : A → B} (h : Sees R f) :
    Sees (push R n) (fun z => f z.1) := by
  obtain ⟨_, p, e⟩ := h
  exact ⟨_, polyAfterFrame.comp p, fun _ _ k => e _ _ k.1⟩

private theorem Sees.left {f : A → B × C} (h : Sees R f) : Sees R fun a => (f a).1 := by
  obtain ⟨_, p, e⟩ := h
  exact ⟨_, p.comp polyFirstFrame, fun _ _ k => (decode_pair_fields (e _ _ k)).1⟩

private theorem Sees.right {f : A → B × C} (h : Sees R f) : Sees R fun a => (f a).2 := by
  obtain ⟨_, p, e⟩ := h
  exact ⟨_, p.comp polyAfterFrame, fun _ _ k => (decode_pair_fields (e _ _ k)).2⟩

private theorem Sees.const (b : B) : Sees R fun _ => b :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Sees.count {l : A → List B} (h : Sees R l) : Count R fun a => (l a).length := by
  obtain ⟨g, p, e⟩ := h
  refine ⟨_, p.comp (show IsPolyTime FrameMap.frameMarks from polyScan _ _ _), fun s a ha => ?_⟩
  have h : (undelimitBlocks (g s)).bind (List.mapM bitDecode) = some (l a) := e s a ha
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  simp only [Function.comp_apply, blocks_decode_sound hb, FrameMap.frameMarks_frames,
    List.length_replicate, length_eq_of_mapM_eq_some _ hm]

-- Unary counts, unlike arbitrary readable naturals, are safe bounds for a loop.
-- `UnaryNat` also lets us use them as binary frame addresses.
private theorem Count.read (h : Count R n) : Sees R n := by
  obtain ⟨g, p, e⟩ := h
  refine ⟨_, p.comp (g := fun u : Bits => bitEncode u.length) ?_, fun s a ha => by
    simp only [Function.comp_apply, e s a ha, bitDecode_bitEncode]⟩
  open Cslib.Complexity in
    refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
      (gX := fun _ => Karp.EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      (fun u => bitEncode u.length) (Polynomial.C 710 * Polynomial.X + Polynomial.C 306)
      rfl fun u => ?_
  obtain ⟨v, S, ht, ho, -⟩ := UnaryNat.run_raw u.length [] false
    (Function.update (fun _ => []) .A (u.map fun _ => Cslib.Complexity.Karp.EmitSS.U))
    (by simp [TM2Program.cnt]) rfl rfl rfl rfl
  exact ⟨v, S, by simpa using ht, by simpa using ho⟩

private theorem index : Sees (push R n) (fun z => z.2.val) :=
  Count.read ⟨_, polyFirstFrame, fun _ _ k => k.2⟩

private theorem Count.all {P : ∀ a, Fin (n a) → Prop} (h : Count R n)
    (t : Tests (push R n) fun z => P z.1 z.2) : Tests R fun a => ∀ j, P a j := by
  obtain ⟨g, p, e⟩ := h
  obtain ⟨u, q, d⟩ := t
  -- Tabulate one bit per failing position. No bits means that every position passed.
  let bad (i s : Bits) : Bits := if u (delimit i ++ s) then [] else [false]
  have hbad : IsPolyTime fun s => bad (firstFrame s) (afterFrame s) :=
    polyIte ((polyPack polyFirstFrame polyAfterFrame).comp q) (polyConst []) (polyConst [false])
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, (polyTabulate (f := bad) p hid hbad).comp polyIsEmpty, fun s a ha => ?_⟩
  simp only [Function.comp_apply, List.isEmpty_iff, List.flatMap_eq_nil_iff, List.mem_range,
    e s a ha, bad, id_eq, ite_eq_left_iff, List.cons_ne_nil, imp_false, not_not]
  rw [Fin.forall_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  exact d _ ⟨a, ⟨i, hi⟩⟩ (by simp [push, ha])

private theorem Tests.congr (h : Tests R P) (he : ∀ a, P a ↔ Q a) : Tests R Q :=
  (funext fun a => propext (he a) : P = Q) ▸ h

private theorem Tests.and (h : Tests R P) (k : Tests R Q) : Tests R fun a => P a ∧ Q a := by
  obtain ⟨_, p, e⟩ := h
  obtain ⟨_, q, d⟩ := k
  exact ⟨_, combine Bool.and p q, fun _ _ ha => Bool.and_eq_true_iff.trans
    (and_congr (e _ _ ha) (d _ _ ha))⟩

private theorem Tests.not (h : Tests R P) : Tests R fun a => ¬ P a := by
  obtain ⟨_, p, e⟩ := h
  exact ⟨_, polyNotB p, fun _ _ ha => by simp [← e _ _ ha]⟩

private theorem Tests.or (h : Tests R P) (k : Tests R Q) : Tests R fun a => P a ∨ Q a := by
  obtain ⟨_, p, e⟩ := h
  obtain ⟨_, q, d⟩ := k
  exact ⟨_, combine Bool.or p q, fun _ _ ha => Bool.or_eq_true_iff.trans
    (or_congr (e _ _ ha) (d _ _ ha))⟩

private theorem Tests.imp (h : Tests R P) (k : Tests R Q) : Tests R fun a => P a → Q a :=
  (h.not.or k).congr fun _ => imp_iff_not_or.symm

private theorem Tests.iff (h : Tests R P) (k : Tests R Q) : Tests R fun a => P a ↔ Q a :=
  ((h.imp k).and (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem Count.ex {P : ∀ a, Fin (n a) → Prop} (h : Count R n)
    (t : Tests (push R n) fun z => P z.1 z.2) : Tests R fun a => ∃ j, P a j :=
  (h.all (P := fun a j => ¬ P a j) t.not).not.congr fun _ => by simp

variable {f g : A → ℕ}

private theorem Sees.num (h : Sees R f) :
    ∃ u : Bits → Bits, IsPolyTime u ∧ ∀ s a, R s a → decodeNat (u s) = f a := by
  obtain ⟨_, p, e⟩ := h
  exact ⟨_, p, fun _ _ k => Option.some.inj (e _ _ k)⟩

private theorem Sees.lt (h : Sees R f) (k : Sees R g) : Tests R fun a => f a < g a := by
  obtain ⟨_, p, e⟩ := h.num
  obtain ⟨_, q, d⟩ := k.num
  exact ⟨_, polyNatLt p q, fun _ _ ha => by simp [e _ _ ha, d _ _ ha]⟩

private theorem Sees.eq (h : Sees R f) (k : Sees R g) : Tests R fun a => f a = g a := by
  obtain ⟨_, p, e⟩ := h.num
  obtain ⟨_, q, d⟩ := k.num
  exact ⟨_, polyNatEq p q, fun _ _ ha => by simp [e _ _ ha, d _ _ ha]⟩

private theorem Sees.succ (h : Sees R f) : Sees R fun a => f a + 1 := by
  obtain ⟨_, p, e⟩ := h.num
  refine ⟨_, polyEncodeAdd p (polyConst (encodeNat 1)), fun _ _ ha => ?_⟩
  rw [e _ _ ha, decode_encodeNat]
  exact bitDecode_bitEncode _

private theorem Sees.atD {l : A → List B} (h : Sees R l) (k : Sees R f) (b : B) :
    Sees R fun a => (l a).getD (f a) b := by
  obtain ⟨u, p, e⟩ := h
  obtain ⟨v, q, d⟩ := k.num
  refine ⟨_, polyIte (polyFrameLt q p) (polyFrameAt q p) (polyConst (bitEncode b)),
    fun s a ha => ?_⟩
  simp only [frameLt_decode (e s a ha), ← d s a ha]
  split
  · rename_i hlt
    have ht := of_decide_eq_true hlt
    simpa [List.getD, ht] using frameAt_decode (e s a ha) ht
  · rename_i hn
    simp [List.getD, List.getElem?_eq_none (not_lt.mp (by simpa using hn)), bitDecode_bitEncode]

private theorem Sees.entry [Inhabited B] {l : A → List B} (h : Sees R l)
    {j : ∀ a, Fin (l a).length} (k : Sees R fun a => (j a).val) :
    Sees R fun a => (l a).get (j a) := by
  simpa [List.getD] using h.atD k default

private theorem Sees.pointEq {x y : A → Point} (h : Sees R x) (k : Sees R y) :
    Tests R fun a => x a = y a :=
  ((h.left.eq k.left).and (h.right.eq k.right)).congr fun _ => Prod.ext_iff.symm

end

section

variable {A B : Type} [BitstringEncoding B] [Inhabited B] {R : Bits → A → Prop}
  {n : A → ℕ} {l : A → List B}

private theorem Count.up (h : Count R n) {m : A → ℕ} :
    Count (push R m) fun z => n z.1 := by
  obtain ⟨_, p, e⟩ := h
  exact ⟨_, polyAfterFrame.comp p, fun _ _ k => e _ _ k.1⟩

private theorem Sees.current (h : Sees R l) :
    Sees (push R fun a => (l a).length) (fun z => (l z.1).get z.2) :=
  (h.up (n := fun a => (l a).length)).entry (j := fun z => z.2) index

omit [Inhabited B] in
private theorem Sees.each {P : A → B → Prop} (h : Sees R l)
    (k : Tests (push R fun a => (l a).length) fun z => P z.1 ((l z.1).get z.2)) :
    Tests R fun a => ∀ b ∈ l a, P a b :=
  (h.count.all (P := fun a j => P a ((l a).get j)) k).congr fun _ =>
    List.forall_mem_iff_get.symm

omit [Inhabited B] in
private theorem Sees.pair {C : Type} [BitstringEncoding C] {x : A → B} {y : A → C}
    (h : Sees R x) (k : Sees R y) : Sees R fun a => (x a, y a) := by
  obtain ⟨_, p, e⟩ := h
  obtain ⟨_, q, d⟩ := k
  exact ⟨_, polyPack p q, fun _ _ ha => by
    simp [bitDecode_prod_eq, undelimit_delimit, e _ _ ha, d _ _ ha]⟩

private def Comparable (B : Type) [BitstringEncoding B] : Prop :=
  ∀ {X : Type} {S : Bits → X → Prop} {f g : X → B}, Sees S f → Sees S g →
    Tests S fun x => f x = g x

private theorem pointCmp : Comparable Point := fun h k => h.pointEq k

private theorem segCmp : Comparable (Point × Point) := fun h k =>
  ((h.left.pointEq k.left).and (h.right.pointEq k.right)).congr fun _ => Prod.ext_iff.symm

private theorem Sees.mem {f : A → B} (h : Sees R f) (k : Sees R l) (cmp : Comparable B) :
    Tests R fun a => f a ∈ l a := by
  have t := k.each (P := fun a b => ¬ f a = b) (cmp h.up k.current).not
  exact t.not.congr fun a => by simp

private theorem Sees.nodup (h : Sees R l) (cmp : Comparable B) :
    Tests R fun a => (l a).Nodup := by
  simp only [List.nodup_iff_injective_get, Function.Injective]
  apply h.count.all
  apply h.up.count.all
  exact (cmp h.current.up h.up.current).imp ((index.up.eq index).congr fun _ => Fin.val_inj)

end

/- ### The degree and grid restrictions -/

private def Degrees (n : ℕ) (es : List Point) : Prop :=
  ∀ v : Fin n, ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v).ncard = 1 ∨
    ((Cslib.Complexity.Karp.edgeGraph n es).neighborSet v).ncard = 3

private def Grid (i : I) : Prop :=
  0 < rows i ∧ 0 < cols i ∧ (∀ row ∈ i.2.1, row.length = cols i) ∧ i.2.2.Nodup ∧
    ∀ s ∈ i.2.2, s.2.1 < rows i ∧ s.2.2 < cols i ∧
      (s.2 = (s.1.1, s.1.2 + 1) ∨ s.2 = (s.1.1 + 1, s.1.2))

private def Step (i : I) (p q : Point) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 ∨
    (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1) ∧
  ¬ (i.2.1.getD p.1 []).getD p.2 false = true ∧
  ¬ (i.2.1.getD q.1 []).getD q.2 false = true ∧
  ¬ ((p, q) ∈ i.2.2 ∨ (q, p) ∈ i.2.2)

section

variable {A : Type} {R : Bits → A → Prop} {i : A → I} {n : A → ℕ} {es : A → List Point}

private theorem finEq {x y : ∀ a, Fin (n a)} (h : Sees R fun a => (x a).val)
    (k : Sees R fun a => (y a).val) : Tests R fun a => x a = y a :=
  (h.eq k).congr fun _ => Fin.val_inj

private theorem adj {x y : ∀ a, Fin (n a)} (e : Sees R es) (h : Sees R fun a => (x a).val)
    (k : Sees R fun a => (y a).val) :
    Tests R fun a => (Cslib.Complexity.Karp.edgeGraph (n a) (es a)).Adj (x a) (y a) :=
  (finEq h k).not.and (((h.pair k).mem e pointCmp).or ((k.pair h).mem e pointCmp))

private theorem degrees (c : Count R n) (e : Sees R es) :
    Tests R fun a => Degrees (n a) (es a) := by
  simp only [Degrees, Set.ncard_eq_one, Set.ncard_eq_three, Set.ext_iff,
    SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, Set.mem_insert_iff]
  apply c.all
  apply Tests.or
  · apply c.up.ex
    apply c.up.up.all
    exact (adj e.up.up.up index.up.up index).iff (finEq index index.up)
  · apply c.up.ex
    apply c.up.up.ex
    apply c.up.up.up.ex
    refine (finEq index.up.up index.up).not.and ((finEq index.up.up index).not.and
      ((finEq index.up index).not.and ?_))
    apply c.up.up.up.up.all
    exact (adj e.up.up.up.up.up index.up.up.up.up index).iff
      ((finEq index index.up.up.up).or ((finEq index index.up.up).or (finEq index index.up)))

private theorem Sees.rows (h : Sees R i) : Sees R fun a => rows (i a) := h.right.left.count.read

private theorem Sees.cols (h : Sees R i) : Sees R fun a => cols (i a) := by
  have t := (h.right.left.atD (.const 0) []).count.read
  have e (l : List Bits) : l.getD 0 [] = l.headD [] := by cases l <;> rfl
  simpa only [e] using t

private theorem grid (h : Sees R i) : Tests R fun a => Grid (i a) := by
  unfold Grid
  refine (Sees.lt (.const 0) h.rows).and ((Sees.lt (.const 0) h.cols).and
    (Tests.and ?_ ((h.right.right.nodup segCmp).and ?_)))
  · apply h.right.left.each
    exact h.right.left.current.count.read.eq h.up.cols
  · apply h.right.right.each
    have s := h.right.right.current
    exact (s.right.left.lt h.up.rows).and ((s.right.right.lt h.up.cols).and
      ((s.right.pointEq (s.left.left.pair s.left.right.succ)).or
        (s.right.pointEq (s.left.left.succ.pair s.left.right))))

private theorem flag {p : A → Point} (h : Sees R i) (x : Sees R p) :
    Tests R fun a => ((i a).2.1.getD (p a).1 []).getD (p a).2 false = true := by
  obtain ⟨_, u, k⟩ := (h.right.left.atD x.left []).atD x.right false
  exact ⟨_, polyHead u, fun _ _ ha => by rw [bool_eq_of_decode (k _ _ ha)]; rfl⟩

private theorem step {p q : A → Point} (h : Sees R i) (x : Sees R p) (y : Sees R q) :
    Tests R fun a => Step (i a) (p a) (q a) := by
  have v := ((x.left.succ.eq y.left).or (y.left.succ.eq x.left)).and (x.right.eq y.right)
  have u := ((x.right.succ.eq y.right).or (y.right.succ.eq x.right)).and (x.left.eq y.left)
  exact (v.or u).and ((flag h x).not.and ((flag h y).not.and
    (((x.pair y).mem h.right.right segCmp).or ((y.pair x).mem h.right.right segCmp)).not))

end

/- ### Routing the edges -/

private def Fits (i : I) (p : Point) : Prop := p.1 < rows i ∧ p.2 < cols i

private def Routing (i : I) (n : ℕ) (pos : ℕ → Point) (paths : ℕ → List Point) : Prop :=
  (∀ j : Fin i.1.2.length, ∀ u v : Fin n, (u.val, v.val) = i.1.2.get j →
    (paths j).IsChainFromTo (Step i) (pos u) (pos v)) ∧
  (∀ j : Fin i.1.2.length, (paths j).Nodup) ∧
  (∀ j : Fin i.1.2.length, ∀ x ∈ paths j, ∀ v : Fin n, x = pos v →
    v.val = (i.1.2.get j).1 ∨ v.val = (i.1.2.get j).2) ∧
  ∀ j k : Fin i.1.2.length, j ≠ k → ∀ x ∈ paths j, x ∈ paths k → ∃ v : Fin n, x = pos v

-- Use the length of the placement table as the vertex count throughout the scans.
-- Requiring the two table lengths and all coordinate bounds ensures that the default
-- values used to make lookup total cannot affect any accepted embedding.
private def Check (i : I) (c : Cert) : Prop :=
  Grid i ∧ Degrees c.1.length i.1.2 ∧ c.1.length = i.1.1 ∧ c.2.length = i.1.2.length ∧
  (∀ p ∈ c.1, Fits i p) ∧ (∀ ps ∈ c.2, ∀ p ∈ ps, Fits i p) ∧ c.1.Nodup ∧
  Routing i c.1.length (fun j => c.1.getD j default) (fun j => c.2.getD j [])

private theorem chain_iff (i : I) (l : List Point) (p q : Point) :
    l.IsChainFromTo (Step i) p q ↔ 0 < l.length ∧ l.getD 0 default = p ∧
      ∀ j : Fin l.length, (j.val + 1 = l.length → l.get j = q) ∧
        (j.val + 1 < l.length → Step i (l.get j) (l.getD (j.val + 1) default)) := by
  constructor
  · intro h
    refine ⟨h.length_pos, by simpa [List.getD, h.length_pos] using h.getElem_zero,
      fun j => ⟨?_, ?_⟩⟩
    · intro he
      simpa only [show l.length - 1 = j.val by omega, List.get_eq_getElem] using
        h.getElem_length_sub_one
    · intro hj
      simpa [List.getD, hj] using List.isChain_iff_getElem.mp h.isChain j.val hj
  · rintro ⟨h, h₀, hs⟩
    refine ⟨List.isChain_iff_getElem.mpr ?_, List.length_pos_iff.mp h, ?_, ?_⟩
    · intro j hj
      simpa [List.getD, hj] using (hs ⟨j, by omega⟩).2 hj
    · simpa [List.getD, h, List.getElem_zero] using h₀
    · simpa [List.getElem_length_sub_one_eq_getLast] using
        (hs ⟨l.length - 1, by omega⟩).1 (by dsimp; omega)

section

variable {A : Type} {R : Bits → A → Prop} {i : A → I} {c : A → Cert}

private theorem chain {l : A → List Point} {p q : A → Point} (h : Sees R i) (t : Sees R l)
    (u : Sees R p) (v : Sees R q) :
    Tests R fun a => (l a).IsChainFromTo (Step (i a)) (p a) (q a) := by
  simp only [chain_iff]
  refine (Sees.lt (.const 0) t.count.read).and
    (((t.atD (.const 0) default).pointEq u).and ?_)
  apply t.count.all
  exact ((index.succ.eq t.up.count.read).imp (t.current.pointEq v.up)).and
    ((index.succ.lt t.up.count.read).imp (step h.up t.current (t.up.atD index.succ default)))

private theorem fits {p : A → Point} (h : Sees R i) (x : Sees R p) :
    Tests R fun a => Fits (i a) (p a) :=
  (x.left.lt h.rows).and (x.right.lt h.cols)

private theorem routing (h : Sees R i) (w : Sees R c) :
    Tests R fun a => Routing (i a) (c a).1.length (fun j => (c a).1.getD j default)
      (fun j => (c a).2.getD j []) := by
  have e := h.left.right
  have v := w.left
  have p := w.right
  unfold Routing
  refine Tests.and ?_ (Tests.and ?_ (Tests.and ?_ ?_))
  · apply e.count.all
    apply v.up.count.all
    apply v.up.up.count.all
    exact ((index.up.pair index).pointEq e.current.up.up).imp
      (chain h.up.up.up (p.up.up.up.atD index.up.up [])
        (v.up.up.up.atD index.up default) (v.up.up.up.atD index default))
  · apply e.count.all
    exact (p.up.atD index []).nodup pointCmp
  · apply e.count.all
    have l := p.up.atD (index (n := fun a => (i a).1.2.length)) []
    apply l.each
    apply v.up.up.count.all
    exact (l.current.up.pointEq (v.up.up.up.atD index default)).imp
      ((index.eq e.current.up.up.left).or (index.eq e.current.up.up.right))
  · apply e.count.all
    apply e.up.count.all
    refine (finEq index.up index).not.imp ?_
    have l := (p.up.atD (index (n := fun a => (i a).1.2.length)) []).up
      (n := fun z => (i z.1).1.2.length)
    apply l.each
    apply Tests.imp (l.current.mem (p.up.up.up.atD index.up []) pointCmp)
    apply v.up.up.up.count.ex
    exact l.current.up.pointEq (v.up.up.up.up.atD index default)

private theorem check (h : Sees R i) (w : Sees R c) : Tests R fun a => Check (i a) (c a) := by
  unfold Check
  refine (grid h).and ((degrees w.left.count h.left.right).and
    ((w.left.count.read.eq h.left.left).and ((w.right.count.read.eq h.left.right.count.read).and
      (Tests.and ?_ (Tests.and ?_ ((w.left.nodup pointCmp).and (routing h w)))))))
  · apply w.left.each
    exact fits h.up w.left.current
  · apply w.right.each
    apply w.right.current.each
    exact fits h.up.up w.right.current.current

end

/- ### Recovering the dependent embedding -/

private abbrev Site (i : I) := Fin (rows i) × Fin (cols i)
private abbrev Placement (i : I) := Fin i.1.1 → Site i
private abbrev Paths (i : I) := Fin i.1.2.length → List (Site i)

private def raw {i : I} (p : Site i) : Point := (p.1.val, p.2.val)

private theorem raw_inj {i : I} : Function.Injective (raw (i := i)) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private def record {i : I} (φ : Placement i) (π : Paths i) : Cert :=
  (List.ofFn fun v => raw (φ v), List.ofFn fun j => (π j).map raw)

private theorem liftArray {X Y : Type} {l : List Y} {n : ℕ} (f : X → Y)
    (hn : l.length = n) (h : ∀ y ∈ l, ∃ x, f x = y) :
    ∃ t : Fin n → X, (List.ofFn fun j => f (t j)) = l := by
  subst n
  choose t ht using fun j => h (l.get j) (l.get_mem j)
  exact ⟨t, (congrArg List.ofFn (funext ht)).trans l.ofFn_get⟩

private theorem unpack {i : I} {c : Cert} (h : Check i c) :
    ∃ (φ : Placement i) (π : Paths i), record φ π = c := by
  obtain ⟨-, -, hn, he, hv, hp, -⟩ := h
  have liftPoint (p : Point) (h : Fits i p) : ∃ x : Site i, raw x = p :=
    ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), rfl⟩
  obtain ⟨φ, hf⟩ := liftArray (raw (i := i)) hn fun p h => liftPoint p (hv p h)
  have liftPath (ps : List Point) (h : ps ∈ c.2) : ∃ l : List (Site i), l.map raw = ps := by
    obtain ⟨t, ht⟩ := liftArray (raw (i := i)) (rfl : ps.length = ps.length)
      fun p k => liftPoint p (hp ps h p k)
    exact ⟨List.ofFn t, by simpa [List.map_ofFn, Function.comp_def] using ht⟩
  obtain ⟨π, hk⟩ := liftArray (List.map (raw (i := i))) he liftPath
  exact ⟨φ, π, Prod.ext hf hk⟩

private theorem step_raw {i : I} (p q : Site i) : Step i (raw p) (raw q) ↔ UsableStep i p q := by
  simp only [Step, raw, UsableStep, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    Fin.val_inj, FaultyPoint, FaultySegment]

private theorem chain_raw {i : I} (l : List (Site i)) (p q : Site i) :
    (l.map raw).IsChainFromTo (Step i) (raw p) (raw q) ↔ l.IsChainFromTo (UsableStep i) p q := by
  have hc : (l.map raw).IsChain (Step i) ↔ l.IsChain (UsableStep i) := by
    rw [List.isChain_map, show (fun x y : Site i => Step i (raw x) (raw y)) = UsableStep i from
      funext fun x => funext fun y => propext (step_raw x y)]
  constructor
  · intro h
    have hn : l ≠ [] := by simpa using h.ne_nil
    refine ⟨hc.mp h.isChain, hn, raw_inj ?_, raw_inj ?_⟩
    · simpa using h.head_eq
    · simpa using h.getLast_eq
  · intro h
    exact ⟨hc.mpr h.isChain, by simpa using h.ne_nil, by simp [h.head_eq], by simp [h.getLast_eq]⟩

private theorem check_record {i : I} (φ : Placement i) (π : Paths i) :
    Check i (record φ π) ↔ Grid i ∧ Degrees i.1.1 i.1.2 ∧ Function.Injective φ ∧
      (∀ j (u v : Fin i.1.1), (u.val, v.val) = i.1.2.get j →
        (π j).IsChainFromTo (UsableStep i) (φ u) (φ v)) ∧
      (∀ j, (π j).Nodup) ∧
      (∀ j, ∀ x ∈ π j, ∀ v, x = φ v → v.val = (i.1.2.get j).1 ∨ v.val = (i.1.2.get j).2) ∧
      ∀ j k, j ≠ k → ∀ x ∈ π j, x ∈ π k → ∃ v, x = φ v := by
  have fit (p : Site i) : Fits i (raw p) := ⟨p.1.isLt, p.2.isLt⟩
  have inj : Function.Injective (fun v => raw (φ v)) ↔ Function.Injective φ :=
    ⟨fun h _ _ e => h (congrArg raw e), fun h => raw_inj.comp h⟩
  have entry {X : Type} {n : ℕ} (f : Fin n → X) (j : Fin n) (x : X) :
      (List.ofFn f).getD j x = f j := by simp [List.getD]
  simp only [Check, record, List.length_ofFn, List.forall_mem_ofFn_iff, List.forall_mem_map,
    fit, implies_true, List.nodup_ofFn, inj, true_and]
  simp only [Routing, entry, chain_raw, List.forall_mem_map,
    List.nodup_map_iff raw_inj, raw_inj.eq_iff, List.mem_map_of_injective raw_inj]

private theorem sound {i : I} {c : Cert} (ht : UnitLengthTreeGridEmbedding.WellFormed i.1)
    (h : Check i c) : WellFormed i ∧ BinaryTreeDefectiveGridEmbeddingFeasible i := by
  obtain ⟨φ, π, rfl⟩ := unpack h
  obtain ⟨hg, hd, hf⟩ := (check_record φ π).mp h
  exact ⟨⟨ht, hd, hg⟩, φ, π, hf⟩

/- ### Size on every successful input decode -/

private theorem record_bound {i : I} {x : Bits} (hx : bitDecode x = some i)
    {φ : Placement i} {π : Paths i} (hi : Function.Injective φ) (hp : ∀ j, (π j).Nodup) :
    (bitEncode (record φ π)).length ≤ 40 * (x.length + 1) ^ 4 := by
  obtain ⟨t, g, rfl, ht, hg⟩ := decoded_pair_parts hx
  let b := (delimit t ++ g).length
  have ht' := decoded_snd_list_length_le ht
  have hr := decoded_fst_list_length_le hg
  have hc : cols i ≤ g.length := by
    have hl := (decode_pair_fields hg).1
    have hm := sum_le_of_decode (fun l : List Bool => l.length) (fun _ _ h =>
      decoded_list_length_le h) hl
    have hfg := length_frames g
    unfold cols
    cases hh : i.2.1 with
    | nil => simp
    | cons r rs =>
      rw [hh] at hm
      simp only [List.map_cons, List.sum_cons] at hm
      simpa using (show r.length ≤ g.length by omega)
  have he : i.1.2.length ≤ b := ht'.trans (by
    simp only [b, List.length_append, length_delimit]; omega)
  have hrow : rows i ≤ b := hr.trans (by simp [b])
  have hcol : cols i ≤ b := hc.trans (by simp [b])
  have area : Fintype.card (Site i) ≤ b ^ 2 := by
    simpa [Site, sq] using Nat.mul_le_mul hrow hcol
  have hn : i.1.1 ≤ b ^ 2 := by simpa using (Fintype.card_le_of_injective φ hi).trans area
  have point (p : Site i) : (bitEncode (raw p)).length ≤ 3 * b + 1 := by
    simp only [raw, BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := Nat.size_le.mpr ((p.1.isLt.trans_le hrow).trans Nat.lt_two_pow_self)
    have h₂ := Nat.size_le.mpr ((p.2.isLt.trans_le hcol).trans Nat.lt_two_pow_self)
    omega
  have path (j) : (bitEncode ((π j).map raw)).length ≤ b ^ 2 * (2 * (3 * b + 1) + 1) := by
    apply (MinimumEquivalentDigraph.length_encode_list_le _ (3 * b + 1) ?_).trans
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ ((hp j).length_le_card.trans area)
    · simpa only [List.forall_mem_map] using fun p _ => point p
  have hv := MinimumEquivalentDigraph.length_encode_list_le (record φ π).1 (3 * b + 1)
    (List.forall_mem_ofFn_iff.mpr fun v => point (φ v))
  have hw := MinimumEquivalentDigraph.length_encode_list_le (record φ π).2
    (b ^ 2 * (2 * (3 * b + 1) + 1)) (List.forall_mem_ofFn_iff.mpr path)
  change (delimit (bitEncode (record φ π).1) ++ bitEncode (record φ π).2).length ≤
    40 * (b + 1) ^ 4
  rw [List.length_append, length_delimit]
  simp only [record, List.length_ofFn] at hv hw ⊢
  grw [hv, hw, he, hn]
  nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4)]

/- ### Combining the two witnesses -/

-- A simple graph is a tree exactly when the tree-minor problem accepts two copies of it.
private def twins (x : Bits) : Bits :=
  let t := firstFrame x
  delimit (firstFrame t) ++ (delimit (afterFrame t) ++ t)

private theorem twins_iff {x : Bits} {i : I} (hx : bitDecode x = some i) :
    TreeMinorContainment.treeMinorContainmentDec (twins x) = true ↔
      UnitLengthTreeGridEmbedding.WellFormed i.1 := by
  classical
  have ht := (decode_pair_fields hx).1
  obtain ⟨hn, he⟩ := decode_pair_fields ht
  have hd : bitDecode (twins x) = some (i.1.1, i.1.2, i.1) := by
    rw [bitDecode_prod_eq] at ht
    simp only [twins, bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hn, he, ht,
      Option.map_some]
  rw [TreeMinorContainment.treeMinorContainmentDec, hd, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1.1, h.1.2.1⟩, fun h =>
    ⟨⟨⟨h.1, h.1⟩, h.2, h.2⟩, IsMinor.refl _⟩⟩

-- The tree verifier from NP membership is only required to be sound within its own
-- witness budget. Check this bound even though we also bound the combined witness.
private def verify (q : Polynomial ℕ) (tree : Bits × Bits → Bool) (route : Bits → Bool)
    (z : Bits × Bits) : Bool :=
  let x := z.1
  let t := firstFrame z.2
  let w := afterFrame z.2
  (bitDecode (α := I) x).isSome && (bitDecode (α := Cert) w).isSome &&
    decide (t.length ≤ q.eval x.length) && tree (x, t) && route (delimit x ++ w)

private theorem polyVerify (q : Polynomial ℕ) {tree : Bits × Bits → Bool} {route : Bits → Bool}
    (ht : IsPolyTime tree) (hr : IsPolyTime route) : IsPolyTime (verify q tree route) := by
  have pt : PolyDecodable Point := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list pt)
    (polyDecodable_list (polyDecodable_list pt))
  have di : PolyDecodable I := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list pt))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_list (polyDecodable_prod pt pt)))
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have y := polyAfterFrame.comp readBits
  have t := y.comp polyFirstFrame
  have w := y.comp polyAfterFrame
  have size := (polyPair (x.comp (polySize q)) t).comp polyLengthLe
  have a := combine Bool.and (combine Bool.and (di _ x) (dc _ w)) size
  have b := combine Bool.and ((polyPair x t).comp ht) ((polyPack x w).comp hr)
  apply polyFromRaw (combine Bool.and a b)
  rintro ⟨s, c⟩
  rw [show bitEncode (s, c) = delimit (bitEncode s) ++ bitEncode c from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify, Bool.and_assoc]

/-- **EMBEDDING BINARY TREES IN A DEFECTIVE GRID belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem binaryTreeDefectiveGridEmbedding_mem_NP :
    binaryTreeDefectiveGridEmbeddingDec ∈ Cslib.Complexity.NP := by
  have ht : IsPolyTime twins := polyPack (polyFirstFrame.comp polyFirstFrame)
    (polyPack (polyFirstFrame.comp polyAfterFrame) polyFirstFrame)
  obtain ⟨q, tree, htree, spec⟩ := comp_mem_NP TreeMinorContainment.treeMinorContainment_mem_NP ht
  let R (s : Bits) (a : I × Cert) :=
    bitDecode (firstFrame s) = some a.1 ∧ bitDecode (afterFrame s) = some a.2
  have input : Sees R Prod.fst := ⟨_, polyFirstFrame, fun _ _ k => k.1⟩
  have cert : Sees R Prod.snd := ⟨_, polyAfterFrame, fun _ _ k => k.2⟩
  obtain ⟨route, hr, hs⟩ := check input cert
  refine ⟨Polynomial.C 2 * q + 1 + Polynomial.C 40 * (Polynomial.X + 1) ^ 4,
    verify q tree route, polyVerify q htree hr, fun x => ?_⟩
  cases hx : bitDecode (α := I) x with
  | none => simp [binaryTreeDefectiveGridEmbeddingDec, verify, hx]
  | some i =>
    have treeSpec := (twins_iff hx).symm.trans (spec x)
    have routeSpec (w : Bits) (c : Cert) (hw : bitDecode w = some c) :=
      hs (delimit x ++ w) (i, c) (by simp [R, hx, hw])
    simp only [binaryTreeDefectiveGridEmbeddingDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hT, hd, hg⟩, φ, π, hi, hc, hp, hrest⟩
      obtain ⟨t, hb, ha⟩ := treeSpec.mp hT
      let c := record φ π
      have hsize := record_bound hx hi hp
      refine ⟨delimit t ++ bitEncode c, ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, c]
        omega
      · rw [firstFrame_delimit, afterFrame_delimit]
        exact ⟨⟨⟨by rw [bitDecode_bitEncode]; rfl, hb⟩, ha⟩,
          (routeSpec _ _ (bitDecode_bitEncode c)).mpr
            ((check_record φ π).mpr ⟨hg, hd, hi, hc, hp, hrest⟩)⟩
    · rintro ⟨w, -, ⟨⟨hc, hb⟩, ha⟩, h⟩
      obtain ⟨c, he⟩ := Option.isSome_iff_exists.mp hc
      exact sound (treeSpec.mpr ⟨_, hb, ha⟩) ((routeSpec _ c he).mp h)

end MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding
