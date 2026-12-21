/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinaryDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership for ISOMORPHIC SPANNING TREE with a full binary pattern

For the pattern `T` on `m` vertices we ask the MAXIMUM LEAF SPANNING TREE verifier for a
spanning tree with at least zero leaves. Checking that `T` itself has `m - 1` edges then
forces the spanning tree to be all of `T`. For the host we use the GRAPH COLORING verifier
with as many colours as vertices to check the edge list.

The remaining witness is a table of pairs (pattern vertex, host vertex). We check that it
covers zero and both endpoints of every pattern edge. Connectedness gives full coverage,
even for the singleton tree. The table lets us quantify over vertices by loops over frames,
without ever iterating up to a number given in binary. In particular we can check the
neighbour sets of the root and all other vertices by listing at most three neighbours.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open IsomorphicSpanningTree

private abbrev Table := List (ℕ × ℕ)
private abbrev Data := IsomorphicSpanningTreeInstance × Table × Table

/-! ### Polynomial-time tests on decoded fields

A reader need not normalise its output. It need only produce a string decoding to the right
value on every input that decodes. A test must likewise work on noncanonical inputs.
-/

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ {x a}, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Checks (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ {x a}, bitDecode x = some a → (g x = true ↔ P a)

private theorem readSelf : Reads (fun a : α => a) :=
  ⟨id, polyDecode polyEncode, fun h => h⟩

private theorem readConst (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun h => (decode_pair_fields (he h)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun h => (decode_pair_fields (he h)).2⟩

private theorem Reads.lift {f : α → β} (hf : Reads f) : Reads (fun p : α × γ => f p.1) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun h => he (decode_pair_fields h).1⟩

private theorem decodePack {x y : Bits} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  simp [bitDecode_prod_eq, undelimit_delimit, hx, hy]

private theorem Reads.pair {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  exact ⟨_, polyPack hu hv, fun h => decodePack (eu h) (ev h)⟩

variable {P Q : α → Prop}

private theorem Checks.and (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∧ Q a) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hu hv, fun h => by simp only [Bool.and_eq_true, eu h, ev h]⟩

private theorem Checks.or (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ∨ Q a) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hu hv, fun h => by simp only [Bool.or_eq_true, eu h, ev h]⟩

private theorem Checks.neg (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨_, hu, eu⟩ := hp
  exact ⟨_, polyNotB hu, fun h => by simp [← eu h]⟩

private theorem Checks.imp (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using hp.neg.or hq

private theorem Checks.iff (hp : Checks P) (hq : Checks Q) : Checks (fun a => P a ↔ Q a) := by
  simpa only [← iff_def] using (hp.imp hq).and (hq.imp hp)

private theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun h => by simp only [decide_eq_true_eq,
    Option.some.inj (eu h), Option.some.inj (ev h)]⟩

private theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun h => by simp only [decide_eq_true_eq,
    Option.some.inj (eu h), Option.some.inj (ev h)]⟩

private theorem Reads.count {f : α → Table} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).length + 1 = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyFrameCountEq hv (polyPack (polyConst (bitEncode ((0, 0) : ℕ × ℕ))) hu), ?_⟩
  intro x a h
  have hc : bitDecode (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++ u x) = some ((0, 0) :: f a) := by
    simp [decode_list_delimit, bitDecode_bitEncode, eu h]
  rw [frameCountEq_decode hc, Option.some.inj (ev h), decide_eq_true_eq, List.length_cons]

private theorem Checks.all {l : α → List β} {p : α → β → Prop} (hl : Reads l)
    (hp : Checks (fun q : α × β => p q.1 q.2)) : Checks (fun a => ∀ b ∈ l a, p a b) := by
  classical
  obtain ⟨u, hu, eu⟩ := hl
  obtain ⟨v, hv, ev⟩ := hp
  let test := fun x y => v (delimit x ++ y)
  have ht : IsPolyTime fun s => test (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hv
  have hi : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  refine ⟨_, polyAllF ht hi hu, ?_⟩
  intro x a h
  rw [allF_decode (Q := fun b => decide (p a b)) (eu h) (fun y b hy => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact ev (decodePack h hy))]
  simp

private theorem Checks.any {l : α → List β} {p : α → β → Prop} (hl : Reads l)
    (hp : Checks (fun q : α × β => p q.1 q.2)) : Checks (fun a => ∃ b ∈ l a, p a b) := by
  simpa using (Checks.all (p := fun a b => ¬ p a b) hl hp.neg).neg

private theorem Checks.allKeys {l : α → Table} {p : α → ℕ → Prop} (hl : Reads l)
    (hp : Checks (fun q : α × ℕ × ℕ => p q.1 q.2.1)) :
    Checks (fun a => ∀ v ∈ (l a).map Prod.fst, p a v) := by
  simp only [List.forall_mem_map]
  exact Checks.all (p := fun a b => p a b.1) hl hp

private theorem Checks.anyKey {l : α → Table} {p : α → ℕ → Prop} (hl : Reads l)
    (hp : Checks (fun q : α × ℕ × ℕ => p q.1 q.2.1)) :
    Checks (fun a => ∃ v ∈ (l a).map Prod.fst, p a v) := by
  simpa using (Checks.allKeys (p := fun a b => ¬ p a b) hl hp.neg).neg

end Tests

/-! ### The conditions checked on the table -/

private def Linked (E : Table) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private def Shape (T : Table) (V : List ℕ) : Prop :=
  ∃ r ∈ V, (∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ∀ w ∈ V, (Linked T r w ↔ w = x ∨ w = y)) ∧
    ∀ v ∈ V, v ≠ r → (∃ x ∈ V, ∀ w ∈ V, (Linked T v w ↔ w = x)) ∨
      ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∀ w ∈ V, (Linked T v w ↔ w = x ∨ w = y ∨ w = z)

private def Good (d : Data) : Prop :=
  let i := d.1
  let R := d.2.2
  let T := i.2.2.2
  let m := i.2.2.1
  GraphColoring.Verification.ok i.1 i.1 i.2.1 d.2.1 = true ∧
    i.1 = m ∧ T.length + 1 = m ∧
    (∃ p ∈ R, p.1 = 0) ∧ (∀ e ∈ T, (∃ p ∈ R, p.1 = e.1) ∧ (∃ p ∈ R, p.1 = e.2)) ∧
    (∀ p ∈ R, p.1 < m ∧ p.2 < i.1) ∧
    (∀ p ∈ R, ∀ q ∈ R, (p.2 = q.2 → p.1 = q.1) ∧
      (Linked T p.1 q.1 → Linked i.2.1 p.2 q.2)) ∧
    (m = 1 ∨ Shape T (R.map Prod.fst))

section TableTests

variable {α : Type} [BitstringEncoding α] {E R : α → Table} {u v : α → ℕ}

private theorem checksEdge (he : Reads E) (hu : Reads u) (hv : Reads v) :
    Checks (fun a => (u a, v a) ∈ E a) := by
  have h := Checks.any (p := fun a e => u a = e.1 ∧ v a = e.2) he
    ((hu.lift.eq readSelf.snd.fst).and (hv.lift.eq readSelf.snd.snd))
  simpa [← Prod.ext_iff (x := (_, _))] using h

private theorem checksLinked (he : Reads E) (hu : Reads u) (hv : Reads v) :
    Checks (fun a => Linked (E a) (u a) (v a)) :=
  (hu.eq hv).neg.and ((checksEdge he hu hv).or (checksEdge he hv hu))

private theorem checksShape (he : Reads E) (hr : Reads R) :
    Checks (fun a => Shape (E a) ((R a).map Prod.fst)) := by
  unfold Shape
  apply Checks.anyKey hr
  have root : Reads (fun p : α × ℕ × ℕ => p.2.1) := readSelf.snd.fst
  apply Checks.and
  · apply Checks.anyKey hr.lift
    apply Checks.anyKey hr.lift.lift
    apply Checks.and (readSelf.fst.snd.fst.eq readSelf.snd.fst).neg
    apply Checks.allKeys hr.lift.lift.lift
    exact (checksLinked he.lift.lift.lift.lift root.lift.lift.lift readSelf.snd.fst).iff
      ((readSelf.snd.fst.eq readSelf.fst.fst.snd.fst).or (readSelf.snd.fst.eq readSelf.fst.snd.fst))
  · apply Checks.allKeys hr.lift
    have vert : Reads (fun p : (α × ℕ × ℕ) × ℕ × ℕ => p.2.1) := readSelf.snd.fst
    apply Checks.imp (vert.eq root.lift).neg
    apply Checks.or
    · apply Checks.anyKey hr.lift.lift
      apply Checks.allKeys hr.lift.lift.lift
      exact (checksLinked he.lift.lift.lift.lift vert.lift.lift readSelf.snd.fst).iff
        (readSelf.snd.fst.eq readSelf.fst.snd.fst)
    · apply Checks.anyKey hr.lift.lift
      apply Checks.anyKey hr.lift.lift.lift
      apply Checks.anyKey hr.lift.lift.lift.lift
      apply Checks.and (readSelf.fst.fst.snd.fst.eq readSelf.fst.snd.fst).neg
      apply Checks.and (readSelf.fst.fst.snd.fst.eq readSelf.snd.fst).neg
      apply Checks.and (readSelf.fst.snd.fst.eq readSelf.snd.fst).neg
      apply Checks.allKeys hr.lift.lift.lift.lift.lift
      exact (checksLinked he.lift.lift.lift.lift.lift.lift vert.lift.lift.lift.lift
        readSelf.snd.fst).iff ((readSelf.snd.fst.eq readSelf.fst.fst.fst.snd.fst).or
          ((readSelf.snd.fst.eq readSelf.fst.fst.snd.fst).or
            (readSelf.snd.fst.eq readSelf.fst.snd.fst)))

end TableTests

private theorem checksGood : Checks Good := by
  have d : Reads (fun a : Data => a) := readSelf
  have n := d.fst.fst
  have E := d.fst.snd.fst
  have m := d.fst.snd.snd.fst
  have T := d.fst.snd.snd.snd
  have R := d.snd.snd
  unfold Good
  dsimp only
  apply Checks.and
  · obtain ⟨_, hi, ei⟩ := n.pair (E.pair n)
    obtain ⟨_, hc, ec⟩ := d.snd.fst
    refine ⟨_, (StreamScan.polyPair hi hc).comp GraphColoring.Verification.isPolyTime_gcCheck, ?_⟩
    intro x a h
    simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, ei h, ec h]
  apply Checks.and (n.eq m)
  apply Checks.and (T.count m)
  apply Checks.and
  · apply Checks.any R
    exact readSelf.snd.fst.eq (readConst 0)
  apply Checks.and
  · apply Checks.all T
    apply Checks.and
    · apply Checks.any R.lift
      exact readSelf.snd.fst.eq readSelf.fst.snd.fst
    · apply Checks.any R.lift
      exact readSelf.snd.fst.eq readSelf.fst.snd.snd
  apply Checks.and
  · apply Checks.all R
    exact (readSelf.snd.fst.lt m.lift).and (readSelf.snd.snd.lt n.lift)
  apply Checks.and
  · apply Checks.all R
    apply Checks.all R.lift
    exact ((readSelf.fst.snd.snd.eq readSelf.snd.snd).imp
      (readSelf.fst.snd.fst.eq readSelf.snd.fst)).and
      ((checksLinked T.lift.lift readSelf.fst.snd.fst readSelf.snd.fst).imp
        (checksLinked E.lift.lift readSelf.fst.snd.snd readSelf.snd.snd))
  exact (m.eq (readConst 1)).or (checksShape T R)

/-! ### Agreement with the graph definitions -/

private theorem linked_iff {n : ℕ} {E : Table} {u v : Fin n} :
    Linked E u v ↔ (edgeGraph n E).Adj u v := by
  simp only [Linked, edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj]

private theorem full_iff {m : ℕ} {T : Table} {V : List ℕ} (hv : ∀ v, v ∈ V ↔ v < m)
    (ht : (edgeGraph m T).IsTree) :
    IsFullBinary (edgeGraph m T) ↔ m = 1 ∨ Shape T V := by
  simp only [IsFullBinary, ht, true_and, Set.ncard_eq_one, Set.ncard_eq_two,
    Set.ncard_eq_three, Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    SimpleGraph.mem_neighborSet, ← linked_iff, Fin.exists_iff, Fin.forall_iff, Fin.mk.injEq,
    Shape, hv, ne_eq, exists_prop]

/-- A well-formed edge list is in bijection with the undirected edges. -/
private theorem edges_card {m : ℕ} {T : Table} (hw : GraphColoring.WellFormed (m, T, m)) :
    Nat.card (edgeGraph m T).edgeSet = T.length := by
  classical
  have hb (e : ℕ × ℕ) (he : e ∈ T.toFinset) := hw.2 e (List.mem_toFinset.mp he)
  rw [Nat.card_coe_set_eq, ← List.toFinset_card_of_nodup hw.1, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e h =>
    s((⟨e.1, (hb e h).1⟩ : Fin m), (⟨e.2, (hb e h).2.1⟩ : Fin m))) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeSet, ← linked_iff]
    exact ⟨(hb e he).2.2.1, Or.inl (List.mem_toFinset.mp he)⟩
  · intro e f he hf h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact False.elim ((hb e he).2.2.2 (by rw [h₁, h₂]; exact List.mem_toFinset.mp hf))
  · rintro ⟨u, v⟩ h
    rw [SimpleGraph.mem_edgeSet, ← linked_iff] at h
    rcases h.2 with h | h
    · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private def Pattern (m : ℕ) (T : Table) : Prop :=
  MaximumLeafSpanningTree.WellFormed (m, T, 0) ∧
    MaximumLeafSpanningTree.MaximumLeafSpanningTreeFeasible (m, T, 0)

private theorem pattern_iff {m : ℕ} {T : Table} :
    (Pattern m T ∧ T.length + 1 = m) ↔
      GraphColoring.WellFormed (m, T, m) ∧ (edgeGraph m T).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
  constructor
  · rintro ⟨⟨⟨_, hw⟩, F, hsub, _, hf, hc, _⟩, hl⟩
    change F.length = m - 1 at hf
    change F.Sublist T at hsub
    change GraphColoring.WellFormed (m, T, m) at hw
    have eq : F = T := hsub.eq_of_length_le (by omega)
    subst F
    exact ⟨hw, hc, by rw [edges_card hw, hl]⟩
  · rintro ⟨hw, hc, hl⟩
    rw [edges_card hw] at hl
    refine ⟨⟨⟨?_, hw⟩, T, List.Sublist.refl _, hw.1, ?_, hc, ∅, le_rfl, ?_⟩, hl⟩
    · change 0 < m
      omega
    · change T.length = m - 1
      omega
    · simp

/-- The table can contain extra rows. Choosing just one image per vertex suffices: the
comparison of second coordinates guarantees injectivity for every such choice. -/
private theorem sound {i : IsomorphicSpanningTreeInstance} {c R : Table}
    (hg : Good (i, c, R)) (hp : Pattern i.2.2.1 i.2.2.2) :
    WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  obtain ⟨n, E, m, T⟩ := i
  simp only [Good] at hg
  obtain ⟨hc, rfl, hl, hz, he, hb, hrel, hs⟩ := hg
  obtain ⟨hw, ht⟩ := pattern_iff.mp ⟨hp, hl⟩
  have hn : 0 < n := by omega
  have cover (v : Fin n) : ∃ p ∈ R, p.1 = v.val := by
    by_cases hv : v = ⟨0, hn⟩
    · subst v
      exact hz
    obtain ⟨w, ha, _⟩ := SimpleGraph.exists_parent ht.connected hv
    rcases (linked_iff.mpr ha).2 with h | h
    · exact (he _ h).1
    · exact (he _ h).2
  have keys (v : ℕ) : v ∈ R.map Prod.fst ↔ v < n := by
    rw [List.mem_map]
    exact ⟨by rintro ⟨p, h, rfl⟩; exact (hb p h).1, fun h => cover ⟨v, h⟩⟩
  refine ⟨⟨⟨(GraphColoring.Verification.sound hc).1, hw, ht⟩, (full_iff keys ht).mpr hs⟩, ?_⟩
  choose row hrow hkey using cover
  let f : Fin n → Fin n := fun v => ⟨(row v).2, (hb _ (hrow v)).2⟩
  have hinj : Function.Injective f := by
    intro u v huv
    apply Fin.ext
    rw [← hkey u, ← hkey v]
    exact (hrel _ (hrow u) _ (hrow v)).1 (congrArg Fin.val huv)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  let iso := SimpleGraph.Iso.comap e.symm (edgeGraph n T)
  refine ⟨_, ?_, iso.isTree_iff.mpr ht, ⟨iso⟩⟩
  intro u v ha
  change (edgeGraph n T).Adj (e.symm u) (e.symm v) at ha
  have hom (x y : Fin n) (h : (edgeGraph n T).Adj x y) : (edgeGraph n E).Adj (e x) (e y) := by
    apply linked_iff.mp
    apply (hrel _ (hrow x) _ (hrow y)).2
    rw [hkey, hkey]
    exact linked_iff.mpr h
  change (edgeGraph n E).Adj u v
  simpa only [Equiv.apply_symm_apply] using hom _ _ ha

/-- Use the inverse of the given isomorphism as the table. Its number of rows is one more
than the number of pattern edges, which bounds its encoding even for noncanonical inputs. -/
private theorem complete {x : Bits} {i : IsomorphicSpanningTreeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : IsomorphicSpanningTreeFeasible i) :
    Pattern i.2.2.1 i.2.2.2 ∧ ∃ c R : Table, Good (i, c, R) ∧
      (bitEncode (c, R)).length ≤ 40 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨H, hsub, _, ⟨iso⟩⟩ := hf
  have he : n = m := by simpa using Fintype.card_congr iso.toEquiv
  subst m
  obtain ⟨⟨hE, hT, ht⟩, hfull⟩ := hw
  obtain ⟨hp, hl⟩ := (pattern_iff (m := n) (T := T)).mpr ⟨hT, ht⟩
  have hn : 0 < n := by omega
  have col : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n E).colorable_of_fintype
  obtain ⟨c, hc, lc, bc⟩ := GraphColoring.Verification.complete hE col
  let R : Table := List.ofFn fun v : Fin n => (v.val, (iso.symm v).val)
  have mem (v : Fin n) : (v.val, (iso.symm v).val) ∈ R := List.mem_ofFn.mpr ⟨v, rfl⟩
  have keys (v : ℕ) : v ∈ R.map Prod.fst ↔ v < n := by
    constructor
    · intro h
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp h
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hp'
      exact u.isLt
    · exact fun h => List.mem_map.mpr ⟨_, mem ⟨v, h⟩, rfl⟩
  have br : ∀ p ∈ R, p.1 < n ∧ p.2 < n := by
    intro p h
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp h
    exact ⟨v.isLt, (iso.symm v).isLt⟩
  refine ⟨hp, c, R, ?_, ?_⟩
  · refine ⟨hc, rfl, hl, ⟨_, mem ⟨0, hn⟩, rfl⟩, ?_, br, ?_, (full_iff keys ht).mp hfull⟩
    · intro e h
      exact ⟨⟨_, mem ⟨e.1, (hT.2 e h).1⟩, rfl⟩, ⟨_, mem ⟨e.2, (hT.2 e h).2.1⟩, rfl⟩⟩
    · intro p hp q hq
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hp
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
      refine ⟨fun h => congrArg Fin.val (iso.symm.injective (Fin.ext h)), fun h => ?_⟩
      exact linked_iff.mpr (hsub (iso.symm.map_rel_iff.mpr (linked_iff.mp h)))
  · have lE := decoded_middle_list_length_le hx
    have lT := decoded_snd_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2
    have lX : T.length ≤ x.length := lT.trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))
    have ln : n ≤ x.length + 1 := by omega
    have ec := GraphColoring.Verification.witness_length_le c _ bc
    have er := GraphColoring.Verification.witness_length_le R n br
    rw [lc] at ec
    rw [show R.length = n by simp [R]] at er
    change (delimit (bitEncode c) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    have b₁ : E.length * (6 * (2 * E.length) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
    have b₂ : n * (6 * n + 3) ≤ 9 * (x.length + 1) ^ 2 := by nlinarith
    nlinarith

/-! ### Combining the two certificates -/

/-- Reuse the original payloads of `m` and `T`, appending the empty encoding of zero. -/
private def patternInput (x : Bits) : Bits :=
  let t := afterFrame (afterFrame x)
  delimit (firstFrame t) ++ (delimit (afterFrame t) ++ [])

private theorem pattern_length (x : Bits) : (patternInput x).length ≤ 2 * (x.length + 1) := by
  simp only [patternInput, List.length_append, length_delimit, List.length_nil]
  have := length_frames (afterFrame (afterFrame x))
  have := length_afterFrame_le (afterFrame x)
  have := length_afterFrame_le x
  omega

private theorem pattern_dec {x : Bits} {i : IsomorphicSpanningTreeInstance}
    (h : bitDecode x = some i) :
    MaximumLeafSpanningTree.maximumLeafSpanningTreeDec (patternInput x) = true ↔
      Pattern i.2.2.1 i.2.2.2 := by
  obtain ⟨hm, ht⟩ := decode_pair_fields (decode_pair_fields (decode_pair_fields h).2).2
  have hd : bitDecode (patternInput x) = some (i.2.2.1, i.2.2.2, (0 : ℕ)) :=
    decodePack hm (decodePack ht rfl)
  simp only [MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, hd, decide_eq_true_eq, Pattern]

/-- Split the certificate into the two tables and a MAXIMUM LEAF SPANNING TREE witness.
Enforce the latter verifier's own length bound, not just the combined bound. -/
private def verify (p : Polynomial ℕ) (test : Bits → Bool) (v : Bits × Bits → Bool)
    (q : Bits × Bits) : Bool :=
  let t := patternInput q.1
  let w := afterFrame q.2
  (bitDecode (α := IsomorphicSpanningTreeInstance) q.1).isSome &&
    (bitDecode (α := Table × Table) (firstFrame q.2)).isSome &&
    test (delimit q.1 ++ firstFrame q.2) && decide (w.length ≤ p.eval t.length) && v (t, w)

private theorem polyVerify (p : Polynomial ℕ) {test : Bits → Bool} (ht : IsPolyTime test)
    {v : Bits × Bits → Bool} (hv : IsPolyTime v) : IsPolyTime (verify p test v) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have y := polyAfterFrame.comp hu
  have w := y.comp polyAfterFrame
  have c := y.comp polyFirstFrame
  have t := (x.comp polyAfterFrame).comp polyAfterFrame
  have a := polyPack (t.comp polyFirstFrame) (polyPack (t.comp polyAfterFrame) (polyConst []))
  have table := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat table
  have h₁ := (polyDecodable_prod polyDecodable_nat (polyDecodable_prod table inst)) _ x
  have h₂ := (polyDecodable_prod table table) _ c
  have h₃ := (polyPack x c).comp ht
  have h₄ := (StreamScan.polyPair (a.comp (polySize p)) w).comp polyLengthLe
  have h₅ := (StreamScan.polyPair a w).comp hv
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h₁ h₂) h₃) h₄) h₅
  refine polyFromRaw h fun q => ?_
  obtain ⟨s, b⟩ := q
  have he : bitEncode (s, b) = delimit (bitEncode s) ++ bitEncode b := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, List.length_replicate, verify, patternInput]
  rfl

/-- **ISOMORPHIC SPANNING TREE belongs to NP for full binary trees.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem isomorphicSpanningTreeFullBinary_mem_NP :
    isomorphicSpanningTreeFullBinaryDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, v, hv, spec⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  obtain ⟨test, ht, he⟩ := checksGood
  refine ⟨Polynomial.C 81 * (Polynomial.X + 1) ^ 2 + p.comp (Polynomial.C 2 * (Polynomial.X + 1)),
    verify p test v, polyVerify p ht hv, fun x => ?_⟩
  cases hx : bitDecode (α := IsomorphicSpanningTreeInstance) x with
  | none => simp [isomorphicSpanningTreeFullBinaryDec, hx, verify]
  | some i =>
    have hp := (pattern_dec hx).symm.trans (spec (patternInput x))
    simp only [isomorphicSpanningTreeFullBinaryDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hpat, c, R, hg, hlen⟩ := complete hx hw hf
      obtain ⟨w, hwlen, hwv⟩ := hp.mp hpat
      refine ⟨delimit (bitEncode (c, R)) ++ w, ?_, ?_⟩
      · have hle := hwlen.trans (TM2Composition.eval_mono p (pattern_length x))
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_comp]
        refine Nat.add_le_add ?_ hle
        have : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      · have htest := (he (decodePack hx (bitDecode_bitEncode (c, R)))).mpr hg
        simp [verify, firstFrame_delimit, afterFrame_delimit, hx, bitDecode_bitEncode, htest,
          hwlen, hwv]
    · rintro ⟨b, _, hb⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨_, hd⟩, htest⟩, hl⟩, hpass⟩ := hb
      obtain ⟨⟨c, R⟩, hc⟩ := Option.isSome_iff_exists.mp hd
      exact sound ((he (decodePack hx hc)).mp htest) (hp.mpr ⟨_, hl, hpass⟩)

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary
