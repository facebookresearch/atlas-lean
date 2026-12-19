/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.MultipleKnapsackVerify
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Capacitated vehicle routing on trees belongs to NP

The certificate lists only vehicles assigned positive demand. For each route, cutting the walk
at the first visit to each required vertex and replacing the intervening segments by paths
bounds its number of edges by `(n + 1) * n` without increasing its cost. This matters when
edges or the distance coefficient are free.

* `TreeCheck` uses the GRAPH COLORING check at `n` colours to check the simple edge list.
  Decreasing depth labels give connectivity, and the edge count then characterises a tree.
* `Fleet` checks the running budgets and loads of the routes. Pickup marks must cover each
  positive demand. Multiple marks are harmless: assigning each demand to just one marked route
  cannot increase any load. A trace of additions checks each binary distance charge.
* `Reads` and `Tests` lift the polynomial-time frame operations to decoded data. `polyAccept`
  composes these checks; `verifier` also rejects malformed encodings. The bound `certBound`
  counts bits in the canonical witness, even when the input is not canonically encoded.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-- `l` records the interior states of a run from `a` to `b`. -/
private def Span {A : Type} (R : A → A → Prop) (a : A) (l : List A) (b : A) : Prop :=
  (a :: l ++ [b]).IsChain R

section Tests

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

/-- A polynomial-time map on raw strings that represents `f` on successful decodes. -/
private def Reads (f : A → B) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧
    ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

/-- A polynomial-time test of a property of decoded data. -/
private def Tests (P : A → Prop) : Prop :=
  ∃ t : List Bool → Bool, IsPolyTime t ∧
    ∀ x a, bitDecode x = some a → (t x = true ↔ P a)

private theorem Reads.input : Reads fun a : A => a :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads fun _ : A => b :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × D} (hf : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h x a hx)).1⟩

private theorem Reads.snd {f : A → B × D} (hf : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h x a hx)).2⟩

private theorem Reads.pair {f : A → B} {g : A → D} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, polyPack hr hs, fun x a hx => by
    simp [bitDecode_prod_eq, undelimit_delimit, h x a hx, k x a hx]⟩

private theorem Reads.cons {f : A → B} {g : A → List B} (hf : Reads f) (hg : Reads g) :
    Reads fun a => f a :: g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  refine ⟨_, polyPack hr hs, fun x a hx => ?_⟩
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (k x a hx)
  change (undelimitBlocks (delimit (r x) ++ s x)).bind (List.mapM bitDecode) = _
  simp [blocks_delimit, hb, List.mapM_cons, h x a hx, hm]

private theorem Reads.snoc {f : A → List B} {g : A → B} (hf : Reads f) (hg : Reads g) :
    Reads fun a => f a ++ [g a] := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  refine ⟨_, polyAppend hr (hs.comp polyDelimit), fun x a hx => ?_⟩
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (h x a hx)
  have he : r x ++ delimit (s x) = ((bs ++ [s x]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks (r x ++ delimit (s x))).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp hm) (.cons (k x a hx) .nil))

private theorem Reads.get {l : A → List ℕ} {j : A → ℕ} (hl : Reads l) (hj : Reads j) :
    Reads fun a => (l a).getD (j a) 0 := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst []), fun x a hx => ?_⟩
  have e : decodeNat (s x) = j a := Option.some.inj (k x a hx)
  dsimp only
  rw [frameLt_decode (h x a hx), ← e]
  by_cases ht : decodeNat (s x) < (l a).length
  · simpa [ht, List.getD_eq_getElem _ _ ht] using frameAt_decode (j := s x) (h x a hx) ht
  · simp [ht]
    rfl

private theorem Tests.and {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∧ Q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  exact ⟨_, combine Bool.and hr hs, fun x a hx => by simp [h x a hx, k x a hx]⟩

private theorem Tests.or {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∨ Q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  exact ⟨_, combine Bool.or hr hs, fun x a hx => by simp [h x a hx, k x a hx]⟩

private theorem Tests.neg {P : A → Prop} (hp : Tests P) : Tests fun a => ¬ P a := by
  obtain ⟨r, hr, h⟩ := hp
  exact ⟨_, polyNotB hr, fun x a hx => by simp [← h x a hx]⟩

private theorem Tests.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, polyNatEq hr hs, fun x a hx => by
    simp only [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (k x a hx)]⟩

private theorem Tests.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, polyNatLt hr hs, fun x a hx => by
    simp only [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (k x a hx)]⟩

-- Give each of two items equal weight and value, and select both in one knapsack.
-- The capacity checks an upper bound on their sum and the target checks the reverse bound.
private theorem Tests.add {f g j : A → ℕ} (hf : Reads f) (hg : Reads g) (hj : Reads j) :
    Tests fun a => f a + g a = j a := by
  have items := (hf.pair hf).cons ((hg.pair hg).cons (Reads.const []))
  have data := items.pair ((hj.cons (Reads.const [])).pair hj)
  obtain ⟨r, hr, h⟩ := data
  refine ⟨_, (polyPair hr (polyConst [true, true])).comp
    MultipleKnapsack.Verify.isPolyTime_mkCheck, fun x a hx => ?_⟩
  change MultipleKnapsack.mkCheck (r x) [true, true] = true ↔ f a + g a = j a
  rw [MultipleKnapsack.mkCheck, h x a hx]
  change (decide (f a + (g a + 0) ≤ j a) && decide (j a ≤ f a + (g a + 0))) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, add_zero]
  exact le_antisymm_iff.symm

private theorem Tests.length {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => (f a).length = g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, polyFrameCountEq hs hr, fun x a hx => by
    rw [frameCountEq_decode (h x a hx), decide_eq_true_eq, Option.some.inj (k x a hx)]⟩

private theorem Tests.all {l : A → List B} {P : A → B → Prop} (hl : Reads l)
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∀ b ∈ l a, P a b := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hp
  let p := fun x y => s (delimit x ++ y)
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := p) ((polyPack polyFirstFrame polyAfterFrame).comp hs) hi hr,
    fun x a hx => ?_⟩
  have he : ∀ y b, bitDecode y = some b → p x y = decide (P a b) := by
    intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact k _ (a, b) (by simp [bitDecode_prod_eq, undelimit_delimit, hx, hy])
  change allF p x (r x) = true ↔ _
  rw [allF_decode (h x a hx) he]
  simp

private theorem Tests.any {l : A → List B} {P : A → B → Prop} (hl : Reads l)
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∃ b ∈ l a, P a b := by
  simpa using (Tests.all (P := fun a b => ¬ P a b) hl hp.neg).neg

private theorem Tests.zip {l : A → List B} {m : A → List D} {P : A → B → D → Prop}
    (hl : Reads l) (hm : Reads m) (hp : Tests fun z : A × B × D => P z.1 z.2.1 z.2.2) :
    Tests fun a => List.Forall₂ (P a) (l a) (m a) := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hm
  obtain ⟨t, ht, j⟩ := hp
  let p := fun x y z => t (delimit x ++ (delimit y ++ z))
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAll2 (P := p) ((polyPack polyFirstFrame (polyPack
    (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp ht) hi hr hs,
    fun x a hx => ?_⟩
  have he : ∀ y z b d, bitDecode y = some b → bitDecode z = some d →
      p x y z = decide (P a b d) := by
    intro y z b d hy hz
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact j _ (a, b, d) (by simp [bitDecode_prod_eq, undelimit_delimit, hx, hy, hz])
  change all2 p x (r x) (s x) = true ↔ _
  dsimp only
  rw [all2_decode (h x a hx) (k x a hx) he, List.forall₂_iff_zip]
  simp [Prod.forall]

private theorem Tests.run {l : A → List B} {u v : A → B} {P : A → B → B → Prop}
    (hu : Reads u) (hl : Reads l) (hv : Reads v)
    (hp : Tests fun z : A × B × B => P z.1 z.2.1 z.2.2) :
    Tests fun a => Span (P a) (u a) (l a) (v a) := by
  simp_rw [Span, List.isChain_cons_append_singleton_iff_forall₂]
  exact Tests.zip (P := P) (hu.cons hl) (hl.snoc hv) hp

end Tests

private abbrev Inst := CapacitatedVehicleRoutingTreesInstance
private abbrev Trace := List (ℕ × ℕ)

private theorem span_nil {A : Type} {R : A → A → Prop} {a b : A} :
    Span R a [] b ↔ R a b := by simp [Span]

private theorem span_cons {A : Type} {R : A → A → Prop} {a b c : A} {l : List A} :
    Span R a (c :: l) b ↔ R a c ∧ Span R c l b := by simp [Span]

/-! ### Multiplication by a binary coefficient

A pair `(a,b)` certifies `a * d = b`. Each step either halves both coordinates or
subtracts `(1,d)`. The verifier only compares numbers and checks additions.
-/

private def MulStep (d : ℕ) (u v : ℕ × ℕ) : Prop :=
  (v.1 + v.1 = u.1 ∧ v.2 + v.2 = u.2) ∨ (v.1 + 1 = u.1 ∧ v.2 + d = u.2)

private theorem mul_sound {d : ℕ} {u : ℕ × ℕ} {l : Trace}
    (h : Span (MulStep d) u l (0, 0)) : u.1 * d = u.2 := by
  induction l generalizing u with
  | nil =>
    rcases span_nil.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [← h₁, ← h₂]
  | cons v l ih =>
    obtain ⟨hs, ht⟩ := span_cons.mp h
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [← h₁, ← h₂, add_mul, ih ht]

private theorem mul_complete (d a M : ℕ) (h : a < 2 ^ M) :
    ∃ l : Trace, Span (MulStep d) (a, a * d) l (0, 0) ∧ l.length ≤ 2 * M ∧
      ∀ v ∈ l, v.1 ≤ a ∧ v.2 ≤ a * d := by
  induction M generalizing a with
  | zero =>
    have : a = 0 := by simpa using h
    subst a
    exact ⟨[], span_nil.mpr (.inl (by simp)), by simp⟩
  | succ M ih =>
    rw [pow_succ] at h
    let b := a / 2
    obtain ⟨l, hl, hs, hb⟩ := ih b (by unfold b; omega)
    have h₂ : b + b ≤ a := by unfold b; omega
    have hd : (b + b) * d ≤ a * d := Nat.mul_le_mul_right _ h₂
    have h₀ : b * d ≤ a * d := Nat.mul_le_mul_right _ (by omega)
    have ht : Span (MulStep d) (b + b, (b + b) * d) ((b, b * d) :: l) (0, 0) :=
      span_cons.mpr ⟨.inl ⟨rfl, (add_mul _ _ _).symm⟩, hl⟩
    have ht' : ∀ v ∈ (b, b * d) :: l, v.1 ≤ a ∧ v.2 ≤ a * d := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨by dsimp; omega, h₀⟩
      · exact ⟨(hb v hv).1.trans (by omega), (hb v hv).2.trans h₀⟩
    by_cases he : b + b = a
    · rw [he] at ht
      exact ⟨_, ht, by simp; omega, ht'⟩
    have ho : b + b + 1 = a := by unfold b at *; omega
    refine ⟨(b + b, (b + b) * d) :: (b, b * d) :: l,
      span_cons.mpr ⟨.inr ⟨ho, ?_⟩, ht⟩, by simp; omega, ?_⟩
    · change (b + b) * d + d = a * d
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, ho]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨h₂, hd⟩
      · exact ht' v hv

/-! ### The decoded certificate -/

/-- A stop records the vertex, residual load and travel cost, a pickup flag, the charge for
arriving at this stop and its multiplication trace. -/
private abbrev Stop := ℕ × ℕ × ℕ × ℕ × ℕ × Trace

private def blank (u q b : ℕ) : Stop := (u, q, b, 0, 0, [])

private def Joins (u v : ℕ) (e : ℕ × ℕ × ℕ) : Prop :=
  (u = e.1 ∧ v = e.2.1) ∨ (u = e.2.1 ∧ v = e.1)

private def Step (i : Inst) (p q : Stop) : Prop :=
  ((p.1 = q.1 ∧ q.2.2.2.2.1 = 0) ∨ ∃ e ∈ i.2.1, Joins p.1 q.1 e ∧
    Span (MulStep e.2.2) (i.2.2.2.2.2.1, q.2.2.2.2.1) q.2.2.2.2.2 (0, 0)) ∧
  q.2.2.1 + q.2.2.2.2.1 = p.2.2.1 ∧
  ((q.2.2.2.1 = 0 ∧ q.2.1 = p.2.1) ∨
    (q.2.2.2.1 = 1 ∧ q.2.1 + i.2.2.1.getD q.1 0 = p.2.1))

/-- Budgets before the route, after paying for the vehicle, and after the route;
then the load, travel cost and stops. -/
private abbrev Route := ℕ × ℕ × ℕ × ℕ × ℕ × List Stop

private def depot (b : ℕ) : Route := (b, 0, b, 0, 0, [])

private def RouteOk (i : Inst) (r : Route) : Prop :=
  r.2.1 + i.2.2.2.2.1 = r.1 ∧ r.2.2.1 + r.2.2.2.2.1 = r.2.1 ∧
  ¬ i.2.2.2.1 < r.2.2.2.1 ∧
  Span (Step i) (blank 0 r.2.2.2.1 r.2.2.2.2.1) r.2.2.2.2.2 (blank 0 0 0)

private def Marked (l : List Stop) (u : ℕ) : Prop := ∃ q ∈ l, q.1 = u ∧ q.2.2.2.1 = 1

private def Picks (r : Route) (u : ℕ) : Prop := Marked r.2.2.2.2.2 u

private def Link (r s : Route) : Prop := r.2.2.1 = s.1

private def Fleet (i : Inst) (vs : List ℕ) (b : ℕ) (rs : List Route) : Prop :=
  (¬ i.2.2.2.2.2.2 < b) ∧ Span Link (depot b) rs (depot 0) ∧
  (∀ r ∈ rs, RouteOk i r) ∧
  ∀ u ∈ vs, i.2.2.1.getD u 0 = 0 ∨ ∃ r ∈ rs, Picks r u

private abbrev Pairs := List (ℕ × ℕ)

/-- A redundant list of endpoint pairs permits reuse of the GRAPH COLORING verifier for
simplicity of the input. The depth labels certify connectivity. -/
private def TreeCheck (i : Inst) (es cs : Pairs) (vs ds : List ℕ) : Prop :=
  List.Forall₂ (fun e f => e.1 = f.1 ∧ e.2.1 = f.2) i.2.1 es ∧
  GraphColoring.Verification.ok i.1 i.1 es cs = true ∧
  ((0, 0) :: es).length = i.1 ∧ i.2.2.1.length = i.1 ∧
  Span (fun u v => u + 1 = v) 0 vs i.1 ∧
  ∀ u ∈ vs, ∃ v ∈ 0 :: vs, ds.getD v 0 < ds.getD u 0 ∧ ∃ e ∈ i.2.1, Joins u v e

private abbrev Cert := Pairs × Pairs × List ℕ × List ℕ × ℕ × List Route

private def Accept (i : Inst) (c : Cert) : Prop :=
  TreeCheck i c.1 c.2.1 c.2.2.1 c.2.2.2.1 ∧ Fleet i (0 :: c.2.2.1) c.2.2.2.2.1 c.2.2.2.2.2

private theorem Tests.gc {A : Type} [BitstringEncoding A] {n : A → ℕ} {e c : A → Pairs}
    (hn : Reads n) (he : Reads e) (hc : Reads c) :
    Tests fun a => GraphColoring.Verification.ok (n a) (n a) (e a) (c a) = true := by
  obtain ⟨r, hr, h⟩ := hn.pair (he.pair hn)
  obtain ⟨s, hs, k⟩ := hc
  refine ⟨_, (polyPair hr hs).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun x a hx => ?_⟩
  simp [Function.comp_apply, GraphColoring.Verification.gcCheck, h x a hx, k x a hx]

-- The innermost frame context contains the instance, certificate, route, stops, edge and
-- multiplication states, so its product encoding exceeds the default instance size limit.
set_option synthInstance.maxSize 512 in
private theorem polyAccept : Tests fun z : Inst × Cert => Accept z.1 z.2 := by
  unfold Accept TreeCheck Fleet RouteOk Step Picks Marked Joins MulStep Link blank depot
  repeat' first
    | apply Tests.and
    | apply Tests.or
    | apply Tests.neg
    | apply Tests.length
    | apply Tests.add
    | apply Tests.gc
    | apply Tests.eq
    | apply Tests.lt
    | apply Tests.all
    | apply Tests.any
    | apply Tests.run
    | apply Tests.zip
    | exact Reads.input
    | exact Reads.const _
    | apply Reads.fst
    | apply Reads.snd
    | apply Reads.cons
    | apply Reads.pair
    | apply Reads.get

/-! ### Verifying the tree -/

open SimpleGraph

private abbrev Simple (i : Inst) := GraphColoring.WellFormed (i.1, endpoints i, i.1)

private theorem simple_iff (i : Inst) :
    Simple i ↔ (endpoints i).Nodup ∧
      ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ endpoints i := by
  simp only [Simple, GraphColoring.WellFormed, endpoints, List.forall_mem_map]

private theorem edge_count {i : Inst} (h : Simple i) :
    Nat.card (Graph i).edgeSet = (endpoints i).length := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← List.toFinset_card_of_nodup h.1]
  symm
  have H := fun e (he : e ∈ (endpoints i).toFinset) => h.2 e (List.mem_toFinset.mp he)
  refine Finset.card_bij (fun e he => s((⟨e.1, (H e he).1⟩ : Fin i.1),
    (⟨e.2, (H e he).2.1⟩ : Fin i.1))) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset, mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    exact ⟨fun heq => (H e he).2.2.1 (congrArg Fin.val heq), .inl (List.mem_toFinset.mp he)⟩
  · intro e he f hf heq
    simp only [Sym2.eq_iff, Fin.mk.injEq] at heq
    rcases heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact ((H e he).2.2.2 (by rw [h₁, h₂]; exact List.mem_toFinset.mp hf)).elim
  · rintro ⟨u, v⟩ huv
    rw [mem_edgeFinset, mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at huv
    rcases huv.2 with h | h
    · exact ⟨_, List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem adj_joins {i : Inst} {u v : Fin i.1} (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, Joins u v e := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at h
  rcases h.2 with h | h
  · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
    exact ⟨e, he, .inl (Prod.mk.inj h'.symm)⟩
  · obtain ⟨e, he, h'⟩ := List.mem_map.mp h
    exact ⟨e, he, .inr (Prod.mk.inj h'.symm).symm⟩

private theorem joins_adj {i : Inst} (h : Simple i) {u v : Fin i.1} {e : ℕ × ℕ × ℕ}
    (he : e ∈ i.2.1) (hj : Joins u v e) : (Graph i).Adj u v := by
  have hem : (e.1, e.2.1) ∈ endpoints i := List.mem_map.mpr ⟨e, he, rfl⟩
  have hn := (h.2 _ hem).2.2.1
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Ne, ← Fin.val_inj]
  rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]; exact ⟨hn, .inl hem⟩
  · rw [ha, hb]; exact ⟨Ne.symm hn, .inr hem⟩

private theorem joins_length {i : Inst} (h : Simple i) {u v : Fin i.1} {e : ℕ × ℕ × ℕ}
    (he : e ∈ i.2.1) (hj : Joins u v e) : edgeLength i s(u, v) = e.2.2 := by
  have hem : (e.1, e.2.1) ∈ endpoints i := List.mem_map.mpr ⟨e, he, rfl⟩
  have heq : s(u, v).map Fin.val = s(e.1, e.2.1) := Sym2.eq_iff.mpr hj
  unfold edgeLength
  rw [heq]
  cases hf : i.2.1.find? (fun f => decide (s(e.1, e.2.1) = s(f.1, f.2.1))) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf e he)
  | some f =>
    have hmem := List.mem_of_find?_eq_some hf
    have heq' := List.find?_some hf
    simp only [decide_eq_true_eq, Sym2.eq_iff] at heq'
    rcases heq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ h.1)).mp h.1
      have : e = f := hinj e he f hmem (Prod.ext ha hb)
      subst f
      rfl
    · exact ((h.2 _ hem).2.2.2 (by rw [ha, hb]; exact List.mem_map.mpr ⟨f, hmem, rfl⟩)).elim

private theorem span_range {a n : ℕ} {vs : List ℕ}
    (h : Span (fun u v => u + 1 = v) a vs n) :
    ∀ x, x ∈ a :: vs ↔ a ≤ x ∧ x < n := by
  induction vs generalizing a with
  | nil =>
    have := span_nil.mp h
    intro x
    simp only [List.mem_singleton]
    omega
  | cons b vs ih =>
    obtain ⟨hab, h'⟩ := span_cons.mp h
    intro x
    have := ((ih h' b).mp (by simp)).2
    rw [List.mem_cons, ih h']
    omega

private theorem endpoints_match {es : Pairs} {l : List (ℕ × ℕ × ℕ)}
    (h : List.Forall₂ (fun e f => e.1 = f.1 ∧ e.2.1 = f.2) l es) :
    es = l.map fun e => (e.1, e.2.1) := by
  induction h with
  | nil => rfl
  | cons he _ ih => exact congrArg₂ List.cons (Prod.ext he.1 he.2).symm ih

private theorem tree_sound {i : Inst} {es cs : Pairs} {vs ds : List ℕ}
    (h : TreeCheck i es cs vs ds) : WellFormed i ∧ ∀ u, u ∈ 0 :: vs ↔ u < i.1 := by
  obtain ⟨he, hc, hl, hw, hv, hr⟩ := h
  have : es = endpoints i := endpoints_match he
  subst es
  have hs : Simple i := (GraphColoring.Verification.sound hc).1
  have hvs (u : ℕ) : u ∈ 0 :: vs ↔ u < i.1 := by simpa using span_range hv u
  have hn := (hvs 0).mp (by simp)
  let root : Fin i.1 := ⟨0, hn⟩
  have hreach (u : Fin i.1) : (Graph i).Reachable root u := by
    induction u using WellFounded.induction (measure (fun v : Fin i.1 => ds.getD v 0)).wf with
    | h u ih =>
      rcases List.mem_cons.mp ((hvs u).mpr u.isLt) with h₀ | hu
      · rw [show u = root from Fin.ext h₀]
      obtain ⟨v, hvm, hd, e, hem, hj⟩ := hr _ hu
      let w : Fin i.1 := ⟨v, (hvs v).mp hvm⟩
      exact (ih w hd).trans (joins_adj (u := u) (v := w) hs hem hj).symm.reachable
  refine ⟨⟨(simple_iff i).mp hs, hw, isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩⟩, hvs⟩
  · have : Nonempty (Fin i.1) := ⟨root⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  · rw [edge_count hs, Nat.card_fin]
    exact hl

private theorem tree_complete {i : Inst} (h : WellFormed i) :
    ∃ cs vs ds, TreeCheck i (endpoints i) cs vs ds ∧ 0 :: vs = List.range i.1 ∧
      (bitEncode (endpoints i)).length ≤ i.1 * (6 * i.1 + 3) ∧
      (bitEncode cs).length ≤ i.1 * (6 * (2 * i.1) + 3) ∧
      (bitEncode vs).length ≤ i.1 * (2 * i.1 + 1) ∧
      (bitEncode ds).length ≤ i.1 * (2 * i.1 + 1) := by
  classical
  have hs := (simple_iff i).mpr h.1
  have ht := h.2.2.connected
  have he := (isTree_iff_connected_and_card.mp h.2.2).2
  rw [edge_count hs, Nat.card_fin] at he
  have hn : 0 < i.1 := by omega
  let root : Fin i.1 := ⟨0, hn⟩
  have hcol : GraphColoring.GraphColoringFeasible (i.1, endpoints i, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph, Graph] using
      (Graph i).colorable_of_fintype
  obtain ⟨cs, hc, hcl, hcb⟩ := GraphColoring.Verification.complete hs hcol
  let vs := (List.range i.1).tail
  have hv : 0 :: vs = List.range i.1 := by
    unfold vs
    generalize i.1 = n at hn ⊢
    cases n with
    | zero => omega
    | succ n => rw [List.range_succ_eq_map]; rfl
  let ds := List.ofFn ((Graph i).dist root)
  have hd (v : Fin i.1) : ds.getD v 0 = (Graph i).dist root v := by
    rw [List.getD_eq_getElem _ _ (by simp [ds])]
    simp [ds]
  refine ⟨cs, vs, ds, ⟨?_, hc, he, h.2.1, ?_, ?_⟩, hv, ?_, ?_, ?_, ?_⟩
  · unfold endpoints
    generalize i.2.1 = l
    induction l with
    | nil => exact .nil
    | cons e l ih => exact .cons ⟨rfl, rfl⟩ ih
  · unfold Span
    rw [hv, ← List.range_succ, List.isChain_range_succ]
    exact fun _ _ => rfl
  · intro u hu
    have hu' : u < i.1 := List.mem_range.mp (hv ▸ List.mem_cons_of_mem 0 hu)
    have hnd : (0 :: vs).Nodup := hv.symm ▸ List.nodup_range
    have hne : (⟨u, hu'⟩ : Fin i.1) ≠ root := fun e =>
      (List.nodup_cons.mp hnd).1 (by rw [← show u = 0 from congrArg Fin.val e]; exact hu)
    obtain ⟨v, ha, hvd⟩ := SimpleGraph.exists_parent ht hne
    refine ⟨v, by rw [hv]; exact List.mem_range.mpr v.isLt, ?_, adj_joins ha⟩
    change ds.getD v 0 < ds.getD (⟨u, hu'⟩ : Fin i.1) 0
    rw [hd, hd, ← hvd]
    omega
  · exact (GraphColoring.Verification.witness_length_le (endpoints i) i.1 fun e hem =>
      ⟨(hs.2 e hem).1, (hs.2 e hem).2.1⟩).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (GraphColoring.Verification.witness_length_le cs (2 * i.1) fun e hem => by
      obtain ⟨h₁, h₂⟩ := hcb e hem
      constructor <;> omega).trans (Nat.mul_le_mul_right _ (by omega))
  · exact bounded_nat_list_encode_length_le _ _ (by simp [vs]) fun v hvm =>
      List.mem_range.mp (hv ▸ List.mem_cons_of_mem 0 hvm)
  · apply bounded_nat_list_encode_length_le _ _ (by simp [ds])
    intro d hm
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hm
    obtain ⟨p, hp, hl⟩ := ht.exists_path_of_dist root v
    simpa [hl] using hp.length_lt

/-! ### Soundness of the routes -/

private abbrev Demand (i : Inst) := {v : Fin i.1 // 0 < weight i v}

private def load {i : Inst} (S : Finset (Demand i)) : ℕ := ∑ v ∈ S, weight i v.1

private def travel {i : Inst} {u v : Fin i.1} (w : (Graph i).Walk u v) : ℕ :=
  i.2.2.2.2.2.1 * (w.edges.map (edgeLength i)).sum

private theorem marked_cons {q : Stop} {l : List Stop} {u : ℕ} :
    Marked (q :: l) u ↔ (q.1 = u ∧ q.2.2.2.1 = 1) ∨ Marked l u := by simp [Marked]

private theorem load_bound {i : Inst} {l : List Stop} {p : Stop}
    (h : Span (Step i) p l (blank 0 0 0)) (S : Finset (Demand i))
    (hs : ∀ v ∈ S, Marked l v.1) : load S ≤ p.2.1 := by
  induction l generalizing p S with
  | nil =>
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      simpa [Marked] using hs v hv
    simp [this, load]
  | cons q l ih =>
    obtain ⟨⟨-, -, hw⟩, ht⟩ := span_cons.mp h
    by_cases hm : ∃ v ∈ S, q.1 = v.1.val ∧ q.2.2.2.1 = 1
    · obtain ⟨v, hv, he, hf⟩ := hm
      have hrest : load (S.erase v) ≤ q.2.1 := by
        apply ih ht
        intro w hw
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
        exact (marked_cons.mp (hs w hmem)).resolve_left fun h =>
          hne (Subtype.ext (Fin.ext (h.1.symm.trans he)))
      have hl : load (S.erase v) + weight i v.1 = load S := Finset.sum_erase_add _ _ hv
      rcases hw with ⟨h₀, -⟩ | ⟨-, h₁⟩
      · omega
      rw [he] at h₁
      change q.2.1 + weight i v.1 = p.2.1 at h₁
      omega
    · have hrest := ih ht S fun v hv => (marked_cons.mp (hs v hv)).resolve_left
        fun h => hm ⟨v, hv, h⟩
      rcases hw with ⟨-, he⟩ | ⟨-, he⟩ <;> omega

private theorem step_sound {i : Inst} (hs : Simple i) {p q : Stop} {u : Fin i.1}
    (hu : p.1 = u.val) (h : Step i p q) :
    ∃ v : Fin i.1, q.1 = v.val ∧ ∃ w : (Graph i).Walk u v,
      travel w + q.2.2.1 = p.2.2.1 := by
  obtain ⟨hmove, hb, -⟩ := h
  rcases hmove with ⟨he, hz⟩ | ⟨e, he, hj, ht⟩
  · exact ⟨u, he.symm.trans hu, .nil, by simpa [travel, hz] using hb⟩
  have hv : q.1 < i.1 := by
    obtain ⟨h₁, h₂, -⟩ := ((simple_iff i).mp hs).2 e he
    rcases hj with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  let v : Fin i.1 := ⟨q.1, hv⟩
  have hj' : Joins u v e := hu ▸ hj
  refine ⟨v, rfl, .cons (joins_adj hs he hj') .nil, ?_⟩
  have hc : i.2.2.2.2.2.1 * e.2.2 = q.2.2.2.2.1 := mul_sound ht
  simp [travel, joins_length hs he hj', hc, add_comm, hb]

private theorem walk_sound {i : Inst} (hs : Simple i) {r : Fin i.1} (hr : r.val = 0)
    {l : List Stop} {p : Stop} {u : Fin i.1} (hu : p.1 = u.val)
    (h : Span (Step i) p l (blank 0 0 0)) :
    ∃ w : (Graph i).Walk u r, travel w = p.2.2.1 ∧
      ∀ v : Fin i.1, Marked l v → v ∈ w.support := by
  induction l generalizing p u with
  | nil =>
    obtain ⟨v, hv, w, hw⟩ := step_sound hs hu (span_nil.mp h)
    have : v = r := Fin.ext (hv.symm.trans hr.symm)
    subst v
    exact ⟨w, by simpa [blank] using hw, by simp [Marked]⟩
  | cons q l ih =>
    obtain ⟨hs', ht⟩ := span_cons.mp h
    obtain ⟨v, hv, w, hw⟩ := step_sound hs hu hs'
    obtain ⟨w', hw', hmem⟩ := ih hv ht
    refine ⟨w.append w', ?_, fun x hx => ?_⟩
    · simpa [travel, Walk.edges_append, mul_add, ← hw'] using
        (show travel w + travel w' = p.2.2.1 by rw [hw', hw])
    · rw [Walk.mem_support_append_iff]
      rcases marked_cons.mp hx with ⟨he, -⟩ | hx
      · rw [show x = v from Fin.ext (he.symm.trans hv)]
        exact .inl w.end_mem_support
      · exact .inr (hmem x hx)

private def charge (r : Route) : ℕ := r.2.2.2.2.1

private theorem fleet_budget {i : Inst} {rs : List Route} {p : Route}
    (h : Span Link p rs (depot 0)) (hok : ∀ r ∈ rs, RouteOk i r) :
    i.2.2.2.2.1 * rs.length + (rs.map charge).sum = p.2.2.1 := by
  induction rs generalizing p with
  | nil => simpa [Link, depot] using (span_nil.mp h).symm
  | cons r rs ih =>
    obtain ⟨h₁, h₂, -⟩ := hok r (by simp)
    obtain ⟨hl, ht⟩ := span_cons.mp h
    have ih' := ih ht fun s hs => hok s (by simp [hs])
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, charge]
    unfold Link at hl
    omega

private theorem sound {i : Inst} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ CapacitatedVehicleRoutingTreesFeasible i := by
  classical
  obtain ⟨ht, hvs⟩ := tree_sound h.1
  obtain ⟨hb, hl, hok, hcov⟩ := h.2
  let rs := c.2.2.2.2.2
  let r : Fin i.1 := ⟨0, (hvs 0).mp (by simp)⟩
  have hw (k : Fin rs.length) : ∃ w : (Graph i).Walk r r, travel w = charge (rs.get k) ∧
      ∀ v : Fin i.1, Picks (rs.get k) v → v ∈ w.support :=
    walk_sound ((simple_iff i).mpr ht.1) rfl rfl (hok _ (rs.get_mem k)).2.2.2
  choose C hC hv using hw
  have ha (v : Demand i) : ∃ k : Fin rs.length, Picks (rs.get k) v.1 := by
    obtain ⟨a, ha, hp⟩ := (hcov _ ((hvs v.1).mpr v.1.isLt)).resolve_left (Nat.ne_of_gt v.2)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨k, hp⟩
  choose s hs using ha
  refine ⟨ht, r, rfl, rs.length, C, s, fun v => hv _ _ (hs v), fun k => ?_, ?_⟩
  · obtain ⟨-, -, hQ, hst⟩ := hok _ (rs.get_mem k)
    refine le_trans (load_bound hst _ ?_) (le_of_not_gt hQ)
    intro v hvm
    rw [← (Finset.mem_filter.mp hvm).2]
    exact hs v
  · have hc : i.2.2.2.2.2.1 * ∑ k, ((C k).edges.map (edgeLength i)).sum =
        (rs.map charge).sum := by
      rw [Finset.mul_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
      exact Finset.sum_congr rfl fun k _ => hC k
    rw [hc, fleet_budget hl hok]
    exact le_of_not_gt hb

/-! ### Short walks

The objective need not bound the number of edges traversed. Split at the first visit to a
required vertex and shortcut just this prefix. Induction on the remaining required vertices
keeps every required visit, without assuming any edge has positive length.
-/

private theorem shorten {i : Inst} {u r : Fin i.1} (w : (Graph i).Walk u r)
    (S : Finset (Fin i.1)) (hs : ∀ v ∈ S, v ∈ w.support) :
    ∃ p : (Graph i).Walk u r, travel p ≤ travel w ∧ p.length ≤ (S.card + 1) * i.1 ∧
      ∀ v ∈ S, v ∈ p.support := by
  have hb {x y : Fin i.1} (q : (Graph i).Walk x y) :
      travel q.bypass ≤ travel q ∧ q.bypass.length < i.1 := by
    refine ⟨Nat.mul_le_mul_left _ ((q.edges_bypass_sublist_edges.map _).sum_le_sum
      (fun _ _ => Nat.zero_le _)), ?_⟩
    simpa using q.bypass_isPath.length_lt
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨w.bypass, (hb w).1, by simpa using (hb w).2.le, by simp⟩
    obtain ⟨v, hv, hm, hfirst⟩ := Walk.exists_mem_support_forall_mem_support_imp_eq
      (p := w) S ⟨a, Finset.mem_filter.mpr ⟨ha, hs a ha⟩⟩
    let q := w.takeUntil v hm
    let t := w.dropUntil v hm
    have he : q.append t = w := w.take_spec hm
    have hrest : ∀ x ∈ S.erase v, x ∈ t.support := by
      intro x hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      have hxw : x ∈ (q.append t).support := he.symm ▸ hs x hmem
      exact (Walk.mem_support_append_iff _ _).mp hxw |>.resolve_left
        fun h => hne (hfirst x hmem h)
    obtain ⟨p, hp, hl, hc⟩ := ih _ (Finset.erase_ssubset hv) t hrest
    refine ⟨q.bypass.append p, ?_, ?_, fun x hx => ?_⟩
    · calc
        _ = travel q.bypass + travel p := by simp [travel, mul_add]
        _ ≤ travel q + travel t := Nat.add_le_add (hb q).1 hp
        _ = travel (q.append t) := by simp [travel, mul_add]
        _ = travel w := congrArg travel he
    · rw [Walk.length_append, Nat.succ_mul, Nat.add_comm]
      rw [Finset.card_erase_add_one hv] at hl
      exact Nat.add_le_add hl (hb q).2.le
    · rw [Walk.mem_support_append_iff]
      by_cases hxv : x = v
      · exact .inl (hxv.symm ▸ q.bypass.end_mem_support)
      · exact .inr (hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩))

/-! ### Recording a walk

A pickup is a stationary step. The incoming edge of a genuine move has its own multiplication
trace, so only the *charged* distance needs a binary size bound, even when the rate is zero.
-/

private def stopBound {R : Type} [Semiring R] (M : R) : R :=
  10 * M + 5 + 2 * M * (2 * (3 * M + 1) + 1)

-- Bound the total number of bits by adding the lengths of the individual frames.
private theorem frame_budget {A : Type} [BitstringEncoding A] {l : List A} {n b : ℕ}
    (hn : l.length ≤ n) (hb : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ n * (2 * b + 1) := by
  let frames := (l.map bitEncode).map delimit
  change frames.flatten.length ≤ _
  rw [List.length_flatten]
  have hm : ∀ x ∈ frames.map List.length, x ≤ 2 * b + 1 := by
    simp only [frames, List.forall_mem_map, length_delimit]
    exact fun a ha => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hb a ha)) 1
  refine (List.sum_le_length_nsmul _ _ hm).trans ?_
  simpa [frames] using Nat.mul_le_mul_right (2 * b + 1) hn

private theorem stop_size {M u q b f a : ℕ} {t : Trace} (hu : u < M) (hq : q.size ≤ M)
    (hb : b.size ≤ M) (hf : f ≤ 1) (ha : a.size ≤ M) (ht : t.length ≤ 2 * M)
    (hs : ∀ v ∈ t, v.1.size ≤ M ∧ v.2.size ≤ M) :
    (bitEncode ((u, q, b, f, a, t) : Stop)).length ≤ stopBound M := by
  have h₁ : u.size ≤ M := Nat.size_le.mpr (hu.trans Nat.lt_two_pow_self)
  have h₂ := Nat.size_le_size hf
  rw [Nat.size_one] at h₂
  have h₃ : (bitEncode t).length ≤ 2 * M * (2 * (3 * M + 1) + 1) := by
    apply frame_budget ht
    intro v hv
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    obtain ⟨hv₁, hv₂⟩ := hs v hv
    omega
  change (delimit (bitEncode u) ++ (delimit (bitEncode q) ++ (delimit (bitEncode b) ++
    (delimit (bitEncode f) ++ (delimit (bitEncode a) ++ bitEncode t))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, stopBound]
  omega

private def Recorded (i : Inst) (M : ℕ) (u : Fin i.1) (S : Finset (Demand i)) (b n : ℕ) : Prop :=
  ∃ l : List Stop, Span (Step i) (blank u (load S) b) l (blank 0 0 0) ∧
    (∀ v ∈ S, Marked l v.1) ∧ l.length ≤ n ∧ ∀ q ∈ l, (bitEncode q).length ≤ stopBound M

private theorem prepend {i : Inst} {p q : Stop} {l : List Stop} (h : Step i p q)
    (ht : Span (Step i) (blank q.1 q.2.1 q.2.2.1) l (blank 0 0 0)) :
    Span (Step i) p (q :: l) (blank 0 0 0) := by
  refine span_cons.mpr ⟨h, ?_⟩
  cases l with
  | nil => rw [span_nil] at ht ⊢; exact ht
  | cons _ _ => rw [span_cons] at ht ⊢; exact ht

private theorem pickup {i : Inst} {M b n : ℕ} (hn : i.1 ≤ M) (hb : b.size ≤ M)
    {u : Fin i.1} {S : Finset (Demand i)} (hq : (load S).size ≤ M)
    (h : ∀ T ⊆ S, (∀ v ∈ T, v.1 ≠ u) → Recorded i M u T b n) :
    Recorded i M u S b (n + 1) := by
  by_cases he : ∃ v ∈ S, v.1 = u
  · obtain ⟨v, hv, rfl⟩ := he
    obtain ⟨l, hl, hm, hlen, hs⟩ := h (S.erase v) (Finset.erase_subset _ _)
      fun x hx heq => (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
    have he : load (S.erase v) + weight i v.1 = load S := Finset.sum_erase_add _ _ hv
    let q : Stop := (v.1.val, load (S.erase v), b, 1, 0, [])
    refine ⟨q :: l, prepend ⟨.inl ⟨rfl, rfl⟩, rfl, .inr ⟨rfl, he⟩⟩ hl,
      fun x hx => ?_, Nat.succ_le_succ hlen, ?_⟩
    · by_cases hxv : x = v
      · subst x; exact marked_cons.mpr (.inl ⟨rfl, rfl⟩)
      exact marked_cons.mpr (.inr (hm _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)))
    · rw [List.forall_mem_cons]
      exact ⟨stop_size (v.1.isLt.trans_le hn) ((Nat.size_le_size (by omega)).trans hq)
        hb le_rfl (by simp) (by simp) (by simp), hs⟩
  · obtain ⟨l, hl, hm, hlen, hs⟩ := h S (Finset.Subset.refl _)
      fun x hx hxu => he ⟨x, hx, hxu⟩
    exact ⟨l, hl, hm, hlen.trans (Nat.le_succ _), hs⟩

private theorem record_walk {i : Inst} (hs : Simple i) {M : ℕ} (hn : i.1 ≤ M)
    (hβ : i.2.2.2.2.2.1.size ≤ M) {u r : Fin i.1} (hr : r.val = 0)
    (w : (Graph i).Walk u r) (S : Finset (Demand i)) (hv : ∀ v ∈ S, v.1 ∈ w.support)
    (hq : (load S).size ≤ M) (hb : (travel w).size ≤ M) :
    Recorded i M u S (travel w) (2 * w.length + 1) := by
  induction w generalizing S with
  | nil =>
    apply pickup hn hb hq
    intro T ht hne
    have : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hne x hx (by simpa using hv _ (ht hx))
    subst T
    exact ⟨[], span_nil.mpr (by simp [Step, blank, travel, load, hr]), by simp⟩
  | @cons u v r ha w ih =>
    apply pickup hn hb hq
    intro T ht hne
    have hv' : ∀ x ∈ T, x.1 ∈ w.support := by
      intro x hx
      exact (List.mem_cons.mp (hv x (ht hx))).resolve_left (hne x hx)
    have hq' : (load T).size ≤ M :=
      (Nat.size_le_size (Finset.sum_le_sum_of_subset_of_nonneg ht
        (fun _ _ _ => Nat.zero_le _))).trans hq
    obtain ⟨e, hem, hj⟩ := adj_joins ha
    let a := i.2.2.2.2.2.1 * e.2.2
    have hcost : travel w + a = travel (Walk.cons ha w) := by
      simp [travel, a, joins_length hs hem hj, mul_add, add_comm]
    have ha' : a.size ≤ M := (Nat.size_le_size (by omega)).trans hb
    have hb' : (travel w).size ≤ M := (Nat.size_le_size (by omega)).trans hb
    obtain ⟨l, hl, hm, hlen, hsmall⟩ := ih hr T hv' hq' hb'
    obtain ⟨t, ht', htl, hts⟩ := mul_complete e.2.2 _ M (Nat.size_le.mp hβ)
    let q : Stop := (v.val, load T, travel w, 0, a, t)
    refine ⟨q :: l, prepend ⟨.inr ⟨e, hem, hj, ht'⟩, hcost, .inl ⟨rfl, rfl⟩⟩ hl,
      fun x hx => marked_cons.mpr (.inr (hm x hx)), ?_, ?_⟩
    · simp only [List.length_cons, Walk.length_cons]; omega
    · rw [List.forall_mem_cons]
      refine ⟨stop_size (v.isLt.trans_le hn) hq' hb' (by decide) ha' htl ?_, hsmall⟩
      intro x hx
      exact ⟨(Nat.size_le_size (hts _ hx).1).trans hβ,
        (Nat.size_le_size (hts _ hx).2).trans ha'⟩

/-! ### Bounding the whole certificate -/

private def routeBound {R : Type} [Semiring R] (M : R) : R :=
  10 * M + 5 + (2 * ((M + 1) * M) + 1) * (2 * stopBound M + 1)

private def certBound {R : Type} [Semiring R] (M : R) : R :=
  2 * (M * (6 * M + 3)) + 2 * (M * (6 * (2 * M) + 3)) +
  4 * (M * (2 * M + 1)) + 2 * M + 5 + M * (2 * routeBound M + 1)

private def Small (i : Inst) (M : ℕ) : Prop :=
  i.1 ≤ M ∧ i.2.2.2.1.size ≤ M ∧ i.2.2.2.2.2.1.size ≤ M ∧ i.2.2.2.2.2.2.size ≤ M

private theorem small_of_decode {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) : Small i (x.length + 1) := by
  obtain ⟨n, es, ws, q, a, d, b⟩ := i
  obtain ⟨_, _, rfl, -, h₁⟩ := decoded_pair_parts hx
  obtain ⟨_, _, rfl, -, h₂⟩ := decoded_pair_parts h₁
  obtain ⟨_, _, rfl, hws, h₃⟩ := decoded_pair_parts h₂
  obtain ⟨Q, _, rfl, hq, h₄⟩ := decoded_pair_parts h₃
  obtain ⟨_, _, rfl, -, h₅⟩ := decoded_pair_parts h₄
  obtain ⟨D, B, rfl, hd, hb⟩ := decoded_pair_parts h₅
  have hn : ws.length = n := hw.2.1
  have := decoded_list_length_le hws
  have hQ := Cslib.Complexity.FramedCNF.length_normalizeNat_le Q
  have hD := Cslib.Complexity.FramedCNF.length_normalizeNat_le D
  have hB := Cslib.Complexity.FramedCNF.length_normalizeNat_le B
  simp only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] at hQ hD hB
  simp only [Small, List.length_append, length_delimit, ← Option.some.inj hq,
    ← Option.some.inj hd, ← Option.some.inj hb]
  omega

private theorem route_size {a b c q d M : ℕ} {l : List Stop} (ha : a.size ≤ M)
    (hb : b.size ≤ M) (hc : c.size ≤ M) (hq : q.size ≤ M) (hd : d.size ≤ M)
    (hl : l.length ≤ 2 * ((M + 1) * M) + 1) (hs : ∀ p ∈ l, (bitEncode p).length ≤ stopBound M) :
    (bitEncode ((a, b, c, q, d, l) : Route)).length ≤ routeBound M := by
  have h := frame_budget hl hs
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode c) ++
    (delimit (bitEncode q) ++ (delimit (bitEncode d) ++ bitEncode l))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, routeBound]
  omega

private theorem record_fleet {i : Inst} (hs : Simple i) {M : ℕ} (hm : Small i M)
    {r : Fin i.1} (hr : r.val = 0) {m : ℕ} (C : Fin m → (Graph i).Walk r r)
    (s : Demand i → Fin m) (hv : ∀ v, v.1 ∈ (C (s v)).support)
    (hq : ∀ k, load (Finset.univ.filter (fun v => s v = k)) ≤ i.2.2.2.1)
    (U : Finset (Fin m)) (hb : ∑ k ∈ U, (i.2.2.2.2.1 + travel (C k)) ≤ i.2.2.2.2.2.2) :
    ∃ (b : ℕ) (rs : List Route), b ≤ ∑ k ∈ U, (i.2.2.2.2.1 + travel (C k)) ∧
      Span Link (depot b) rs (depot 0) ∧ (∀ a ∈ rs, RouteOk i a) ∧
      (∀ v : Demand i, s v ∈ U → ∃ a ∈ rs, Picks a v.1) ∧ rs.length = U.card ∧
      ∀ a ∈ rs, (bitEncode a).length ≤ routeBound M := by
  classical
  obtain ⟨hn, hQ, hβ, hB⟩ := hm
  induction U using Finset.induction_on with
  | empty => exact ⟨0, [], by simp [span_nil, Link, depot]⟩
  | @insert k U hk ih =>
    rw [Finset.sum_insert hk] at hb
    obtain ⟨b, rs, hcost, hlink, hok, hcov, hlen, hsize⟩ := ih (by omega)
    let S := Finset.univ.filter fun v => s v = k
    let T := (C k).support.toFinset
    obtain ⟨p, hp, hpl, hpv⟩ := shorten (C k) T (by simp [T])
    have hT : T.card ≤ M := (show T.card ≤ i.1 by simpa using T.card_le_univ).trans hn
    have hpl' := hpl.trans (Nat.mul_le_mul (Nat.succ_le_succ hT) hn)
    have hv' : ∀ v ∈ S, v.1 ∈ p.support := by
      intro v h
      refine hpv _ (List.mem_toFinset.mpr ?_)
      rw [← (Finset.mem_filter.mp h).2]
      exact hv v
    have hq' : (load S).size ≤ M := (Nat.size_le_size (hq k)).trans hQ
    have size (n : ℕ) (h : n ≤ i.2.2.2.2.2.2) : n.size ≤ M := (Nat.size_le_size h).trans hB
    have hd := size (travel p) (by omega)
    obtain ⟨l, hl, hlv, hll, hls⟩ := record_walk hs hn hβ hr p S hv' hq' hd
    let a : Route := (b + travel p + i.2.2.2.2.1, b + travel p, b, load S, travel p, l)
    have ha : RouteOk i a := ⟨rfl, rfl, not_lt.mpr (hq k), by simpa [hr] using hl⟩
    have ha' : (bitEncode a).length ≤ routeBound M :=
      route_size (size _ (by omega)) (size _ (by omega)) (size _ (by omega)) hq' hd
        (hll.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hpl'))) hls
    refine ⟨a.1, a :: rs, ?_, span_cons.mpr ⟨rfl, ?_⟩, List.forall_mem_cons.mpr ⟨ha, hok⟩,
      ?_, by simp [hlen, hk], List.forall_mem_cons.mpr ⟨ha', hsize⟩⟩
    · rw [Finset.sum_insert hk]
      dsimp only [a]
      omega
    · cases rs with
      | nil => rw [span_nil] at hlink ⊢; exact hlink
      | cons _ _ => rw [span_cons] at hlink ⊢; exact hlink
    · intro v h
      rcases Finset.mem_insert.mp h with he | he
      · exact ⟨a, List.mem_cons_self, hlv v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
      obtain ⟨a', hm, hc⟩ := hcov v he
      exact ⟨a', List.mem_cons_of_mem _ hm, hc⟩

private theorem complete {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CapacitatedVehicleRoutingTreesFeasible i) :
    ∃ c : Cert, Accept i c ∧ (bitEncode c).length ≤ certBound (x.length + 1) := by
  classical
  let M := x.length + 1
  have hm : Small i M := small_of_decode hx hw
  obtain ⟨cs, vs, ds, ht, hv, he, hc, hvs, hds⟩ := tree_complete hw
  obtain ⟨r, hr, m, C, s, hvisit, hQ, hbudget⟩ := hf
  -- Drop all unused vehicles before writing the certificate.
  let U := Finset.univ.image s
  have hu : U.card ≤ i.1 := Finset.card_image_le.trans (by
    rw [Finset.card_univ]
    simpa using Fintype.card_subtype_le (fun v : Fin i.1 => 0 < weight i v))
  have hb : ∑ k ∈ U, (i.2.2.2.2.1 + travel (C k)) ≤ i.2.2.2.2.2.2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun _ _ _ => Nat.zero_le _)) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
    simpa only [travel, ← Finset.mul_sum] using hbudget
  obtain ⟨b, rs, hcost, hl, hok, hcov, hlen, hsize⟩ :=
    record_fleet ((simple_iff i).mpr hw.1) hm hr C s hvisit hQ U hb
  refine ⟨(endpoints i, cs, vs, ds, b, rs), ⟨ht, not_lt.mpr (hcost.trans hb), hl, hok, ?_⟩, ?_⟩
  · intro v hm
    have hvn : v < i.1 := List.mem_range.mp (hv ▸ hm)
    by_cases h : i.2.2.1.getD v 0 = 0
    · exact .inl h
    let u : Demand i := ⟨⟨v, hvn⟩, Nat.pos_of_ne_zero h⟩
    exact .inr (hcov u (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
  · have hn := hm.1
    have hbs := (Nat.size_le_size (hcost.trans hb)).trans hm.2.2.2
    have hrl : rs.length ≤ M := hlen.le.trans (hu.trans hn)
    have hrl' := frame_budget hrl hsize
    have he' := he.trans (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hn) 3))
    have hc' := hc.trans (Nat.mul_le_mul hn (Nat.add_le_add_right
      (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 2 hn)) 3))
    have hvd := Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1)
    have hvs' := hvs.trans hvd
    have hds' := hds.trans hvd
    change (delimit (bitEncode (endpoints i)) ++ (delimit (bitEncode cs) ++
      (delimit (bitEncode vs) ++ (delimit (bitEncode ds) ++ (delimit (bitEncode b) ++
        bitEncode rs))))).length ≤ certBound M
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, certBound]
    omega

/-! ### Checking arbitrary bit strings -/

private theorem verifier :
    ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨t, ht, ht'⟩ := polyAccept
  have hi : PolyDecodable Inst := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  let V := fun q : List Bool × List Bool => (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hp := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp ht)
    refine polyFromRaw hp fun ⟨x, w⟩ => ?_
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [V, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · cases hx : bitDecode (α := Inst) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c =>
        have h := ht' (delimit x ++ w) (i, c) (by
          rw [bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
          simp only [hx, hw, Option.bind_some, Option.map_some])
        simpa [V, hx, hw] using h

/-- **CAPACITATED VEHICLE ROUTING ON TREES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem capacitatedVehicleRoutingTrees_mem_NP :
    capacitatedVehicleRoutingTreesDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, hv⟩ := verifier
  refine ⟨certBound (Polynomial.X + 1), V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [capacitatedVehicleRoutingTreesDec, hx, hv]
  | some i =>
    simp only [capacitatedVehicleRoutingTreesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      refine ⟨bitEncode c, ?_, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
      simpa [certBound, routeBound, stopBound] using hl
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (hv _ _).mp hw
      have : j = i := Option.some.inj (hj.symm.trans hx)
      subst j
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
