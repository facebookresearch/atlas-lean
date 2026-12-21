/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn

/-!
# NP membership of the two-machine unit flow shop with chains and weights

Replace each start by the number of distinct earlier starts. Besides the resulting time and
machine matrices, a certificate gives upper bounds on completion times and the running cost.
Strict increase in completion along every arc witnesses acyclicity, even at weight zero.
A single list of indices supplies all three loops over jobs, stages and arcs. The verifier
checks coverage by successor closure; neither the order nor multiplicity of indices matters.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polyFromRaw)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule completionTime Prec)
open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance WellFormed)

private abbrev Word := List Bool
private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance
private abbrev Grid := List (List ℕ)
private abbrev Ticket := List ℕ × Grid × Grid × List ℕ × List ℕ
private abbrev Input := Shop × Ticket

/-! ### Checking formulas on possibly noncanonical inputs -/

section
variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

-- An output relation lets the same circuit describe either a payload or a truth value.
private def Circuit {Y : Type} [BitstringEncoding Y] (spec : A → Y → Prop) : Prop :=
  ∃ run : Word → Y, IsPolyTime run ∧ ∀ s a, bitDecode s = some a → spec a (run s)

private abbrev Port (f : A → B) := Circuit fun a (w : Word) => bitDecode w = some (f a)
private abbrev Test (p : A → Prop) := Circuit fun a (b : Bool) => (b = true ↔ p a)

private theorem joinDecode {x y : Word} {a : A} {b : B} (h : bitDecode x = some a)
    (k : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (w, t) => match bitDecode (α := A) w, bitDecode (α := B) t with
      | some i, some j => some (i, j)
      | _, _ => none) = some (a, b)
  simp [undelimit_delimit, h, k]

private theorem raw : IsPolyTime (fun s : Word => s) := polyDecode polyEncode

private theorem source : Port (id : A → A) := ⟨_, raw, fun _ _ e => e⟩

private theorem lit (n : ℕ) : Port (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem splitPort {f : A → B × D} (h : Port f) :
    Port (fun a => (f a).1) ∧ Port (fun a => (f a).2) := by
  obtain ⟨_, ht, hs⟩ := h
  exact ⟨⟨_, ht.comp polyFirstFrame, fun s a e => (decode_pair_fields (hs s a e)).1⟩,
    ⟨_, ht.comp polyAfterFrame, fun s a e => (decode_pair_fields (hs s a e)).2⟩⟩

private theorem Port.pre {f : A → B} (hf : Port f) {g : B → D} (hg : Port g) :
    Port (fun a => g (f a)) := by
  obtain ⟨_, p, hp⟩ := hf
  obtain ⟨_, t, ht⟩ := hg
  exact ⟨_, p.comp t, fun s a e => ht _ _ (hp s a e)⟩

private theorem Port.up {f : A → B} (hf : Port f) (D : Type) [BitstringEncoding D] :
    Port (fun a : A × D => f a.1) := (splitPort source).1.pre hf

variable {u v : A → ℕ} {l : A → List B} {p q : A → Prop}

private theorem Port.arith (op : ℕ → ℕ → ℕ)
    (impl : ∀ {x y : Word → Word}, IsPolyTime x → IsPolyTime y →
      IsPolyTime fun s => encodeNat (op (decodeNat (x s)) (decodeNat (y s))))
    (a : Port u) (b : Port v) : Port (fun z => op (u z) (v z)) := by
  obtain ⟨x, px, hx⟩ := a
  obtain ⟨y, py, hy⟩ := b
  refine ⟨_, impl px py, fun s z e => ?_⟩
  dsimp only
  have ex : decodeNat (x s) = u z := Option.some.inj (hx s z e)
  have ey : decodeNat (y s) = v z := Option.some.inj (hy s z e)
  rw [ex, ey]
  exact bitDecode_bitEncode _

private theorem Port.plus (a : Port u) (b : Port v) : Port fun z => u z + v z :=
  Port.arith Nat.add polyEncodeAdd a b

private theorem Port.times (a : Port u) (b : Port v) : Port fun z => u z * v z :=
  Port.arith Nat.mul polyEncodeMul a b

private theorem Port.less (a : Port u) (b : Port v) : Test fun z => u z < v z := by
  obtain ⟨x, px, hx⟩ := a
  obtain ⟨y, py, hy⟩ := b
  refine ⟨_, polyNatLt px py, fun s z e => ?_⟩
  dsimp only
  have ex : decodeNat (x s) = u z := Option.some.inj (hx s z e)
  have ey : decodeNat (y s) = v z := Option.some.inj (hy s z e)
  rw [decide_eq_true_eq, ex, ey]

private theorem Port.inRange (a : Port u) (b : Port l) : Test fun z => u z < (l z).length := by
  obtain ⟨x, px, hx⟩ := a
  obtain ⟨_, py, hy⟩ := b
  refine ⟨_, polyFrameLt px py, fun s z e => ?_⟩
  dsimp only
  have ex : decodeNat (x s) = u z := Option.some.inj (hx s z e)
  rw [frameLt_decode (hy s z e), decide_eq_true_eq, ex]

private theorem Port.readAt (b : Port l) (a : Port u) (d : B) :
    Port fun z => (l z).getD (u z) d := by
  obtain ⟨x, px, hx⟩ := a
  obtain ⟨_, py, hy⟩ := b
  refine ⟨_, polyIte (polyFrameLt px py) (polyFrameAt px py) (polyConst (bitEncode d)), ?_⟩
  intro s z e
  dsimp only
  have ex : decodeNat (x s) = u z := Option.some.inj (hx s z e)
  simp only [← ex, frameLt_decode (hy s z e), decide_eq_true_eq]
  split
  next h => rw [List.getD_eq_getElem _ _ h]; exact frameAt_decode (hy s z e) h
  next h => rw [List.getD_eq_default _ _ (not_lt.mp h), bitDecode_bitEncode]

private theorem Test.via (a : Test p) (e : ∀ z, p z ↔ q z) : Test q := by
  obtain ⟨_, t, h⟩ := a
  exact ⟨_, t, fun s z hs => (h s z hs).trans (e z)⟩

private theorem Test.both (a : Test p) (b : Test q) : Test fun z => p z ∧ q z := by
  obtain ⟨_, t, h⟩ := a
  obtain ⟨_, r, k⟩ := b
  exact ⟨_, IsPolyTime.combine Bool.and t r, fun s z e =>
    Bool.and_eq_true_iff.trans (and_congr (h s z e) (k s z e))⟩

private theorem Test.neg (a : Test p) : Test fun z => ¬ p z := by
  obtain ⟨_, t, h⟩ := a
  exact ⟨_, polyNotB t, fun s z e => by simp [← h s z e]⟩

private theorem Test.given (a : Test p) (b : Test q) : Test fun z => p z → q z :=
  (a.both b.neg).neg.via fun _ => by tauto

private theorem Port.le (a : Port u) (b : Port v) : Test fun z => u z ≤ v z :=
  (b.less a).neg.via fun _ => not_lt

private theorem Port.same (a : Port u) (b : Port v) : Test fun z => u z = v z :=
  ((a.le b).both (b.le a)).via fun _ => le_antisymm_iff.symm

private theorem Port.every (b : Port l) {r : A → B → Prop}
    (body : Test fun z : A × B => r z.1 z.2) : Test fun z => ∀ i ∈ l z, r z i := by
  classical
  obtain ⟨_, pt, ht⟩ := b
  obtain ⟨g, pg, hg⟩ := body
  let f := fun s w => g (delimit s ++ w)
  have pf : IsPolyTime fun s => f (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp pg
  refine ⟨_, polyAllF (P := f) pf raw pt, fun s z hs => ?_⟩
  rw [allF_decode (Q := fun i => decide (r z i)) (ht s z hs) ?_]
  · simp
  · intro w i hi
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hg _ _ (joinDecode hs hi)

private theorem Port.member {ns : A → List ℕ} (a : Port u) (b : Port ns) :
    Test fun z => u z ∈ ns z := by
  have h := b.every (r := fun z i => ¬ u z = i)
    (((a.up ℕ).same (splitPort source).2).neg)
  exact h.neg.via fun z => by simp

private theorem Port.subset {xs ys : A → List ℕ} (x : Port xs) (y : Port ys) :
    Test fun z => (xs z).toFinset ⊆ (ys z).toFinset := by
  have h := x.every (r := fun z i => i ∈ ys z) ((splitPort source).2.member (y.up ℕ))
  exact h.via fun _ => by simp [Finset.subset_iff]

end

private def Covers (q : List ℕ) (n : ℕ) := ∀ i, i < n → i ∈ q

private def Loop {B : Type} (q : List ℕ) (l : List B) (r : ℕ → Prop) :=
  Covers q l.length ∧ ∀ j : Fin l.length, r j.val

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {qs : A → List ℕ} {ls : A → List B}

private theorem Port.loop (q : Port qs) (l : Port ls) {r : A → ℕ → Prop}
    (body : Test fun z : A × ℕ => r z.1 z.2) : Test fun z => Loop (qs z) (ls z) (r z) := by
  have j : Port (Prod.snd : A × ℕ → ℕ) := (splitPort source).2
  have k := j.plus (lit 1)
  have h := (((lit 0).inRange l).given ((lit 0).member q)).both
    (q.every (r := fun z i => (i + 1 < (ls z).length → i + 1 ∈ qs z) ∧
      (i < (ls z).length → r z i)) (((k.inRange (l.up ℕ)).given (k.member (q.up ℕ))).both
        ((j.inRange (l.up ℕ)).given body)))
  apply h.via
  intro z
  constructor
  · rintro ⟨base, step⟩
    have cov : Covers (qs z) (ls z).length := by
      intro i hi
      induction i with
      | zero => exact base hi
      | succ i ih => exact (step i (ih (by omega))).1 hi
    exact ⟨cov, fun i => (step i (cov i i.isLt)).2 i.isLt⟩
  · rintro ⟨cov, chk⟩
    exact ⟨cov 0, fun i _ => ⟨cov _, fun hi => chk ⟨i, hi⟩⟩⟩

private def Unique {D : Type} (q : List ℕ) (l : List B) (key : B → D) :=
  Covers q l.length ∧ (l.map key).Nodup

private theorem Port.unique {D : Type} (q : Port qs) (l : Port ls) (d : B) (key : B → D)
    (eq : ∀ {X : Type} [BitstringEncoding X] {f g : X → B}, Port f → Port g →
      Test fun x => key (f x) = key (g x)) : Test fun z => Unique (qs z) (ls z) key := by
  have i : Port (Prod.snd : A × ℕ → ℕ) := (splitPort source).2
  have j : Port (Prod.snd : (A × ℕ) × ℕ → ℕ) := (splitPort source).2
  have r := (l.up ℕ).readAt i d
  have s := ((l.up ℕ).up ℕ).readAt j d
  have h := q.loop l (r := fun z a => Loop (qs z) (ls z) fun b =>
    key ((ls z).getD a d) = key ((ls z).getD b d) → a = b)
    ((q.up ℕ).loop (l.up ℕ) (r := fun z b =>
      key ((ls z.1).getD z.2 d) = key ((ls z.1).getD b d) → z.2 = b)
      ((eq (r.up ℕ) s).given ((i.up ℕ).same j)))
  apply h.via
  intro z
  generalize ls z = t
  have e : (t.map key).Nodup ↔ ∀ i j : Fin t.length,
      key (t.getD i.val d) = key (t.getD j.val d) → i.val = j.val := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro hi i j hij
      rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at hij
      have hij' := hi (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) (by simpa using hij)
      exact congrArg (Fin.val (n := (t.map key).length)) hij'
    · intro hi i j hij
      have a : i.val < t.length := by simpa using i.isLt
      have b : j.val < t.length := by simpa using j.isLt
      exact Fin.ext (hi ⟨_, a⟩ ⟨_, b⟩ (by
        simp only [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b]
        simpa using hij))
  unfold Unique Loop
  rw [e]
  exact ⟨fun h => ⟨h.1, fun i => (h.2 i).2⟩, fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩⟩

end

/-! ### The local tests -/

private def cell (g : Grid) (j s : ℕ) := (g.getD j []).getD s 0

private def Shape (i : Shop) (c : Ticket) :=
  0 < i.1.length ∧ (∀ m ∈ i.1, 0 < m.length ∧ ∀ k ∈ m, k < 2) ∧
  Unique c.1 i.1 List.toFinset ∧ Unique c.1 i.2.2.1 Prod.fst ∧ Unique c.1 i.2.2.1 Prod.snd

private def Arcs (i : Shop) (c : Ticket) :=
  ∀ e ∈ i.2.2.1, e.1 < i.2.1.length ∧ e.2 < i.2.1.length ∧
    c.2.2.2.1.getD e.1 0 < c.2.2.2.1.getD e.2 0 ∧
    Loop c.1 i.1 fun s => c.2.2.2.1.getD e.1 0 ≤ cell c.2.1 e.2 s

private def Budget (i : Shop) (c : Ticket) :=
  Loop c.1 i.2.1 fun j =>
    c.2.2.2.2.getD j 0 + i.2.1.getD j 0 * c.2.2.2.1.getD j 0 ≤ c.2.2.2.2.getD (j + 1) 0 ∧
    c.2.2.2.2.getD (j + 1) 0 ≤ i.2.2.2

private def Slots (i : Shop) (c : Ticket) :=
  Loop c.1 i.2.1 fun j => Loop c.1 i.1 fun s =>
    cell c.2.2.1 j s ∈ i.1.getD s [] ∧ cell c.2.1 j s < c.2.2.2.1.getD j 0 ∧
    (s + 1 < i.1.length → cell c.2.1 j s < cell c.2.1 j (s + 1)) ∧
    Loop c.1 i.2.1 fun k => Loop c.1 i.1 fun t =>
      cell c.2.2.1 j s = cell c.2.2.1 k t → cell c.2.1 j s = cell c.2.1 k t → j = k ∧ s = t

private def Pass (z : Input) :=
  Shape z.1 z.2 ∧ Arcs z.1 z.2 ∧ Budget z.1 z.2 ∧ Slots z.1 z.2

private theorem Port.cellAt {A : Type} [BitstringEncoding A] {g : A → Grid} {j s : A → ℕ}
    (m : Port g) (a : Port j) (b : Port s) : Port (fun z => cell (g z) (j z) (s z)) :=
  (m.readAt a []).readAt b 0

private theorem lastVar {A B : Type} [BitstringEncoding A] [BitstringEncoding B] :
    Port (Prod.snd : A × B → B) := (splitPort source).2

private theorem testPass : Test Pass := by
  obtain ⟨i, c⟩ := splitPort (source (A := Input))
  obtain ⟨st, rest⟩ := splitPort i
  obtain ⟨w, tail⟩ := splitPort rest
  obtain ⟨ar, cap⟩ := splitPort tail
  obtain ⟨q, data⟩ := splitPort c
  obtain ⟨time, more⟩ := splitPort data
  obtain ⟨mach, vals⟩ := splitPort more
  obtain ⟨fin, cost⟩ := splitPort vals
  have j : Port (Prod.snd : Input × ℕ → ℕ) := lastVar
  have s : Port (Prod.snd : (Input × ℕ) × ℕ → ℕ) := lastVar
  unfold Pass Shape Arcs Budget Slots
  refine Test.both ?_ (Test.both ?_ (Test.both ?_ ?_))
  · refine ((lit 0).inRange st).both (Test.both ?_ (Test.both ?_ (Test.both ?_ ?_)))
    · apply st.every
      exact ((lit 0).inRange lastVar).both (lastVar.every (r := fun _ k => k < 2)
        (lastVar.less (lit 2)))
    · apply q.unique st []
      intro X _ f g x y
      exact ((x.subset y).both (y.subset x)).via fun _ => le_antisymm_iff.symm
    · apply q.unique ar (0, 0)
      intro X _ f g x y
      exact (splitPort x).1.same (splitPort y).1
    · apply q.unique ar (0, 0)
      intro X _ f g x y
      exact (splitPort x).2.same (splitPort y).2
  · apply ar.every
    obtain ⟨a, b⟩ := splitPort (lastVar (A := Input) (B := ℕ × ℕ))
    have u := (fin.up (ℕ × ℕ)).readAt a 0
    have v := (fin.up (ℕ × ℕ)).readAt b 0
    refine (a.inRange (w.up _)).both ((b.inRange (w.up _)).both ((u.less v).both ?_))
    apply (q.up (ℕ × ℕ)).loop (st.up _)
    exact (u.up ℕ).le (((time.up (ℕ × ℕ)).up ℕ).cellAt (b.up ℕ) lastVar)
  · apply q.loop w
    have next := (cost.up ℕ).readAt (j.plus (lit 1)) 0
    have charge := ((w.up ℕ).readAt j 0).times ((fin.up ℕ).readAt j 0)
    exact ((((cost.up ℕ).readAt j 0).plus charge).le next).both (next.le (cap.up ℕ))
  · apply q.loop w
    apply (q.up ℕ).loop (st.up ℕ)
    have g := (time.up ℕ).up ℕ
    have m := (mach.up ℕ).up ℕ
    have t₁ := g.cellAt (j.up ℕ) s
    have m₁ := m.cellAt (j.up ℕ) s
    have succ := s.plus (lit 1)
    have μ := (st.up ℕ).up ℕ
    refine (m₁.member (μ.readAt s [])).both ((t₁.less (((fin.up ℕ).up ℕ).readAt (j.up ℕ) 0)).both
      (((succ.inRange μ).given (t₁.less (g.cellAt (j.up ℕ) succ))).both ?_))
    apply ((q.up ℕ).up ℕ).loop ((w.up ℕ).up ℕ)
    apply (((q.up ℕ).up ℕ).up ℕ).loop (μ.up ℕ)
    have k := lastVar (A := (Input × ℕ) × ℕ) (B := ℕ)
    have t₂ := ((g.up ℕ).up ℕ).cellAt (k.up ℕ) lastVar
    have m₂ := ((m.up ℕ).up ℕ).cellAt (k.up ℕ) lastVar
    exact (((m₁.up ℕ).up ℕ).same m₂).given ((((t₁.up ℕ).up ℕ).same t₂).given
      (((((j.up ℕ).up ℕ).up ℕ).same (k.up ℕ)).both (((s.up ℕ).up ℕ).same lastVar)))

/-! ### Soundness -/

private abbrev Job (i : Shop) := Fin i.2.1.length
private abbrev Stage (i : Shop) := Fin i.1.length
private abbrev finish {n r : ℕ} (σ : Fin n → Fin r → ℕ) := completionTime (fun _ _ => 1) σ

private theorem soundShape {i : Shop} {c : Ticket} (h : Shape i c) (a : Arcs i c) :
    WellFormed i := by
  obtain ⟨pos, sets, distinct, src, dst⟩ := h
  have nd := List.Nodup.of_map Prod.fst src.2
  refine ⟨⟨List.length_pos_iff_ne_nil.mp pos, fun m hm => (sets m hm).2, distinct.2⟩,
    fun m hm => List.length_pos_iff_ne_nil.mp (sets m hm).1, nd,
    fun e he => ⟨(a e he).1, (a e he).2.1⟩, (List.nodup_map_iff_inj_on nd).mp src.2,
    (List.nodup_map_iff_inj_on nd).mp dst.2, ?_⟩
  have strict {x y : ℕ} (p : Relation.TransGen (fun u v => (u, v) ∈ i.2.2.1) x y) :
      c.2.2.2.1.getD x 0 < c.2.2.2.1.getD y 0 := by
    induction p with
    | single he => exact (a _ he).2.2.1
    | tail _ he ih => exact ih.trans (a _ he).2.2.1
  exact fun _ p => (strict p).false

private theorem soundBudget {i : Shop} {c : Ticket} (h : Budget i c) :
    ∑ j : Job i, i.2.1.get j * c.2.2.2.1.getD j.val 0 ≤ i.2.2.2 := by
  let f := fun j => i.2.1.getD j 0 * c.2.2.2.1.getD j 0
  have bound (n : ℕ) (hn : n ≤ i.2.1.length) :
      (∑ j ∈ Finset.range n, f j) ≤ c.2.2.2.2.getD n 0 ∧
      (∑ j ∈ Finset.range n, f j) ≤ i.2.2.2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨step, cap⟩ := h.2 ⟨n, hn⟩
      have b := (Nat.add_le_add_right (ih (by omega)).1 (f n)).trans step
      exact ⟨b, b.trans cap⟩
  have b := (bound _ le_rfl).2
  rw [Finset.sum_range] at b
  exact le_trans (Finset.sum_le_sum fun j _ => by
    dsimp only [f]
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact le_rfl) b

private theorem sound {i : Shop} {c : Ticket} (h : Pass (i, c)) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  obtain ⟨shape, arcs, budget, slots⟩ := h
  have wf := soundShape shape arcs
  have slot (j : Job i) (s : Stage i) := ((slots.2 j).2 s)
  have allowed (j : Job i) (s : Stage i) : cell c.2.2.1 j s ∈ i.1.get s := by
    have e := (slot j s).1
    rw [List.getD_eq_getElem _ _ s.isLt] at e
    exact e
  let σ := fun (j : Job i) (s : Stage i) => cell c.2.1 j s
  let a := fun (j : Job i) (s : Stage i) =>
    (⟨cell c.2.2.1 j s, wf.1.2.1 _ (i.1.get_mem s) _ (allowed j s)⟩ : Fin 2)
  have endLe (j : Job i) : finish σ j ≤ c.2.2.2.1.getD j.val 0 :=
    Finset.sup_le fun s _ => (slot j s).2.1
  refine ⟨wf, σ, a, ⟨⟨allowed, fun j s hs => (slot j s).2.2.1 hs, ?_⟩, ?_⟩, ?_⟩
  · intro j s k t ne eq
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    intro same
    obtain ⟨e, f⟩ := (((slot j s).2.2.2.2 k).2 t) (congrArg Fin.val eq) same
    exact ne (Prod.ext (Fin.ext e) (Fin.ext f))
  · intro j k e t
    exact (endLe j).trans ((arcs _ e).2.2.2.2 t)
  · exact (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (endLe j)).trans (soundBudget budget)

/-! ### Replacing start times by ranks -/

private theorem compact {i : Shop}
    (h : MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin 2),
      IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧ ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2 ∧
      ∀ j s, σ j s ≤ i.2.1.length * i.1.length := by
  obtain ⟨σ, a, ⟨⟨allowed, flow, free⟩, prec⟩, cost⟩ := h
  let times := Finset.univ.image (fun p : Job i × Stage i => σ p.1 p.2)
  let before := fun n => times.filter (· < n)
  let τ := fun j s => (before (σ j s)).card
  have smaller (j : Job i) (s : Stage i) : τ j s ≤ σ j s := by
    apply le_trans _ (Finset.card_range (σ j s)).le
    exact Finset.card_le_card fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have strict {j k : Job i} {s t : Stage i} (e : σ j s < σ k t) : τ j s < τ k t := by
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun sub => ?_⟩
    · obtain ⟨hx, lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, lt.trans e⟩
    · have mem : σ j s ∈ times := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
      exact (lt_irrefl _) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mem, e⟩))).2
  refine ⟨τ, a, ⟨⟨allowed, fun j s hs => strict (flow j s hs), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s k t ne eq
    have hn := free j s k t ne eq
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hn ⊢
    exact (lt_or_gt_of_ne hn).elim (fun h => (strict h).ne) (fun h => (strict h).ne')
  · intro j k e t
    exact Finset.sup_le fun s _ => strict
      ((Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)).trans (prec j k e t))
  · refine (Finset.sum_le_sum ?_).trans cost
    intro j _
    apply Nat.mul_le_mul_left
    exact Finset.sup_le fun s _ => (Nat.add_le_add_right (smaller j s) 1).trans
      (Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s))
  · intro j s
    refine (Finset.card_filter_le times _).trans (Finset.card_image_le.trans ?_)
    simp [Job, Stage]

/-! ### Writing an accepting ticket -/

private def matrix {n r : ℕ} (g : Fin n → Fin r → ℕ) : Grid :=
  List.ofFn fun j => List.ofFn (g j)

private theorem entry {n : ℕ} {B : Type} (f : Fin n → B) (d : B) (j : Fin n) :
    (List.ofFn f).getD j.val d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem cell_matrix {n r : ℕ} (g : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    cell (matrix g) j s = g j s := by rw [cell, matrix, entry, entry]

private def charge (i : Shop) (σ : Job i → Stage i → ℕ) (j : ℕ) :=
  i.2.1.getD j 0 * (List.ofFn (finish σ)).getD j 0

private def subtotal (i : Shop) (σ : Job i → Stage i → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, charge i σ j

private theorem subtotal_le {i : Shop} {σ : Job i → Stage i → ℕ}
    (h : ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2) {k : ℕ} (hk : k ≤ i.2.1.length) :
    subtotal i σ k ≤ i.2.2.2 := by
  unfold subtotal
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans ?_
  rw [Finset.sum_range]
  refine (Finset.sum_le_sum ?_).trans h
  intro j _
  rw [charge, entry, List.getD_eq_getElem _ _ j.isLt]
  exact le_rfl

private def ticket (i : Shop) (m : ℕ) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin 2) :
    Ticket :=
  (List.range m, matrix σ, matrix fun j s => (a j s).val, List.ofFn (finish σ),
    List.ofFn fun k : Fin (i.2.1.length + 1) => subtotal i σ k)

private theorem complete {i : Shop} {m : ℕ} {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin 2}
    (wf : WellFormed i) (hs : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (hc : ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2)
    (nw : i.2.1.length ≤ m) (nr : i.1.length ≤ m) (ne : i.2.2.1.length ≤ m) :
    Pass (i, ticket i m σ a) := by
  have cover {n : ℕ} (h : n ≤ m) : Covers (List.range m) n :=
    fun _ hj => List.mem_range.mpr (hj.trans_le h)
  have pos := List.length_pos_iff_ne_nil.mpr wf.1.1
  have doneBy (j : Job i) (s : Stage i) : σ j s < finish σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  obtain ⟨⟨allowed, flow, free⟩, prec⟩ := hs
  simp only [Pass, Shape, Arcs, Budget, Slots, ticket]
  refine ⟨⟨pos, fun l hl => ⟨List.length_pos_iff_ne_nil.mpr (wf.2.1 l hl), wf.1.2.1 l hl⟩,
    ⟨cover nr, wf.1.2.2⟩, ⟨cover ne, (List.nodup_map_iff_inj_on wf.2.2.1).mpr wf.2.2.2.2.1⟩,
    ⟨cover ne, (List.nodup_map_iff_inj_on wf.2.2.1).mpr wf.2.2.2.2.2.1⟩⟩, ?_,
    ⟨cover nw, ?_⟩, ⟨cover nw, fun j => ⟨cover nr, fun s => ?_⟩⟩⟩
  · intro e he
    obtain ⟨hj, hk⟩ := wf.2.2.2.1 e he
    let j : Job i := ⟨_, hj⟩
    let k : Job i := ⟨_, hk⟩
    have p := prec j k he
    refine ⟨hj, hk, ?_, cover nr, ?_⟩
    · rw [entry _ _ j, entry _ _ k]
      exact (p ⟨0, pos⟩).trans_lt (doneBy _ _)
    · intro s
      rw [entry _ _ j, cell_matrix _ k s]
      exact p s
  · intro j
    have read (k : ℕ) (hk : k ≤ i.2.1.length) :
        (List.ofFn fun t : Fin (i.2.1.length + 1) => subtotal i σ t).getD k 0 = subtotal i σ k :=
      entry _ _ ⟨k, Nat.lt_succ_of_le hk⟩
    rw [read _ j.isLt.le, read _ j.isLt]
    refine ⟨?_, subtotal_le hc j.isLt⟩
    rw [subtotal, subtotal, Finset.sum_range_succ]
    exact le_rfl
  · simp only [cell_matrix, entry, List.getD_eq_getElem _ _ s.isLt]
    refine ⟨allowed j s, doneBy j s, fun h => ?_, cover nw, fun k => ⟨cover nr, fun t => ?_⟩⟩
    · rw [cell_matrix _ j ⟨_, h⟩]
      exact flow j s h
    · simp only [cell_matrix]
      intro eq same
      by_cases p : (j, s) = (k, t)
      · cases p; exact ⟨rfl, rfl⟩
      have clash := free j s k t p (Fin.ext eq)
      simp [same] at clash

/-! ### Bit lengths -/

private theorem rowLength {n y b : ℕ} (v : Fin n → ℕ) (hn : n ≤ y)
    (h : ∀ j, (v j).size ≤ b) : (bitEncode (List.ofFn v)).length ≤ y * (2 * b + 1) := by
  refine (list_nat_encode_length_le _ b ?_).trans (Nat.mul_le_mul_right _ (by simpa using hn))
  intro t ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact h j

private theorem gridLength {n r y b : ℕ} (g : Fin n → Fin r → ℕ) (hn : n ≤ y) (hr : r ≤ y)
    (h : ∀ j s, (g j s).size ≤ b) :
    (bitEncode (matrix g)).length ≤ y * (2 * (y * (2 * b + 1)) + 1) := by
  let width := 2 * (y * (2 * b + 1)) + 1
  have bound (rows : Grid) (ok : ∀ v ∈ rows, (bitEncode v).length ≤ y * (2 * b + 1)) :
      (bitEncode rows).length ≤ rows.length * width := by
    induction rows with
    | nil => simp; rfl
    | cons v vs ih =>
      have a := ok v (by simp)
      have t := ih fun w hw => ok w (by simp [hw])
      change (delimit (bitEncode v) ++ bitEncode vs).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul vs.length 1 width,
        one_mul]
      unfold width at *
      omega
  refine (bound _ ?_).trans (Nat.mul_le_mul_right _ (by simpa [matrix] using hn))
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  exact rowLength _ hr (h j)

private theorem inputBounds {x : Word} {i : Shop} (e : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
    i.2.2.2.size ≤ x.length + 1 := by
  refine ⟨decoded_middle_list_length_le e, decoded_fst_list_length_le e, ?_⟩
  obtain ⟨a, b, rfl, -, h⟩ := decoded_pair_parts e
  obtain ⟨d, f, rfl, -, hf⟩ := decoded_pair_parts h
  obtain ⟨g, k, rfl, hg, hk⟩ := decoded_pair_parts hf
  have arcs : i.2.2.1.length ≤ g.length := decoded_list_length_le hg
  have cap := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  have eq : decodeNat k = i.2.2.2 := Option.some.inj hk
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, eq,
    BinaryNatEncoding.length_encodeNat] at cap
  simp only [List.length_append, length_delimit]
  omega

private theorem ticketLength {i : Shop} {x : Word} (e : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} (a : Job i → Stage i → Fin 2)
    (hc : ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2)
    (ht : ∀ j s, σ j s ≤ i.2.1.length * i.1.length) :
    (bitEncode (ticket i x.length σ a)).length ≤ 50 * (x.length + 1) ^ 4 := by
  obtain ⟨nw, nr, -, cap⟩ := inputBounds e
  let y := x.length + 1
  have hn : i.2.1.length ≤ y := nw.trans (Nat.le_succ _)
  have hr : i.1.length ≤ y := nr.trans (Nat.le_succ _)
  have size (z : ℕ) : z.size ≤ z := Nat.size_le.mpr Nat.lt_two_pow_self
  have small : y ≤ y ^ 2 := by unfold y; nlinarith
  have limit : i.2.1.length * i.1.length + 1 ≤ y ^ 2 := by
    unfold y
    nlinarith [Nat.mul_le_mul nw nr]
  have idx := (list_nat_encode_length_le (List.range x.length) (y ^ 2) fun k hk =>
    (size k).trans (le_trans (List.mem_range.mp hk).le ((Nat.le_succ _).trans small))).trans
      (Nat.mul_le_mul_right _ (show (List.range x.length).length ≤ y by simp [y]))
  have t := gridLength σ hn hr (b := y ^ 2) fun j s =>
    (size _).trans ((ht j s).trans (by omega))
  have m := gridLength (fun j s => (a j s).val) hn hr (b := y ^ 2) fun j s =>
    (size _).trans (by have := (a j s).isLt; omega)
  have f := rowLength (finish σ) hn (b := y ^ 2) fun j => (size _).trans
    (Finset.sup_le fun s _ => (Nat.add_le_add_right (ht j s) 1).trans limit)
  have p := rowLength (fun k : Fin (i.2.1.length + 1) => subtotal i σ k) (Nat.succ_le_succ nw)
    fun k => (Nat.size_le_size (subtotal_le hc (Nat.le_of_lt_succ k.isLt))).trans (cap.trans small)
  change (delimit (bitEncode (List.range x.length)) ++ (delimit (bitEncode (matrix σ)) ++
    (delimit (bitEncode (matrix fun j s => (a j s).val)) ++ (delimit (bitEncode (List.ofFn
      (finish σ))) ++ bitEncode (List.ofFn fun k : Fin (i.2.1.length + 1) =>
        subtotal i σ k))))).length ≤ 50 * y ^ 4
  simp only [List.length_append, length_delimit]
  have poly : 5 * (y * (2 * y ^ 2 + 1)) + 4 * (y * (2 * (y * (2 * y ^ 2 + 1)) + 1)) + 4 ≤
      50 * y ^ 4 := by
    unfold y
    linarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3),
      Nat.zero_le (x.length ^ 4)]
  change _ ≤ y * (2 * y ^ 2 + 1) at p
  omega

/-! ### Decoding and verification -/

private theorem verifier : ∃ V : Word × Word → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Pass (i, c) := by
  obtain ⟨g, hg, spec⟩ := testPass
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have grid := polyDecodable_list l
  have arcs := polyDecodable_list (polyDecodable_prod n n)
  have dec : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod grid (polyDecodable_prod l (polyDecodable_prod arcs n)))
    (polyDecodable_prod l (polyDecodable_prod grid (polyDecodable_prod grid
      (polyDecodable_prod l l))))
  let run := fun s => (bitDecode (α := Input) s).isSome && g s
  have pr : IsPolyTime run := IsPolyTime.combine Bool.and (dec _ raw) hg
  refine ⟨fun z => run (delimit z.1 ++ z.2), ?_, fun x w => ?_⟩
  · have un : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    apply polyFromRaw ((polyPack (polyFirstFrame.comp un) (polyAfterFrame.comp un)).comp pr)
    rintro ⟨x, w⟩
    change run (delimit (StreamScan.unframeBits (firstFrame
      (delimit (bitEncode x) ++ bitEncode w))) ++ StreamScan.unframeBits
        (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    simp [StreamScan.unframeBits_encode]
  · simp only [run, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, c⟩, h⟩, ok⟩
      have fields := decode_pair_fields h
      rw [firstFrame_delimit, afterFrame_delimit] at fields
      exact ⟨i, c, fields.1, fields.2, (spec _ _ h).mp ok⟩
    · rintro ⟨i, c, hi, hc, good⟩
      have h := joinDecode hi hc
      exact ⟨⟨_, h⟩, (spec _ _ h).mpr good⟩

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|Σw_iC_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, poly, spec⟩ := verifier
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 4, V, poly, fun x => ?_⟩
  constructor
  · intro yes
    cases h : bitDecode (α := Shop) x with
    | none => simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, h] at yes
    | some i =>
      simp only [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, h, decide_eq_true_eq] at yes
      obtain ⟨σ, a, hs, hc, ht⟩ := compact yes.2
      obtain ⟨nw, nr, ne, -⟩ := inputBounds h
      refine ⟨bitEncode (ticket i x.length σ a), ?_, (spec _ _).mpr
        ⟨_, _, h, bitDecode_bitEncode _, complete yes.1 hs hc nw nr ne⟩⟩
      simpa using ticketLength h a hc ht
  · rintro ⟨w, -, accept⟩
    obtain ⟨i, c, h, -, pass⟩ := (spec _ _).mp accept
    simpa only [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, h, decide_eq_true_eq]
      using sound pass

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
