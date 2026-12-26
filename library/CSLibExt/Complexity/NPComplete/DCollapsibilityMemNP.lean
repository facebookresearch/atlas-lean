/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DCollapsibilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Flatten

/-!
# d-COLLAPSIBILITY belongs to NP

The input lists all faces. A certificate lists the remaining faces after each collapse.
The verifier need not trust their order: each nonempty state, including the input, must have
an elementary collapse to a listed state. Strict decrease in the number of faces then gives
a path to the empty complex. In the other direction a path needs at most one state per face,
and each state can be written as a sublist of the input.

For well-formedness we check closure under deleting one vertex, not all subsets. An auxiliary
table of indices lets the verifier compare entries at distinct positions, even for faces
listed with different vertex orders and for noncanonical binary encodings of vertices.
The membership argument works for all `d`; the lower bound in the statement is the range
of the NP-completeness problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCollapsibility

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (IsSimplicialComplex IsFacet)

private abbrev Bits := List Bool
private abbrev State := DCollapsibilityInstance
private abbrev Table := List (ℕ × List Bool)
private abbrev Certificate := Table × List State

/-! ### Quantifiers over decoded lists and faces -/

private theorem every {α : Type} [BitstringEncoding α] {x c : Bits} {xs : List α}
    {p : Bits → Bits → Bool} (hx : bitDecode x = some xs) (q : α → Prop)
    (h : ∀ b a, bitDecode b = some a → (p c b = true ↔ q a)) :
    allF p c x = true ↔ ∀ a ∈ xs, q a := by
  classical
  rw [allF_decode (Q := fun a => decide (q a)) hx (fun b a hb => by
    apply Bool.eq_iff_iff.mpr; simp [h b a hb])]
  simp

private theorem someEntry {α : Type} [BitstringEncoding α] {x c : Bits} {xs : List α}
    {p : Bits → Bits → Bool} (hx : bitDecode x = some xs) (q : α → Prop)
    (h : ∀ b a, bitDecode b = some a → (p c b = true ↔ q a)) :
    anyF p c x = true ↔ ∃ a ∈ xs, q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (q a)) hx (fun b a hb => by
    apply Bool.eq_iff_iff.mpr; simp [h b a hb])]
  simp

private theorem allFaces {x c : Bits} {i : State} {p : Bits → Bits → Bool}
    (hx : bitDecode x = some i) (q : Finset ℕ → Prop)
    (h : ∀ b (a : List ℕ), bitDecode b = some a → (p c b = true ↔ q a.toFinset)) :
    allF p c x = true ↔ ∀ a ∈ complex i, q a := by
  rw [every hx (fun a => q a.toFinset) h]
  simp [complex]

private theorem someFace {x c : Bits} {i : State} {p : Bits → Bits → Bool}
    (hx : bitDecode x = some i) (q : Finset ℕ → Prop)
    (h : ∀ b (a : List ℕ), bitDecode b = some a → (p c b = true ↔ q a.toFinset)) :
    anyF p c x = true ↔ ∃ a ∈ complex i, q a := by
  rw [someEntry hx (fun a => q a.toFinset) h]
  simp [complex]

private def vertexEq (a b : Bits) := decide (decodeNat a = decodeNat b)
private def sub (a b : Bits) := allF (fun t v => anyF vertexEq v t) b a
private def faceEq (a b : Bits) := sub a b && sub b a
private def present (x a : Bits) := anyF faceEq a x

private theorem vertexEq_spec {a b : Bits} {u v : ℕ} (ha : bitDecode a = some u)
    (hb : bitDecode b = some v) : vertexEq a b = true ↔ u = v := by
  simp [vertexEq, show decodeNat a = u from Option.some.inj ha,
    show decodeNat b = v from Option.some.inj hb]

private theorem sub_spec {a b : Bits} {s t : List ℕ} (ha : bitDecode a = some s)
    (hb : bitDecode b = some t) : sub a b = true ↔ s.toFinset ⊆ t.toFinset := by
  unfold sub
  rw [every ha (fun v => v ∈ t) (fun z v hz => by
    rw [someEntry hb (fun w => v = w) (fun _ _ hw => vertexEq_spec hz hw)]; simp)]
  simp [Finset.subset_iff]

private theorem faceEq_spec {a b : Bits} {s t : List ℕ} (ha : bitDecode a = some s)
    (hb : bitDecode b = some t) : faceEq a b = true ↔ s.toFinset = t.toFinset := by
  rw [faceEq, Bool.and_eq_true, sub_spec ha hb, sub_spec hb ha, Finset.Subset.antisymm_iff]

private theorem present_spec {x a : Bits} {i : State} {s : List ℕ} (hx : bitDecode x = some i)
    (ha : bitDecode a = some s) : present x a = true ↔ s.toFinset ∈ complex i := by
  unfold present
  rw [someFace hx (fun t => s.toFinset = t) (fun _ _ ht => faceEq_spec ha ht)]
  simp

/-! ### Testing downward closure -/

private def deletion (c b : Bits) :=
  sub b (firstFrame c) && !(anyF vertexEq (afterFrame c) b) &&
    allF (fun p v => vertexEq v (firstFrame p) || anyF vertexEq v (afterFrame p))
      (delimit (afterFrame c) ++ b) (firstFrame c)

private def closed (x : Bits) :=
  allF (fun y a => allF (fun p v => anyF deletion (delimit (afterFrame p) ++ v) (firstFrame p))
    (delimit y ++ a) a) x x

private theorem member_spec {v a : Bits} {n : ℕ} {s : List ℕ} (hv : bitDecode v = some n)
    (ha : bitDecode a = some s) : anyF vertexEq v a = true ↔ n ∈ s.toFinset := by
  rw [someEntry ha (fun m => n = m) (fun _ _ hm => vertexEq_spec hv hm)]
  simp

private theorem deletion_spec {a v b : Bits} {s t : List ℕ} {n : ℕ}
    (ha : bitDecode a = some s) (hv : bitDecode v = some n) (hb : bitDecode b = some t) :
    deletion (delimit a ++ v) b = true ↔ t.toFinset = s.toFinset.erase n := by
  simp only [deletion, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, sub_spec hb ha, member_spec hv hb]
  rw [every ha (fun w => w = n ∨ w ∈ t.toFinset) (fun z w hz => by
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, vertexEq_spec hz hv,
      member_spec hz hb])]
  simp only [Finset.ext_iff, Finset.mem_erase, Finset.subset_iff, List.mem_toFinset]
  grind

private theorem closed_spec {x : Bits} {i : State} (hx : bitDecode x = some i) :
    closed x = true ↔ IsSimplicialComplex (complex i) := by
  unfold closed
  rw [allFaces hx (fun s => ∀ n ∈ s, s.erase n ∈ complex i) (fun a s ha => by
    rw [every ha (fun n => s.toFinset.erase n ∈ complex i) (fun v n hv => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      rw [someFace hx (fun t => t = s.toFinset.erase n) (fun _ _ hb => deletion_spec ha hv hb)]
      simp)]
    simp)]
  constructor
  · intro h s hs t ht
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases ht.eq_or_ssubset with rfl | hlt
      · exact hs
      obtain ⟨v, hv, hsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp hlt
      exact ih _ (Finset.erase_ssubset hv) (h _ hs _ hv) hsub
  · exact fun h s hs v _ => h s hs _ (Finset.erase_subset _ _)

/-! ### Checking distinctness at all positions

A table entry stores a binary index and a list whose length can witness its value. Every
positive index must have a predecessor: check two frame counts, before and after adding a
single frame. Requiring the length of each list in the table therefore covers every position.
-/

private def predecessor (n q : Bits) :=
  frameCountEq (firstFrame q) (afterFrame q) &&
    frameCountEq n (delimit (bitEncode false) ++ afterFrame q)

private def tableOK (t : Bits) :=
  allF (fun u p => vertexEq (firstFrame p) [] || anyF predecessor (firstFrame p) u) t t

private def HasIndex (r : Table) (n : ℕ) := ∃ p ∈ r, n = p.1

private def Valid (r : Table) :=
  ∀ p ∈ r, p.1 = 0 ∨ ∃ q ∈ r, q.2.length = q.1 ∧ q.2.length + 1 = p.1

private theorem tableOK_spec {t : Bits} {r : Table} (ht : bitDecode t = some r) :
    tableOK t = true ↔ Valid r := by
  unfold tableOK Valid
  apply every ht
  intro b p hb
  have hp := (decode_pair_fields hb).1
  rw [Bool.or_eq_true, vertexEq_spec hp (show bitDecode [] = some (0 : ℕ) from rfl)]
  apply or_congr_right
  apply someEntry ht
  intro z q hz
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hz
  have ha : bitDecode (delimit (bitEncode false) ++ afterFrame z) = some (false :: q.2) := by
    rw [decode_list_delimit, bitDecode_bitEncode, h₂]; rfl
  simp only [predecessor, Bool.and_eq_true, frameCountEq_decode h₂, frameCountEq_decode ha,
    show decodeNat (firstFrame b) = p.1 from Option.some.inj hp,
    show decodeNat (firstFrame z) = q.1 from Option.some.inj h₁, decide_eq_true_eq,
    List.length_cons]

private theorem Valid.below {r : Table} (hr : Valid r) {m n : ℕ} (hn : HasIndex r n)
    (hm : m ≤ n) : HasIndex r m := by
  induction n with
  | zero => exact Nat.eq_zero_of_le_zero hm ▸ hn
  | succ n ih =>
    rcases hm.eq_or_lt with rfl | h
    · exact hn
    obtain ⟨p, hp, he⟩ := hn
    obtain hz | ⟨q, hq, h₁, h₂⟩ := hr p hp
    · omega
    exact ih ⟨q, hq, by omega⟩ (by omega)

private def compareAt (eq : Bits → Bits → Bool) (c q : Bits) :=
  let x := firstFrame c
  let j := afterFrame c
  let k := firstFrame q
  !(frameLt j x && frameLt k x && !vertexEq j k) || !(eq (frameAt j x) (frameAt k x))

private def distinct (eq : Bits → Bits → Bool) (t x : Bits) :=
  anyF (fun y p => frameCountEq (firstFrame p) y) x t &&
    allF (fun c p => allF (compareAt eq) (delimit (firstFrame c) ++ firstFrame p)
      (afterFrame c)) (delimit x ++ t) t

private theorem distinct_spec {α β : Type} [BitstringEncoding α] {t x : Bits} {r : Table}
    {xs : List α} {eq : Bits → Bits → Bool} (f : α → β)
    (he : ∀ {a b : Bits} {u v : α}, bitDecode a = some u → bitDecode b = some v →
      (eq a b = true ↔ f u = f v)) (ht : bitDecode t = some r) (hr : Valid r)
    (hx : bitDecode x = some xs) :
    distinct eq t x = true ↔ HasIndex r xs.length ∧ (xs.map f).Nodup := by
  let injective (p q : ℕ × List Bool) := ∀ (hp : p.1 < xs.length) (hq : q.1 < xs.length),
    p.1 ≠ q.1 → f xs[p.1] ≠ f xs[q.1]
  rw [distinct, Bool.and_eq_true, someEntry ht (fun p => xs.length = p.1) (fun b p hb => by
    rw [frameCountEq_decode hx, decide_eq_true_eq,
      show decodeNat (firstFrame b) = p.1 from Option.some.inj (decode_pair_fields hb).1]),
    every ht (fun p => ∀ q ∈ r, injective p q) (fun b p hb => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      apply every ht
      intro z q hz
      have hp : decodeNat (firstFrame b) = p.1 := Option.some.inj (decode_pair_fields hb).1
      have hq : decodeNat (firstFrame z) = q.1 := Option.some.inj (decode_pair_fields hz).1
      simp only [compareAt, firstFrame_delimit, afterFrame_delimit, frameLt_decode hx,
        vertexEq, hp, hq, injective]
      by_cases hi : p.1 < xs.length
      · by_cases hj : q.1 < xs.length
        · have hab := he (frameAt_decode hx (j := firstFrame b) (by rwa [hp]))
            (frameAt_decode hx (j := firstFrame z) (by rwa [hq]))
          simp only [hp, hq] at hab
          simp [hi, hj, ← Bool.not_eq_true, hab, or_iff_not_imp_left]
        · simp [hj]
      · simp [hi])]
  refine and_congr_right fun hlen => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h j k hjk
    have hj : j.val < xs.length := by simpa using j.isLt
    have hk : k.val < xs.length := by simpa using k.isLt
    obtain ⟨p, hp, ej⟩ := hr.below hlen hj.le
    obtain ⟨q, hq, ek⟩ := hr.below hlen hk.le
    apply Fin.ext
    by_contra hn
    have hi := h p hp q hq
    unfold injective at hi
    rw [← ej, ← ek] at hi
    exact hi hj hk hn (by simpa using hjk)
  · intro h p _ q _ hp hq hn heq
    have h' := h (a₁ := ⟨p.1, by simpa using hp⟩) (a₂ := ⟨q.1, by simpa using hq⟩)
      (by simpa using heq)
    exact hn (congrArg Fin.val h')

private def well (t x : Bits) := tableOK t && distinct faceEq t x &&
  allF (distinct vertexEq) t x && closed x

private theorem well_spec {t x : Bits} {r : Table} {i : State} (ht : bitDecode t = some r)
    (hx : bitDecode x = some i) : well t x = true ↔
    Valid r ∧ HasIndex r i.length ∧ (∀ s ∈ i, HasIndex r s.length) ∧ WellFormed i := by
  simp only [well, Bool.and_eq_true, tableOK_spec ht, closed_spec hx]
  by_cases hr : Valid r
  · rw [distinct_spec List.toFinset faceEq_spec ht hr hx,
      every hx (fun s => HasIndex r s.length ∧ s.Nodup) (fun _ _ ha => by
        simpa using distinct_spec id vertexEq_spec ht hr ha)]
    unfold WellFormed
    grind
  · simp [hr]

/-! ### Elementary collapses on the face lists -/

private def maximalFace (x a : Bits) :=
  allF (fun b c => !sub b c || faceEq c b) a x

private def uniqueFacet (x a b : Bits) :=
  maximalFace x b && sub a b &&
    allF (fun p c => !(maximalFace (firstFrame p) c && sub (firstFrame (afterFrame p)) c) ||
      faceEq c (afterFrame (afterFrame p))) (delimit x ++ (delimit a ++ b)) x

private def retained (p c : Bits) := !(sub (firstFrame p) c && sub c (afterFrame p))

private def remainder (x y a b : Bits) :=
  allF (fun p c => present (firstFrame p) c && retained (afterFrame p) c)
      (delimit x ++ (delimit a ++ b)) y &&
    allF (fun p c => !retained (afterFrame p) c || present (firstFrame p) c)
      (delimit y ++ (delimit a ++ b)) x

private def witness (p b : Bits) :=
  let x := firstFrame p
  let y := firstFrame (afterFrame p)
  let a := afterFrame (afterFrame p)
  uniqueFacet x a b && remainder x y a b

private def step (d : ℕ) (x y : Bits) :=
  anyF (fun p a => !frameLt (bitEncode d) a &&
    anyF witness (delimit (firstFrame p) ++ (delimit (afterFrame p) ++ a)) (firstFrame p))
    (delimit x ++ y) x

private theorem maximalFace_spec {x a : Bits} {i : State} {s : List ℕ}
    (hx : bitDecode x = some i) (ha : bitDecode a = some s) :
    maximalFace x a = true ↔ ∀ u ∈ complex i, s.toFinset ⊆ u → u = s.toFinset := by
  apply allFaces hx
  intro _ _ hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, sub_spec ha hc,
    faceEq_spec hc ha, imp_iff_not_or]

private theorem uniqueFacet_spec {x a b : Bits} {i : State} {s t : List ℕ}
    (hx : bitDecode x = some i) (ha : bitDecode a = some s) (hb : bitDecode b = some t) :
    uniqueFacet x a b = true ↔
      (∀ u ∈ complex i, t.toFinset ⊆ u → u = t.toFinset) ∧ s.toFinset ⊆ t.toFinset ∧
        ∀ u ∈ complex i, IsFacet (complex i) u → s.toFinset ⊆ u → u = t.toFinset := by
  rw [uniqueFacet, Bool.and_eq_true, Bool.and_eq_true, maximalFace_spec hx hb, sub_spec ha hb,
    and_assoc]
  rw [allFaces hx (fun u => (∀ v ∈ complex i, u ⊆ v → v = u) ∧ s.toFinset ⊆ u → u = t.toFinset)
    (fun _ _ hc => by
      simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.not_eq_true',
        ← Bool.not_eq_true, Bool.and_eq_true, maximalFace_spec hx hc, sub_spec ha hc,
        faceEq_spec hc hb, imp_iff_not_or])]
  simp only [IsFacet, and_imp]
  tauto

private theorem retained_spec {a b c : Bits} {s t u : List ℕ}
    (ha : bitDecode a = some s) (hb : bitDecode b = some t) (hc : bitDecode c = some u) :
    retained (delimit a ++ b) c = true ↔ ¬(s.toFinset ⊆ u.toFinset ∧ u.toFinset ⊆ t.toFinset) := by
  simp only [retained, firstFrame_delimit, afterFrame_delimit, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, sub_spec ha hc, sub_spec hc hb]

private theorem remainder_spec {x y a b : Bits} {i j : State} {s t : List ℕ}
    (hx : bitDecode x = some i) (hy : bitDecode y = some j) (ha : bitDecode a = some s)
    (hb : bitDecode b = some t) : remainder x y a b = true ↔
    complex j = (complex i).filter fun u => ¬(s.toFinset ⊆ u ∧ u ⊆ t.toFinset) := by
  rw [remainder, Bool.and_eq_true,
    allFaces hy (fun u => u ∈ complex i ∧ ¬(s.toFinset ⊆ u ∧ u ⊆ t.toFinset)) (fun _ _ hc => by
      simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, present_spec hx hc,
        retained_spec ha hb hc]),
    allFaces hx (fun u => ¬(s.toFinset ⊆ u ∧ u ⊆ t.toFinset) → u ∈ complex j) (fun _ _ hc => by
      simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.not_eq_true',
        ← Bool.not_eq_true, retained_spec ha hb hc, present_spec hy hc, imp_iff_not_or])]
  simp only [Finset.ext_iff, Finset.mem_filter]
  grind

-- We use the length of the chosen row. This is sufficient even on untrusted states,
-- and exact on the sublists used for completeness.
private def Step (d : ℕ) (i j : State) :=
  ∃ s ∈ i, s.length ≤ d ∧ ∃ t ∈ complex i, IsFacet (complex i) t ∧ s.toFinset ⊆ t ∧
    (∀ u ∈ complex i, IsFacet (complex i) u → s.toFinset ⊆ u → u = t) ∧
    complex j = (complex i).filter fun u => ¬(s.toFinset ⊆ u ∧ u ⊆ t)

private theorem step_spec (d : ℕ) {x y : Bits} {i j : State} (hx : bitDecode x = some i)
    (hy : bitDecode y = some j) : step d x y = true ↔ Step d i j := by
  unfold step Step
  apply someEntry hx
  intro a s ha
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, Bool.not_eq_true',
    frameLt_decode ha, decide_eq_false_iff_not, not_lt,
    show decodeNat (bitEncode d) = d from Option.some.inj (bitDecode_bitEncode d)]
  apply and_congr_right
  intro _
  rw [someFace hx (fun t => ((∀ u ∈ complex i, t ⊆ u → u = t) ∧ s.toFinset ⊆ t ∧
    ∀ u ∈ complex i, IsFacet (complex i) u → s.toFinset ⊆ u → u = t) ∧
    complex j = (complex i).filter fun u => ¬(s.toFinset ⊆ u ∧ u ⊆ t)) (fun b t hb => by
      simp only [witness, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        uniqueFacet_spec hx ha hb, remainder_spec hx hy ha hb])]
  simp only [IsFacet, and_assoc, and_self_left]

private theorem Step.sound {d : ℕ} {i j : State} (h : Step d i j) :
    ElementaryCollapse d (complex i) (complex j) := by
  obtain ⟨s, hs, hsize, h⟩ := h
  exact ⟨s.toFinset, by simp [complex, List.mem_map_of_mem (f := List.toFinset) hs],
    (List.toFinset_card_le _).trans hsize, h⟩

private theorem decreases {d : ℕ} {K L : Finset (Finset ℕ)} (h : ElementaryCollapse d K L) :
    L ⊂ K := by
  obtain ⟨s, hs, _, t, _, _, hst, _, rfl⟩ := h
  exact ⟨Finset.filter_subset _ _, fun hsub => (Finset.mem_filter.mp (hsub hs)).2 ⟨by rfl, hst⟩⟩

private def progress (d : ℕ) (w x : Bits) :=
  !frameLt [] x || anyF (step d) x w

private def traceOK (d : ℕ) (x w : Bits) :=
  progress d w x && allF (progress d) w w

private def Progress (d : ℕ) (p : List State) (i : State) :=
  i = [] ∨ ∃ j ∈ p, Step d i j

private def Trace (d : ℕ) (i : State) (p : List State) := ∀ j ∈ i :: p, Progress d p j

private theorem progress_spec (d : ℕ) {x w : Bits} {i : State} {p : List State}
    (hx : bitDecode x = some i) (hw : bitDecode w = some p) :
    progress d w x = true ↔ Progress d p i := by
  rw [progress, Bool.or_eq_true, someEntry hw (Step d i) (fun _ _ hy => step_spec d hx hy)]
  simp [Progress, frameLt_decode hx, show decodeNat [] = 0 from rfl]

private theorem traceOK_spec (d : ℕ) {x w : Bits} {i : State} {p : List State}
    (hx : bitDecode x = some i) (hw : bitDecode w = some p) :
    traceOK d x w = true ↔ Trace d i p := by
  rw [traceOK, Bool.and_eq_true, progress_spec d hx hw,
    every hw (Progress d p) (fun _ _ hy => progress_spec d hy hw)]
  simp [Trace]

private theorem Trace.sound {d : ℕ} {i : State} {p : List State} (h : Trace d i p) :
    DCollapsibilityFeasible d i := by
  suffices aux : ∀ j ∈ i :: p, DCollapsibilityFeasible d j from aux i (by simp)
  intro j hj
  induction hn : (complex j).card using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    rcases h j hj with rfl | ⟨k, hk, hstep⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hstep.sound (ih _
        (hn ▸ Finset.card_lt_card (decreases hstep.sound)) k (List.mem_cons_of_mem _ hk) rfl)

/-! ### Short traces and index tables -/

private theorem trace_complete {d : ℕ} {i : State} (hi : ∀ s ∈ i, s.Nodup)
    (h : DCollapsibilityFeasible d i) :
    ∃ p, Trace d i p ∧ p.length ≤ (complex i).card ∧ ∀ j ∈ p, j.Sublist i := by
  induction hn : (complex i).card using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rcases h.cases_head with he | ⟨K, hstep, hrest⟩
    · have : i = [] := by simpa [complex] using he
      subst i
      exact ⟨[], by simp [Trace, Progress], by simp, by simp⟩
    have hlt := decreases hstep
    let j := i.filter fun f => decide (f.toFinset ∈ K)
    have hji : j.Sublist i := List.filter_sublist
    have hj : complex j = K := by
      ext u
      constructor
      · simp only [complex, j, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        rintro ⟨s, ⟨_, hs⟩, rfl⟩
        exact hs
      · intro hu
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hlt.1 hu))
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, List.mem_filter.mpr
          ⟨hs, decide_eq_true hu⟩, rfl⟩)
    rw [← hj] at hstep hrest hlt
    obtain ⟨p, hp, hlen, hsub⟩ := ih _ (hn ▸ Finset.card_lt_card hlt) (i := j)
      (fun s hs => hi s (hji.subset hs)) hrest rfl
    have hs : Step d i j := by
      obtain ⟨u, hu, hsize, ht⟩ := hstep
      obtain ⟨s, hsi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      rw [List.toFinset_card_of_nodup (hi s hsi)] at hsize
      exact ⟨s, hsi, hsize, ht⟩
    refine ⟨j :: p, ?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inr ⟨j, by simp, hs⟩
      rcases hp k hk with he | ⟨l, hl, hkl⟩
      · exact .inl he
      · exact .inr ⟨l, List.mem_cons_of_mem _ hl, hkl⟩
    · exact Nat.succ_le_of_lt (hlen.trans_lt (hn ▸ Finset.card_lt_card hlt))
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hji
      · exact (hsub k hk).trans hji

private def indices (n : ℕ) : Table :=
  (List.range (n + 1)).map fun m => (m, List.replicate m false)

private theorem indices_valid (n : ℕ) : Valid (indices n) := by
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  cases m with
  | zero => exact .inl rfl
  | succ m =>
    refine .inr ⟨(m, List.replicate m false), List.mem_map.mpr ⟨m, ?_, rfl⟩, by simp, by simp⟩
    simp only [List.mem_range] at hm ⊢
    omega

private theorem indices_cover {m n : ℕ} (h : m ≤ n) : HasIndex (indices n) m :=
  ⟨_, List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le h)), rfl⟩

-- Binary naturals have noncanonical payloads, so we bound re-encoding rather than
-- identifying it with the original input. Framing absorbs the additive bit per element.
private theorem reencode_list {α : Type} [BitstringEncoding α]
    (h : ∀ (b : Bits) (a : α), bitDecode b = some a → (bitEncode a).length ≤ 3 * b.length + 1)
    {x : Bits} {xs : List α} (hx : bitDecode x = some xs) :
    (bitEncode xs).length ≤ 3 * x.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb]
  clear hb hx
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm with
  | nil => exact Nat.zero_le _
  | @cons b a bs xs ha _ ih =>
    have := h b a ha
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit] at ih ⊢
    omega

private theorem reencode_state {x : Bits} {i : State} (hx : bitDecode x = some i) :
    (bitEncode i).length ≤ 3 * x.length := by
  refine reencode_list (fun _ _ hf => Nat.le_succ_of_le (reencode_list ?_ hf)) hx
  intro b a ha
  have he : decodeNat b = a := Option.some.inj ha
  subst a
  rw [BinaryNatEncoding.length_bitEncode, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le b).trans (by omega)

private theorem sublist_bits {i j : State} (h : j.Sublist i) :
    (bitEncode j).length ≤ (bitEncode i).length :=
  ((h.map bitEncode).map delimit).flatten.length_le

private theorem rows_le (i : State) : i.length ≤ (bitEncode i).length ∧
    ∀ s ∈ i, s.length ≤ (bitEncode i).length := by
  refine ⟨decoded_list_length_le (bitDecode_bitEncode i), fun s hs => ?_⟩
  have h := sublist_bits (List.singleton_sublist.mpr hs)
  change (delimit (bitEncode s) ++ []).length ≤ _ at h
  have := decoded_list_length_le (bitDecode_bitEncode s)
  simp only [List.length_append, List.length_nil, length_delimit] at h
  omega

private theorem list_bits {α : Type} [BitstringEncoding α] (xs : List α) (m : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ m) :
    (bitEncode xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem indices_bits (n : ℕ) :
    (bitEncode (indices n)).length ≤ (n + 1) * (2 * (5 * n + 1) + 1) := by
  have hl : (indices n).length = n + 1 := by simp [indices]
  refine (list_bits _ (5 * n + 1) ?_).trans (by rw [hl])
  intro p hp
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  change (delimit (bitEncode m) ++ bitEncode (List.replicate m false)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    length_bitEncode_bits, List.length_replicate]
  have hs := Nat.size_le.mpr (Nat.lt_two_pow_self (n := m))
  rw [List.mem_range] at hm
  omega

private theorem short_certificate {x : Bits} {i : State} {p : List State}
    (hx : bitDecode x = some i) (hlen : p.length ≤ (complex i).card)
    (hsub : ∀ j ∈ p, j.Sublist i) :
    (bitEncode (indices (bitEncode i).length, p)).length ≤ 24 * (3 * x.length + 1) ^ 2 := by
  let n := (bitEncode i).length
  have hc : (complex i).card ≤ i.length := by
    simpa [complex] using List.toFinset_card_le (i.map List.toFinset)
  have hp := (list_bits p n (fun j hj => sublist_bits (hsub j hj))).trans
    (Nat.mul_le_mul_right _ (hlen.trans (hc.trans (rows_le i).1)))
  change (delimit (bitEncode (indices n)) ++ bitEncode p).length ≤ _
  rw [List.length_append, length_delimit]
  calc
    _ ≤ 24 * (n + 1) ^ 2 := by nlinarith [indices_bits n]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (reencode_state hx)) _)

/-! ### Polynomial running time on raw strings -/

private theorem polyVertex {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => vertexEq (x s) (y s) := polyNatEq hx hy

private theorem polySub {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => sub (x s) (y s) := by
  refine polyAllF ?_ hy hx
  exact polyAnyF (P := vertexEq) (polyVertex polyFirstFrame polyAfterFrame)
    polyAfterFrame polyFirstFrame

private theorem polyFace {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => faceEq (x s) (y s) :=
  combine Bool.and (polySub hx hy) (polySub hy hx)

private theorem polyClosed {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => closed (x s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hv := polyVertex f a
  have hd : IsPolyTime fun s => deletion (firstFrame s) (afterFrame s) := by
    refine combine Bool.and (combine Bool.and (polySub a (f.comp f))
      (polyNotB (polyAnyF (P := vertexEq) hv (f.comp a) a))) ?_
    refine polyAllF ?_ (polyPack (f.comp a) a) (f.comp f)
    exact combine Bool.or (polyVertex a (f.comp f)) (polyAnyF (P := vertexEq) hv a (f.comp a))
  refine polyAllF ?_ hx hx
  refine polyAllF ?_ (polyPack f a) a
  exact polyAnyF (P := deletion) hd (polyPack (f.comp a) a) (f.comp f)

private theorem polyTable {t : Bits → Bits} (ht : IsPolyTime t) :
    IsPolyTime fun s => tableOK (t s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hp : IsPolyTime fun s => predecessor (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq (a.comp f) (a.comp a))
      (polyFrameCountEq f (polyPack (polyConst (bitEncode false)) (a.comp a)))
  refine polyAllF ?_ ht ht
  exact combine Bool.or (polyVertex (a.comp f) (polyConst []))
    (polyAnyF (P := predecessor) hp (a.comp f) f)

private theorem polyDistinct {eq : Bits → Bits → Bool}
    (he : ∀ {u v : Bits → Bits}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => eq (u s) (v s)) {t x : Bits → Bits} (ht : IsPolyTime t)
    (hx : IsPolyTime x) : IsPolyTime fun s => distinct eq (t s) (x s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hi := f.comp a
  have hj := a.comp f
  have hu := f.comp f
  have hc : IsPolyTime fun s => compareAt eq (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.and
      (combine Bool.and (polyFrameLt hi hu) (polyFrameLt hj hu)) (polyNotB (polyVertex hi hj))))
      (polyNotB (he (polyFrameAt hi hu) (polyFrameAt hj hu)))
  refine combine Bool.and (polyAnyF ?_ hx ht) (polyAllF ?_ (polyPack hx ht) ht)
  · exact polyFrameCountEq hj f
  · exact polyAllF (P := compareAt eq) hc (polyPack hu hj) hi

private theorem polyWell {t x : Bits → Bits} (ht : IsPolyTime t) (hx : IsPolyTime x) :
    IsPolyTime fun s => well (t s) (x s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (polyTable ht)
    (polyDistinct (eq := faceEq) polyFace ht hx)) (polyAllF (P := distinct vertexEq)
      (polyDistinct (eq := vertexEq) polyVertex polyFirstFrame polyAfterFrame) ht hx))
    (polyClosed hx)

private theorem polyMaximal {x b : Bits → Bits} (hx : IsPolyTime x) (hb : IsPolyTime b) :
    IsPolyTime fun s => maximalFace (x s) (b s) := by
  refine polyAllF ?_ hb hx
  exact combine Bool.or (polyNotB (polySub polyFirstFrame polyAfterFrame))
    (polyFace polyAfterFrame polyFirstFrame)

private theorem polyUnique {x u v : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => uniqueFacet (x s) (u s) (v s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  refine combine Bool.and (combine Bool.and (polyMaximal hx hv) (polySub hu hv))
    (polyAllF ?_ (polyPack hx (polyPack hu hv)) hx)
  exact combine Bool.or (polyNotB (combine Bool.and (polyMaximal (f.comp f) a)
    (polySub ((f.comp a).comp f) a))) (polyFace a ((f.comp a).comp a))

private theorem polyRemainder {x y u v : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => remainder (x s) (y s) (u s) (v s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm : IsPolyTime fun s => present (firstFrame (firstFrame s)) (afterFrame s) :=
    polyAnyF (P := faceEq) (polyFace f a) a (f.comp f)
  have hr : IsPolyTime fun s => retained (afterFrame (firstFrame s)) (afterFrame s) :=
    polyNotB (combine Bool.and (polySub ((f.comp a).comp f) a) (polySub a ((f.comp a).comp a)))
  refine combine Bool.and (polyAllF ?_ (polyPack hx (polyPack hu hv)) hy)
    (polyAllF ?_ (polyPack hy (polyPack hu hv)) hx)
  · exact combine Bool.and hm hr
  · exact combine Bool.or (polyNotB hr) hm

private theorem polyStep (d : ℕ) : IsPolyTime fun s => step d (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hx := f.comp f
  have hy := (f.comp a).comp f
  have hu := (f.comp a).comp a
  have hw : IsPolyTime fun s => witness (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyUnique hx hu a) (polyRemainder hx hy hu a)
  refine polyAnyF ?_ (polyPack f a) f
  exact combine Bool.and (polyNotB (polyFrameLt (polyConst (bitEncode d)) a))
    (polyAnyF (P := witness) hw (polyPack hx (polyPack (f.comp a) a)) hx)

private theorem polyProgress (d : ℕ) {w x : Bits → Bits} (hw : IsPolyTime w) (hx : IsPolyTime x) :
    IsPolyTime fun s => progress d (w s) (x s) :=
  combine Bool.or (polyNotB (polyFrameLt (polyConst []) hx)) (polyAnyF (P := step d)
    (polyStep d) hx hw)

private def verify (d : ℕ) (q : Bits × Bits) :=
  (bitDecode (α := State) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    well (firstFrame q.2) q.1 && traceOK d q.1 (afterFrame q.2)

private theorem polyVerify (d : ℕ) : IsPolyTime (verify d) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := hw.comp polyAfterFrame
  have hi := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool)))
    (polyDecodable_list hi)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyWell (hw.comp polyFirstFrame) hx)) (combine Bool.and (polyProgress d hp hx)
      (polyAllF (P := progress d) (polyProgress d polyFirstFrame polyAfterFrame) hp hp))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, traceOK]

private theorem verify_spec (d : ℕ) {x w : Bits} {i : State} {r : Table} {p : List State}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (r, p)) :
    verify d (x, w) = true ↔ (Valid r ∧ HasIndex r i.length ∧ (∀ s ∈ i, HasIndex r s.length) ∧
      WellFormed i) ∧ Trace d i p := by
  obtain ⟨ht, hp⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    well_spec ht hx, traceOK_spec d hx hp]

/-- **d-COLLAPSIBILITY belongs to NP for every fixed `d ≥ 4`.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dCollapsibility_mem_NP (d : ℕ) (_hd : 4 ≤ d) :
    dCollapsibilityDec d ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.C 3 * Polynomial.X + 1) ^ 2, verify d, polyVerify d,
    fun x => ?_⟩
  cases hx : bitDecode (α := State) x with
  | none => simp [dCollapsibilityDec, hx, verify]
  | some i =>
    simp only [dCollapsibilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h⟩
      obtain ⟨p, hp, hlen, hsub⟩ := trace_complete hi.1 h
      refine ⟨bitEncode (indices (bitEncode i).length, p), ?_, ?_⟩
      · simpa using short_certificate hx hlen hsub
      · exact (verify_spec d hx (bitDecode_bitEncode _)).mpr
          ⟨⟨indices_valid _, indices_cover (rows_le i).1,
            fun s hs => indices_cover ((rows_le i).2 s hs), hi⟩, hp⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨r, p⟩ := c
        obtain ⟨⟨_, _, _, hi⟩, hp⟩ := (verify_spec d hx hw).mp hv
        exact ⟨hi, hp.sound⟩

end MetaMathlibExt.Complexity.NPComplete.DCollapsibility
