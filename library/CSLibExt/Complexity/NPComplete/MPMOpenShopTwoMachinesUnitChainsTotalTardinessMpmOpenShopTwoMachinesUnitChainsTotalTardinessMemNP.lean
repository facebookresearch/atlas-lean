/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Membership in NP for two-machine unit-chain open-shop total tardiness

* `mpmOpenShopTwoMachinesUnitChainsTotalTardiness_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardiness

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)
open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Bits := List Bool

private lemma unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  simp [Nat.Ico_succ_singleton]

/-- Replace each start time by the number of occupied slots strictly before it. -/
private lemma compact {i : Instance}
    (h : MPMOpenShopTwoMachinesUnitChainsTotalTardinessFeasible i) :
    ∃ σ : Fin i.2.1.length → Fin i.1.length → ℕ,
      ∃ a : Fin i.2.1.length → Fin i.1.length → Fin 2,
        IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧
        (∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)) ≤ i.2.2.2 ∧
        ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.1.length * i.1.length := by
  classical
  obtain ⟨σ, a, ⟨⟨hm, hj, hc⟩, hp⟩, ht⟩ := h
  let occupied := (Finset.univ : Finset (Fin i.2.1.length × Fin i.1.length)).image
    (fun p => σ p.1 p.2)
  let rank (t : ℕ) := (occupied.filter (· < t)).card
  have hrank {x y : ℕ} (hx : x ∈ occupied) (hxy : x < y) : rank x < rank y := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        (Finset.mem_filter.mp hz).2.trans hxy⟩
    · intro he
      have hx' : x ∈ occupied.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
      rw [← he] at hx'
      exact Nat.lt_irrefl x (Finset.mem_filter.mp hx').2
  have hmem (j : Fin i.2.1.length) (s : Fin i.1.length) : σ j s ∈ occupied :=
    Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have hne {x y : ℕ} (hx : x ∈ occupied) (hy : y ∈ occupied) (hxy : x ≠ y) :
      rank x ≠ rank y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact (hrank hx h).ne
    · exact (hrank hy h).ne'
  have hrank_le (t : ℕ) : rank t ≤ t := by
    calc
      rank t ≤ (Finset.range t).card := Finset.card_le_card fun z hz =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
      _ = t := Finset.card_range t
  let τ j s := rank (σ j s)
  have htime j : completionTime (fun _ _ => 1) τ j ≤ completionTime (fun _ _ => 1) σ j := by
    apply Finset.sup_le
    intro s hs
    exact (Nat.add_le_add_right (hrank_le _) 1).trans (Finset.le_sup (f := fun s => σ j s + 1) hs)
  refine ⟨τ, a, ⟨⟨hm, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s u hsu
    exact (unit_disjoint _ _).2 (hne (hmem j s) (hmem j u)
      ((unit_disjoint _ _).1 (hj j s u hsu)))
  · intro j s k u hsu ha
    exact (unit_disjoint _ _).2 (hne (hmem j s) (hmem k u)
      ((unit_disjoint _ _).1 (hc j s k u hsu ha)))
  · intro j k hjk s
    apply Finset.sup_le
    intro u hu
    have hlt : σ j u < σ k s :=
      (Finset.le_sup (f := fun u => σ j u + 1) hu).trans (hp j k hjk s)
    exact hrank (hmem j u) hlt
  · exact (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (htime j) _).trans ht
  · intro j
    apply Finset.sup_le
    intro s _
    have hlt : rank (σ j s) < occupied.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro he
      have hmem' := hmem j s
      rw [← he] at hmem'
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem').2
    exact hlt.trans_le (by
      simpa [occupied] using (Finset.card_image_le
        (s := (Finset.univ : Finset (Fin i.2.1.length × Fin i.1.length)))
        (f := fun p => σ p.1 p.2)))

/-- A field is a polynomial-time extraction that preserves the decoded value. -/
private structure Field (Γ α : Type) [BitstringEncoding Γ] [BitstringEncoding α]
    (read : Γ → α) where
  run : Bits → Bits
  poly : IsPolyTime run
  spec : ∀ {x g}, bitDecode x = some g → bitDecode (run x) = some (read g)

/-- A check comes with its polynomial implementation and its meaning on decoded words. -/
private structure Check (Γ : Type) [BitstringEncoding Γ] (P : Γ → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  spec : ∀ {x g}, bitDecode x = some g → (run x = true ↔ P g)

variable {Γ α β : Type} [BitstringEncoding Γ]
  [BitstringEncoding α] [BitstringEncoding β]

private def Field.input : Field Γ Γ id :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

private def Field.constant (a : α) : Field Γ α (fun _ => a) :=
  ⟨fun _ => bitEncode a, polyConst _, fun _ => bitDecode_bitEncode _⟩

private def Field.left {f : Γ → α × β} (a : Field Γ (α × β) f) :
    Field Γ α (fun g => (f g).1) :=
  ⟨fun x => firstFrame (a.run x), a.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (a.spec h)).1⟩

private def Field.right {f : Γ → α × β} (a : Field Γ (α × β) f) :
    Field Γ β (fun g => (f g).2) :=
  ⟨fun x => afterFrame (a.run x), a.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (a.spec h)).2⟩

private theorem decode_pack {a : α} {b : β} {x y : Bits}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [hx, hy]

private def Check.and {P Q : Γ → Prop} (a : Check Γ P) (b : Check Γ Q) :
    Check Γ (fun x => P x ∧ Q x) :=
  ⟨fun x => a.run x && b.run x, combine Bool.and a.poly b.poly,
    fun h => by simp only [Bool.and_eq_true, a.spec h, b.spec h]⟩

private def Check.or {P Q : Γ → Prop} (a : Check Γ P) (b : Check Γ Q) :
    Check Γ (fun x => P x ∨ Q x) :=
  ⟨fun x => a.run x || b.run x, combine Bool.or a.poly b.poly,
    fun h => by simp only [Bool.or_eq_true, a.spec h, b.spec h]⟩

private def Check.not {P : Γ → Prop} (a : Check Γ P) : Check Γ (fun x => ¬ P x) :=
  ⟨fun x => !a.run x, polyNotB a.poly, by
    intro x g h
    rw [← a.spec h]
    cases a.run x <;> decide⟩

private def Check.congr {P Q : Γ → Prop} (a : Check Γ P) (h : ∀ x, P x ↔ Q x) : Check Γ Q :=
  ⟨a.run, a.poly, fun hx => (a.spec hx).trans (h _)⟩

private def Check.implies {P Q : Γ → Prop} (a : Check Γ P) (b : Check Γ Q) :
    Check Γ (fun x => P x → Q x) :=
  (a.not.or b).congr fun x => by
    classical
    by_cases h : P x <;> simp [h]

private def Check.all {xs : Γ → List α} {P : Γ × α → Prop}
    (a : Field Γ (List α) xs) (b : Check (Γ × α) P) :
    Check Γ (fun g => ∀ v ∈ xs g, P (g, v)) where
  run x := allF (fun c v => b.run (delimit c ++ v)) x (a.run x)
  poly := polyAllF (by simpa [Function.comp_def] using
    (polyPack polyFirstFrame polyAfterFrame).comp b.poly) (Field.input (Γ := Γ)).poly a.poly
  spec := by
    classical
    intro x g hx
    rw [allF_decode (a.spec hx) (Q := fun v => decide (P (g, v)))]
    · simp
    · intro v d hv
      exact Bool.eq_iff_iff.mpr
        ((b.spec (decode_pack hx hv)).trans (iff_of_eq decide_eq_true_eq).symm)

private def Check.any {xs : Γ → List α} {P : Γ × α → Prop}
    (a : Field Γ (List α) xs) (b : Check (Γ × α) P) :
    Check Γ (fun g => ∃ v ∈ xs g, P (g, v)) := by
  refine ((Check.all a b.not).not).congr ?_
  intro g
  classical
  constructor
  · intro h
    by_contra hn
    exact h fun j hj hj' => hn ⟨j, hj, hj'⟩
  · rintro ⟨j, hj, hj'⟩ h
    exact h j hj hj'

private theorem nat_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n :=
  Option.some.inj h

private def Check.lt {f g : Γ → ℕ} (a : Field Γ ℕ f) (b : Field Γ ℕ g) :
    Check Γ (fun x => f x < g x) :=
  ⟨fun x => decide (decodeNat (a.run x) < decodeNat (b.run x)), polyNatLt a.poly b.poly,
    fun h => by rw [nat_decode (a.spec h), nat_decode (b.spec h), decide_eq_true_eq]⟩

private def Check.eq {f g : Γ → ℕ} (a : Field Γ ℕ f) (b : Field Γ ℕ g) :
    Check Γ (fun x => f x = g x) :=
  ⟨fun x => decide (decodeNat (a.run x) = decodeNat (b.run x)), polyNatEq a.poly b.poly,
    fun h => by rw [nat_decode (a.spec h), nat_decode (b.spec h), decide_eq_true_eq]⟩

private def Check.le {f g : Γ → ℕ} (a : Field Γ ℕ f) (b : Field Γ ℕ g) :
    Check Γ (fun x => f x ≤ g x) :=
  (Check.lt b a).not.congr fun _ => Nat.not_lt

private def Check.inRange {f : Γ → ℕ} {g : Γ → List α}
    (j : Field Γ ℕ f) (xs : Field Γ (List α) g) : Check Γ (fun x => f x < (g x).length) :=
  ⟨fun x => frameLt (j.run x) (xs.run x), polyFrameLt j.poly xs.poly, fun h => by
    rw [frameLt_decode (xs.spec h), nat_decode (j.spec h), decide_eq_true_eq]⟩

private def Field.getD {f : Γ → List α} {g : Γ → ℕ} (xs : Field Γ (List α) f)
    (j : Field Γ ℕ g) (d : α) : Field Γ α (fun x => (f x)[g x]?.getD d) where
  run x := if frameLt (j.run x) (xs.run x) then frameAt (j.run x) (xs.run x) else bitEncode d
  poly := polyIte (polyFrameLt j.poly xs.poly) (polyFrameAt j.poly xs.poly) (polyConst _)
  spec := by
    intro x a h
    rw [frameLt_decode (xs.spec h), nat_decode (j.spec h)]
    by_cases hj : g a < (f a).length
    · simp only [hj, decide_true, ite_true, List.getElem?_eq_getElem, Option.getD_some]
      simpa only [nat_decode (j.spec h)] using
        frameAt_decode (xs.spec h) (j := j.run x) (by simpa only [nat_decode (j.spec h)] using hj)
    · simp [hj, bitDecode_bitEncode]

private def Check.addEq {f g h : Γ → ℕ} (a : Field Γ ℕ f) (b : Field Γ ℕ g)
    (c : Field Γ ℕ h) : Check Γ (fun x => f x + g x = h x) where
  run x := Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (c.run x)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a.run x)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b.run x)))) [true, true]
  poly := by
    have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
    have hnums := polyPack (c.poly.comp hn)
      (polyPack (a.poly.comp hn) ((b.poly.comp hn).comp polyDelimit))
    exact (polyPair hnums (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  spec := by
    intro x d hd
    simp only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, nat_decode (a.spec hd),
      nat_decode (b.spec hd), nat_decode (c.spec hd)]
    rw [show delimit (encodeNat (h d)) ++ (delimit (encodeNat (f d)) ++ delimit (encodeNat (g d))) =
        Cslib.Complexity.Karp.encodeSS [f d, g d] (h d) by
      simp [Cslib.Complexity.Karp.encodeSS]]
    rw [Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
    simp [Cslib.Complexity.Karp.SSVerify.pick]

private def Field.outer {f : Γ → α} (a : Field Γ α f) :
    Field (Γ × β) α (fun x => f x.1) :=
  ⟨fun x => a.run (firstFrame x), polyFirstFrame.comp a.poly,
    fun h => a.spec (decode_pair_fields h).1⟩

private def Field.argument : Field (Γ × α) α Prod.snd :=
  Field.input.right

private def Check.inside {xs : Γ → List α} {es : Γ → List ℕ} {P : Γ × ℕ → Prop}
    (a : Field Γ (List α) xs) (b : Field Γ (List ℕ) es) (body : Check (Γ × ℕ) P) :
    Check Γ (fun g => ∀ j ∈ es g, j < (xs g).length → P (g, j)) :=
  Check.all b ((Check.inRange Field.argument a.outer).implies body)

private def Check.mem {f : Γ → ℕ} {xs : Γ → List ℕ}
    (a : Field Γ ℕ f) (b : Field Γ (List ℕ) xs) : Check Γ (fun g => f g ∈ xs g) :=
  (Check.any b (Check.eq a.outer Field.argument)).congr fun x => by
    constructor
    · rintro ⟨j, hj, he⟩
      change f x = j at he
      rw [he]
      exact hj
    · intro h
      exact ⟨f x, h, rfl⟩

private def Check.differentSets {xs ys : Γ → List ℕ}
    (a : Field Γ (List ℕ) xs) (b : Field Γ (List ℕ) ys) :
    Check Γ (fun g => (xs g).toFinset ≠ (ys g).toFinset) :=
  ((Check.any a (Check.mem Field.argument b.outer).not).or
    (Check.any b (Check.mem Field.argument a.outer).not)).congr fun g => by
      classical
      simp only [ne_eq, Finset.ext_iff, List.mem_toFinset]
      constructor
      · rintro (⟨x, hx, hy⟩ | ⟨x, hy, hx⟩) h
        · exact hy ((h x).mp hx)
        · exact hx ((h x).mpr hy)
      · intro h
        by_contra hn
        apply h
        intro x
        exact ⟨fun hx => by by_contra hy; exact hn (Or.inl ⟨x, hx, hy⟩),
          fun hy => by by_contra hx; exact hn (Or.inr ⟨x, hy, hx⟩)⟩

private abbrev Operation := ℕ × ℕ

-- Completion bound, tardiness charge, running totals before and after this job, and its operations.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List Operation

-- Largest index in the enumeration, the indices, and the schedule rows in job order.
private abbrev Certificate := ℕ × List ℕ × List Row

private def rowAt {rs : Γ → List Row} {j : Γ → ℕ}
    (r : Field Γ (List Row) rs) (b : Field Γ ℕ j) :=
  r.getD b default

private def opAt {rs : Γ → List Row} {j s : Γ → ℕ}
    (rows : Field Γ (List Row) rs) (job : Field Γ ℕ j) (s : Field Γ ℕ s) :=
  (rowAt rows job).right.right.right.right.getD s default

private def enumCheck {m : Γ → ℕ} {es : Γ → List ℕ}
    (m : Field Γ ℕ m) (es : Field Γ (List ℕ) es) :=
  (Check.mem m es).and (Check.all es
    ((Check.eq Field.argument (Field.constant 0)).or
      (Check.any es.outer (Check.addEq Field.argument (Field.constant 1)
        (Field.argument (Γ := Γ) (α := ℕ)).outer))))

private def stagesCheck {μ : Γ → List (List ℕ)} {e : Γ → List ℕ}
    (stages : Field Γ (List (List ℕ)) μ) (ids : Field Γ (List ℕ) e) :=
  (Check.inRange (Field.constant 0) stages).and (Check.inside stages ids
    (let s := Field.argument (Γ := Γ) (α := ℕ)
     let machines := stages.outer.getD s []
     ((Check.inRange (Field.constant 0) machines).and
       (Check.all machines (Check.lt Field.argument (Field.constant 2)))).and
       (Check.inside stages.outer ids.outer
         ((Check.eq s.outer Field.argument).or
           (Check.differentSets machines.outer (stages.outer.outer.getD Field.argument []))))))

private def jobCheck {p : Γ → Instance} {e : Γ → List ℕ} {rs : Γ → List Row}
    (i : Field Γ Instance p) (ids : Field Γ (List ℕ) e) (rows : Field Γ (List Row) rs) :=
  Check.inside i.right.left ids
    (let j := Field.argument (Γ := Γ) (α := ℕ)
     let r := rowAt rows.outer j
     let due := i.outer.right.left.getD j 0
     let stages := i.outer.left
     let c := r.left
     let charge := r.right.left
     let before := r.right.right.left
     let after := r.right.right.right.left
     ((Check.eq j (Field.constant 0)).implies (Check.eq before (Field.constant 0))).and
       ((Check.addEq before charge after).and
       ((Check.le after i.outer.right.right.right).and
       (((Check.le c due).or (Check.addEq due charge c)).and
       (Check.inside stages ids.outer
         (let s := Field.argument
          let op := opAt rows.outer.outer j.outer s
          (Check.lt op.left c.outer).and
            ((Check.lt op.right (Field.constant 2)).and
              (Check.mem op.right (stages.outer.getD s [])))))))))

private def pairCheck {p : Γ → Instance} {e : Γ → List ℕ} {rs : Γ → List Row}
    (i : Field Γ Instance p) (ids : Field Γ (List ℕ) e) (rows : Field Γ (List Row) rs) :=
  Check.inside i.right.left ids (Check.inside i.right.left.outer ids.outer
    (let j := (Field.argument (Γ := Γ) (α := ℕ)).outer
     let k := Field.argument
     let stages := i.left.outer.outer
     let rj := rowAt rows.outer.outer j
     let rk := rowAt rows.outer.outer k
     ((Check.addEq j (Field.constant 1) k).implies
       (Check.eq rj.right.right.right.left rk.right.right.left)).and
       (Check.inside stages ids.outer.outer
         (Check.inside stages.outer ids.outer.outer.outer
           (let s := (Field.argument (α := ℕ)).outer
            let t := Field.argument
            let a := opAt rows.outer.outer.outer.outer j.outer.outer s
            let b := opAt rows.outer.outer.outer.outer k.outer.outer t
            let sameJob := Check.eq j.outer.outer k.outer.outer
            (sameJob.and (Check.eq s t)).or
              ((sameJob.not.and (Check.eq a.right b.right).not).or
                (Check.eq a.left b.left).not))))))

private def arcCheck {p : Γ → Instance} {e : Γ → List ℕ} {rs : Γ → List Row}
    (i : Field Γ Instance p) (ids : Field Γ (List ℕ) e) (rows : Field Γ (List Row) rs) :=
  Check.inside i.right.right.left ids
    (let j := Field.argument (Γ := Γ) (α := ℕ)
     let arcs := i.right.right.left.outer
     let due := i.right.left.outer
     let arc := arcs.getD j default
     let c := (rowAt rows.outer arc.left).left
     (Check.inRange arc.left due).and ((Check.inRange arc.right due).and
       ((Check.inside i.left.outer ids.outer
          (Check.le c.outer (opAt rows.outer.outer arc.right.outer Field.argument).left)).and
        (Check.inside arcs ids.outer
          (let k := Field.argument
           let b := arcs.outer.getD k default
           ((Check.eq arc.left.outer b.left).or (Check.eq arc.right.outer b.right)).implies
             (Check.eq j.outer k))))))

private def scheduleCheck :=
  let i := (Field.input (Γ := Instance × Certificate)).left
  let cert := (Field.input (Γ := Instance × Certificate)).right
  let m := cert.left
  let ids := cert.right.left
  let rows := cert.right.right
  (enumCheck m ids).and ((Check.inRange m i.left).not.and
    ((Check.inRange m i.right.left).not.and ((Check.inRange m i.right.right.left).not.and
      ((stagesCheck i.left ids).and
        ((jobCheck i ids rows).and ((pairCheck i ids rows).and (arcCheck i ids rows)))))))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome &&
    scheduleCheck.run (delimit p.1 ++ p.2)

private lemma polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := (polyFirstFrame.comp hu)
  have hw := (polyAfterFrame.comp hu)
  have hn := polyDecodable_nat
  have hns := polyDecodable_list hn
  have hpair := polyDecodable_prod hn hn
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list hns)
      (polyDecodable_prod hns (polyDecodable_prod (polyDecodable_list hpair) hn))
  have hr : PolyDecodable Row := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hpair))))
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod hn (polyDecodable_prod hns (polyDecodable_list hr))
  refine polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp scheduleCheck.poly)) ?_
  rintro ⟨x, w⟩
  simp only [verify, Function.comp_apply, show bitEncode (x, w) =
    delimit (bitEncode x) ++ bitEncode w from rfl, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

private lemma covers {m : ℕ} {es : List ℕ} (hm : m ∈ es)
    (hp : ∀ j ∈ es, j = 0 ∨ ∃ k ∈ es, k + 1 = j) :
    ∀ j ≤ m, j ∈ es := by
  have hdown (d : ℕ) : m - d ∈ es := by
    induction d with
    | zero => simpa using hm
    | succ d ih =>
      rcases hp _ ih with h | ⟨k, hk, he⟩
      · rwa [show m - (d + 1) = m - d by omega]
      · rwa [show m - (d + 1) = k by omega]
  intro j hj
  simpa [Nat.sub_sub_self hj] using hdown (m - j)

private def row (rs : List Row) (j : ℕ) : Row := rs[j]?.getD default

private def operation (rs : List Row) (j s : ℕ) : Operation :=
  (row rs j).2.2.2.2[s]?.getD default

private def stage (i : Instance) (s : ℕ) : List ℕ := i.1[s]?.getD []

private def dueDate (i : Instance) (j : ℕ) : ℕ := i.2.1[j]?.getD 0

private def edge (i : Instance) (a : ℕ) : ℕ × ℕ := i.2.2.1[a]?.getD default

private def Valid (i : Instance) (rs : List Row) : Prop :=
  0 < i.1.length ∧
  (∀ s : Fin i.1.length, 0 < (stage i s).length ∧
    (∀ m ∈ stage i s, m < 2) ∧
    ∀ t : Fin i.1.length, (s : ℕ) = t ∨ (stage i s).toFinset ≠ (stage i t).toFinset) ∧
  (∀ j : Fin i.2.1.length,
    ((j : ℕ) = 0 → (row rs j).2.2.1 = 0) ∧
    (row rs j).2.2.1 + (row rs j).2.1 = (row rs j).2.2.2.1 ∧
    (row rs j).2.2.2.1 ≤ i.2.2.2 ∧
    ((row rs j).1 ≤ dueDate i j ∨ dueDate i j + (row rs j).2.1 = (row rs j).1) ∧
    ∀ s : Fin i.1.length, (operation rs j s).1 < (row rs j).1 ∧
      (operation rs j s).2 < 2 ∧ (operation rs j s).2 ∈ stage i s) ∧
  (∀ j k : Fin i.2.1.length,
    ((j : ℕ) + 1 = k → (row rs j).2.2.2.1 = (row rs k).2.2.1) ∧
    ∀ s t : Fin i.1.length, ((j : ℕ) = k ∧ (s : ℕ) = t) ∨
      (((j : ℕ) ≠ k ∧ (operation rs j s).2 ≠ (operation rs k t).2) ∨
        (operation rs j s).1 ≠ (operation rs k t).1)) ∧
  ∀ a : Fin i.2.2.1.length,
    (edge i a).1 < i.2.1.length ∧ (edge i a).2 < i.2.1.length ∧
    (∀ s : Fin i.1.length, (row rs (edge i a).1).1 ≤ (operation rs (edge i a).2 s).1) ∧
    ∀ b : Fin i.2.2.1.length,
      (edge i a).1 = (edge i b).1 ∨ (edge i a).2 = (edge i b).2 → (a : ℕ) = b

private lemma forall_fin_iff {es : List ℕ} {n : ℕ} (hr : ∀ j < n, j ∈ es) (P : ℕ → Prop) :
    (∀ j ∈ es, j < n → P j) ↔ ∀ j : Fin n, P j :=
  ⟨fun h j => h j (hr j j.isLt) j.isLt, fun h j _ hj => h ⟨j, hj⟩⟩

private lemma run_iff {x w : Bits} {i : Instance} {m : ℕ} {es : List ℕ} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (m, es, rs)) :
    verify (x, w) = true ↔
      (m ∈ es ∧ (∀ j ∈ es, j = 0 ∨ ∃ k ∈ es, k + 1 = j)) ∧
      i.1.length ≤ m ∧ i.2.1.length ≤ m ∧ i.2.2.1.length ≤ m ∧ Valid i rs := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  rw [scheduleCheck.spec (decode_pack hx hw)]
  dsimp only [id]
  have transfer (hm : m ∈ es ∧ (∀ j ∈ es, j = 0 ∨ ∃ k ∈ es, k + 1 = j))
      (hs : i.1.length ≤ m) (hj : i.2.1.length ≤ m) (ha : i.2.2.1.length ≤ m) :
      (∀ j < i.1.length, j ∈ es) ∧ (∀ j < i.2.1.length, j ∈ es) ∧
        ∀ j < i.2.2.1.length, j ∈ es :=
    ⟨fun _ h => covers hm.1 hm.2 _ (h.le.trans hs),
      fun _ h => covers hm.1 hm.2 _ (h.le.trans hj),
      fun _ h => covers hm.1 hm.2 _ (h.le.trans ha)⟩
  simp only [Nat.not_lt]
  refine and_congr_right fun hm => and_congr_right fun hs => and_congr_right fun hj =>
    and_congr_right fun ha => ?_
  obtain ⟨hs', hj', ha'⟩ := transfer hm hs hj ha
  simp only [forall_fin_iff hs', forall_fin_iff hj', forall_fin_iff ha', Valid, and_assoc,
    row, operation, stage, dueDate, edge]

private lemma stage_eq (i : Instance) (s : Fin i.1.length) : stage i s = i.1.get s := by
  simp [stage]

private lemma dueDate_eq (i : Instance) (j : Fin i.2.1.length) :
    dueDate i j = i.2.1.get j := by
  simp [dueDate]

private lemma edge_eq (i : Instance) (a : Fin i.2.2.1.length) :
    edge i a = i.2.2.1.get a := by
  simp [edge]

private lemma budget_sound {i : Instance} {rs : List Row} (h : Valid i rs) :
    (∑ j : Fin i.2.1.length, (row rs j).2.1) ≤ i.2.2.2 := by
  obtain ⟨_, _, hj, hp, _⟩ := h
  let charge (j : ℕ) := (row rs j).2.1
  have hbefore (k : ℕ) (hk : k < i.2.1.length) :
      (row rs k).2.2.1 = ∑ j ∈ Finset.range k, charge j := by
    induction k with
    | zero => simpa using (hj ⟨0, hk⟩).1 rfl
    | succ k ih =>
      let j : Fin i.2.1.length := ⟨k, Nat.lt_of_succ_lt hk⟩
      let j' : Fin i.2.1.length := ⟨k + 1, hk⟩
      rw [← (hp j j').1 rfl, Finset.sum_range_succ, ← ih j.isLt]
      exact (hj j).2.1.symm
  rw [Fin.sum_univ_eq_sum_range charge]
  cases hn : i.2.1.length with
  | zero => simp
  | succ k =>
    let j : Fin i.2.1.length := ⟨k, by omega⟩
    rw [Finset.sum_range_succ, ← hbefore k j.isLt, (hj j).2.1]
    exact (hj j).2.2.1

private lemma valid_sound {i : Instance} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  have hbudget := budget_sound h
  obtain ⟨hs, hst, hj, hp, he⟩ := h
  have hstage s := hst s
  simp only [stage_eq] at hstage
  have hs0 : i.1 ≠ [] := by
    intro heq
    simp [heq] at hs
  have hArcMem {a : ℕ × ℕ} (ha : a ∈ i.2.2.1) :
      ∃ t : Fin i.2.2.1.length, edge i t = a := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨k, hk⟩, edge_eq _ _⟩
  have hArcInj {a b : Fin i.2.2.1.length}
      (hab : (edge i a).1 = (edge i b).1 ∨ (edge i a).2 = (edge i b).2) : a = b :=
    Fin.ext ((he a).2.2.2 b hab)
  have hlt {u v : ℕ} (huv : (u, v) ∈ i.2.2.1) : (row rs u).1 < (row rs v).1 := by
    obtain ⟨a, ha⟩ := hArcMem huv
    have hab := he a
    rw [ha] at hab
    let t : Fin i.1.length := ⟨0, hs⟩
    exact (hab.2.2.1 t).trans_lt ((hj ⟨v, hab.2.1⟩).2.2.2.2 t).1
  have htrans {u v : ℕ} (huv : Relation.TransGen (fun a b => (a, b) ∈ i.2.2.1) u v) :
      (row rs u).1 < (row rs v).1 := by
    induction huv with
    | single h => exact hlt h
    | tail _ h ih => exact ih.trans (hlt h)
  constructor
  · refine ⟨⟨hs0, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, fun j h => (Nat.lt_irrefl _ (htrans h))⟩⟩
    · intro ms hm m hmem
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hm
      exact (hstage ⟨s, hs⟩).2.1 m hmem
    · rw [List.nodup_iff_injective_get]
      intro s t hEq
      let s' : Fin i.1.length := ⟨s, by simpa only [List.length_map] using s.isLt⟩
      let t' : Fin i.1.length := ⟨t, by simpa only [List.length_map] using t.isLt⟩
      have hsame : (i.1.get s').toFinset = (i.1.get t').toFinset := by simpa [s', t'] using hEq
      exact Fin.ext ((hstage s').2.2 t' |>.resolve_right (fun hne => hne hsame))
    · intro ms hm hempty
      obtain ⟨s, hs, hEq⟩ := List.mem_iff_getElem.mp hm
      have hn := (hstage ⟨s, hs⟩).1
      change 0 < i.1[s].length at hn
      simp [hEq, hempty] at hn
    · rw [List.nodup_iff_injective_get]
      intro a b hab
      exact hArcInj (Or.inl (congrArg Prod.fst (by simpa only [edge_eq] using hab)))
    · intro a ha
      obtain ⟨j, hj⟩ := hArcMem ha
      exact hj ▸ ⟨(he j).1, (he j).2.1⟩
    · intro a ha b hb hab
      obtain ⟨j, hja⟩ := hArcMem ha
      obtain ⟨k, hkb⟩ := hArcMem hb
      rw [← hja, ← hkb] at hab ⊢
      rw [hArcInj (Or.inl hab)]
    · intro a ha b hb hab
      obtain ⟨j, hja⟩ := hArcMem ha
      obtain ⟨k, hkb⟩ := hArcMem hb
      rw [← hja, ← hkb] at hab ⊢
      rw [hArcInj (Or.inr hab)]
  · let σ (j : Fin i.2.1.length) (s : Fin i.1.length) := (operation rs j s).1
    let a (j : Fin i.2.1.length) (s : Fin i.1.length) : Fin 2 :=
      ⟨(operation rs j s).2, ((hj j).2.2.2.2 s).2.1⟩
    have hC j : completionTime (fun _ _ => 1) σ j ≤ (row rs j).1 :=
      Finset.sup_le fun s _ => ((hj j).2.2.2.2 s).1
    refine ⟨σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro j s
      simpa only [a, stage_eq] using ((hj j).2.2.2.2 s).2.2
    · intro j s t hst
      apply (unit_disjoint _ _).mpr
      rcases (hp j j).2 s t with heq | ⟨hne, _⟩ | hne
      · exact False.elim (hst (Fin.ext heq.2))
      · exact False.elim (hne rfl)
      · exact hne
    · intro j s k t hst ham
      apply (unit_disjoint _ _).mpr
      rcases (hp j k).2 s t with heq | ⟨_, hne⟩ | hne
      · exact False.elim (hst (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)))
      · exact False.elim (hne (congrArg Fin.val ham))
      · exact hne
    · intro j k hprec s
      obtain ⟨b, hb⟩ := hArcMem hprec
      have hb' := (he b).2.2.1 s
      rw [hb] at hb'
      exact (hC j).trans hb'
    · refine (Finset.sum_le_sum fun j _ => ?_).trans hbudget
      rw [← dueDate_eq]
      have hlt := hC j
      rcases (hj j).2.2.2.1 with he | he <;> omega

private def tardiness (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ) (j : ℕ) : ℕ :=
  if hj : j < i.2.1.length then completionTime (fun _ _ => 1) σ ⟨j, hj⟩ - i.2.1[j] else 0

private lemma tardiness_fin (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (j : Fin i.2.1.length) :
    tardiness i σ j = completionTime (fun _ _ => 1) σ j - i.2.1.get j := by
  simp [tardiness, j.isLt]

private def prefixTardiness (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range j, tardiness i σ k

private def scheduleRows (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) : List Row :=
  List.ofFn fun j =>
    (completionTime (fun _ _ => 1) σ j, tardiness i σ j, prefixTardiness i σ j,
      prefixTardiness i σ (j + 1), List.ofFn fun s => (σ j s, (a j s : ℕ)))

private lemma row_schedule (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) (j : Fin i.2.1.length) :
    row (scheduleRows i σ a) j =
      (completionTime (fun _ _ => 1) σ j, tardiness i σ j, prefixTardiness i σ j,
        prefixTardiness i σ (j + 1), List.ofFn fun s => (σ j s, (a j s : ℕ))) := by
  simp [row, scheduleRows]

private lemma op_schedule (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2)
    (j : Fin i.2.1.length) (s : Fin i.1.length) :
    operation (scheduleRows i σ a) j s = (σ j s, (a j s : ℕ)) := by
  rw [operation, row_schedule]
  simp

private lemma valid_complete {i : Instance} (hw : WellFormed i)
    {σ : Fin i.2.1.length → Fin i.1.length → ℕ} {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (h : IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (ht : (∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)) ≤ i.2.2.2) :
    Valid i (scheduleRows i σ a) := by
  obtain ⟨⟨hn, hm, hd⟩, hnon, ⟨ha, hb, hf, hg, _⟩⟩ := hw
  obtain ⟨⟨hmem, hjob, hmachine⟩, hprec⟩ := h
  have hsum : prefixTardiness i σ i.2.1.length ≤ i.2.2.2 := by
    rw [prefixTardiness, ← Fin.sum_univ_eq_sum_range (tardiness i σ)]
    simpa only [tardiness_fin] using ht
  have hcap {k : ℕ} (hk : k ≤ i.2.1.length) : prefixTardiness i σ k ≤ i.2.2.2 :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans hsum
  refine ⟨List.length_pos_iff.mpr hn, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [stage_eq]
    have hs : i.1.get s ∈ i.1 := List.get_mem _ _
    refine ⟨List.length_pos_iff.mpr (hnon _ hs), hm _ hs, ?_⟩
    intro t
    rw [stage_eq]
    by_cases hst : (s : ℕ) = t
    · exact Or.inl hst
    · right
      intro he
      let se : Fin (i.1.map List.toFinset).length := ⟨s, by simp⟩
      let te : Fin (i.1.map List.toFinset).length := ⟨t, by simp⟩
      have hie : (i.1.map List.toFinset).get se = (i.1.map List.toFinset).get te := by
        simpa [se, te] using he
      have hs' := congrArg Fin.val ((List.nodup_iff_injective_get.mp hd) hie)
      exact hst hs'
  · intro j
    simp only [row_schedule, dueDate_eq]
    refine ⟨fun hz => ?_, ?_, hcap j.isLt, ?_, ?_⟩
    · simp [prefixTardiness, hz]
    · exact (Finset.sum_range_succ _ _).symm
    · rw [tardiness_fin]
      omega
    · intro s
      rw [op_schedule, stage_eq]
      exact ⟨Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s), (a j s).isLt, hmem j s⟩
  · intro j k
    refine ⟨fun hnext => ?_, ?_⟩
    · simp [row_schedule, hnext]
    · intro s t
      simp only [op_schedule]
      by_cases hEq : j = k
      · subst k
        by_cases hst : s = t
        · exact Or.inl ⟨rfl, congrArg Fin.val hst⟩
        · exact Or.inr (Or.inr ((unit_disjoint _ _).1 (hjob j s t hst)))
      · by_cases hma : a j s = a k t
        · exact Or.inr (Or.inr ((unit_disjoint _ _).1
            (hmachine j s k t (fun hst => hEq (congrArg Prod.fst hst)) hma)))
        · exact Or.inr (Or.inl ⟨fun he => hEq (Fin.ext he), fun he => hma (Fin.ext he)⟩)
  · intro p
    have hm' : edge i p ∈ i.2.2.1 := edge_eq i p ▸ List.get_mem _ _
    obtain ⟨hleft, hright⟩ := hb _ hm'
    refine ⟨hleft, hright, ?_, ?_⟩
    · intro s
      let j : Fin i.2.1.length := ⟨(edge i p).1, hleft⟩
      let k : Fin i.2.1.length := ⟨(edge i p).2, hright⟩
      change (row (scheduleRows i σ a) j).1 ≤ (operation (scheduleRows i σ a) k s).1
      rw [row_schedule, op_schedule]
      exact hprec j k (by simpa [MultipurposeFlowShopPrecedenceMakespan.Prec, j, k] using hm') s
    · intro q hpq
      have hmq : edge i q ∈ i.2.2.1 := edge_eq i q ▸ List.get_mem _ _
      have heq := hpq.elim (hf _ hm' _ hmq) (hg _ hm' _ hmq)
      have heq' : i.2.2.1.get p = i.2.2.1.get q := by simpa only [edge_eq] using heq
      exact congrArg Fin.val ((List.nodup_iff_injective_get.mp ha) heq')

private lemma decodedBounds {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length := by
  obtain ⟨_, r, hxr, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨_, q, hrq, _, hq⟩ := decoded_pair_parts hr
  exact ⟨decoded_fst_list_length_le hx,
    (decoded_fst_list_length_le hr).trans (by simp [hxr]),
    (decoded_fst_list_length_le hq).trans
      (by simp only [hxr, hrq, List.length_append, length_delimit]; omega)⟩

private lemma encodeListBound {α : Type} [BitstringEncoding α] (xs : List α) (b : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ b) :
    (bitEncode xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (by simp)
    have hxs := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private lemma encodePairLength {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp

private def certificate (i : Instance) (m : ℕ) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) : Certificate :=
  (m, List.range (m + 1), scheduleRows i σ a)

private lemma certificateBound {i : Instance} {x : Bits} (hx : bitDecode x = some i)
    {σ : Fin i.2.1.length → Fin i.1.length → ℕ} {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (hc : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.1.length * i.1.length) :
    (bitEncode (certificate i x.length σ a)).length ≤ 64 * (x.length + 1) ^ 5 := by
  obtain ⟨hs, hj, _⟩ := decodedBounds hx
  let L := x.length + 1
  let B := L ^ 3
  have hL : 1 ≤ L := by simp [L]
  have hnm : i.2.1.length * i.1.length ≤ L ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul (by omega : i.2.1.length ≤ L) (by omega : i.1.length ≤ L)
  have hmono : L ^ 2 ≤ B := by
    rw [show B = L ^ 2 * L by simp [B, pow_succ]]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hbits {n : ℕ} (hn : n ≤ B) : (bitEncode n).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have hcharge (j : ℕ) : tardiness i σ j ≤ L ^ 2 := by
    unfold tardiness
    split
    · exact (Nat.sub_le ..).trans ((hc _).trans hnm)
    · exact Nat.zero_le _
  have hp {j : ℕ} (hj : j ≤ L) : prefixTardiness i σ j ≤ B := by
    calc
      prefixTardiness i σ j ≤ ∑ _ ∈ Finset.range j, L ^ 2 :=
        Finset.sum_le_sum fun k _ => hcharge k
      _ = j * L ^ 2 := by simp
      _ ≤ B := by
        rw [show B = L ^ 2 * L by simp [B, pow_succ]]
        exact (Nat.mul_le_mul_right (L ^ 2) hj).trans_eq (Nat.mul_comm _ _)
  have hsizes (j : Fin i.2.1.length) (s : Fin i.1.length) :
      (bitEncode (σ j s, (a j s : ℕ))).length ≤ 3 * B + 1 := by
    have ha' : (a j s : ℕ) ≤ B := by
      have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
      have := (a j s).isLt
      omega
    have ht : σ j s ≤ B := ((Nat.le_succ _).trans
      ((Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)).trans (hc j))).trans
        (hnm.trans hmono)
    rw [encodePairLength]
    have h₁ := hbits ht
    have h₂ := hbits ha'
    omega
  have hrow (j : Fin i.2.1.length) :
      (bitEncode (row (scheduleRows i σ a) j)).length ≤ 8 * B + 4 + L * (6 * B + 3) := by
    have hop := encodeListBound (List.ofFn fun s => (σ j s, (a j s : ℕ))) (3 * B + 1)
      (fun p hp => by obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; exact hsizes j s)
    rw [List.length_ofFn] at hop
    have hop' : (bitEncode (List.ofFn fun s => (σ j s, (a j s : ℕ)))).length ≤
        L * (6 * B + 3) := hop.trans (Nat.mul_le_mul (by omega) (by omega))
    have h₁ := hbits ((hc j).trans (hnm.trans hmono))
    have h₂ := hbits ((hcharge j).trans hmono)
    have hj' := j.isLt
    have h₃ := hbits (hp (j := j) (by omega))
    have h₄ := hbits (hp (j := (j : ℕ) + 1) (by omega))
    simp only [row_schedule, encodePairLength]
    omega
  have hrows := encodeListBound (scheduleRows i σ a) (8 * B + 4 + L * (6 * B + 3))
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      let k : Fin i.2.1.length := ⟨j, by simpa [scheduleRows] using hj⟩
      have e : row (scheduleRows i σ a) k = (scheduleRows i σ a)[j] := by
        simp [row, List.getElem?_eq_getElem hj, k]
      exact e ▸ hrow k)
  rw [show (scheduleRows i σ a).length = i.2.1.length by simp [scheduleRows]] at hrows
  have hr := hrows.trans (Nat.mul_le_mul_right _ (show i.2.1.length ≤ L by omega))
  have hm : x.length ≤ B := by
    calc
      x.length ≤ L := by omega
      _ ≤ L ^ 2 := by simpa [pow_two] using Nat.le_mul_of_pos_right L (by omega : 0 < L)
      _ ≤ B := hmono
  have he := encodeListBound (List.range L) B
    (fun k hk => hbits (by have := List.mem_range.mp hk; omega))
  rw [List.length_range] at he
  have h₀ := hbits hm
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have ht : 2 * B + 2 + 2 * (L * (2 * B + 1)) +
      L * (2 * (8 * B + 4 + L * (6 * B + 3)) + 1) ≤ 64 * (L ^ 2 * B) := by
    have hLB : B ≤ L * B := by simpa using Nat.mul_le_mul_right B hL
    have hLBB : L * B ≤ L ^ 2 * B := by
      simpa [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (L * B) hL
    have hLL : L ^ 2 ≤ L ^ 2 * B := by simpa using Nat.mul_le_mul_left (L ^ 2) hB
    have hL' : L ≤ L ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left L hL
    nlinarith
  calc
    (bitEncode (certificate i x.length σ a)).length ≤
        2 * B + 2 + 2 * (L * (2 * B + 1)) +
          L * (2 * (8 * B + 4 + L * (6 * B + 3)) + 1) := by
      change (bitEncode (x.length, List.range L, scheduleRows i σ a)).length ≤ _
      simp only [encodePairLength]
      omega
    _ ≤ _ := ht.trans_eq (by simp only [B, L]; ring)

end Helpers

open BitstringEncoding in
/-- **MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣT_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopTwoMachinesUnitChainsTotalTardiness_mem_NP :
    mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 5, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec, hx, verify]
  | some i =>
    simp only [mpmOpenShopTwoMachinesUnitChainsTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, a, hs, ht, hc⟩ := compact hf
      obtain ⟨hμ, hd, he⟩ := decodedBounds hx
      let w := certificate i x.length σ a
      refine ⟨bitEncode w, by simpa [w] using certificateBound hx (a := a) hc, ?_⟩
      refine (run_iff hx (bitDecode_bitEncode w)).2 ⟨⟨by simp, ?_⟩,
        hμ, hd, he, valid_complete hw hs ht⟩
      intro j hj
      cases j with
      | zero => exact Or.inl rfl
      | succ j =>
        exact Or.inr ⟨j, List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hj)), rfl⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨m, es, rs⟩ := c
        exact valid_sound ((run_iff hx hw).1 hv).2.2.2.2

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsTotalTardiness
