/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.Linarith

/-!
# The two-machine multipurpose open shop with a lateness bound is in NP

`multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP` proves membership in NP. The certificate
is a table recording, for every operation, its machine, start time and finish time, together with
the sums `C + y⁻` and `d + y⁺` that the lateness check compares. A list of indices lets the
verifier traverse the table and compare operations without enumerating the values of binary time
bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolyTimeKit
open Decoded (Readable)

private abbrev Bits := List Bool

private abbrev NatRows := List (List ℕ)
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev EntryRows := List (List Entry)
private abbrev Cert := List ℕ × EntryRows
private abbrev Inst := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance

private def cell (t : EntryRows) (j s : ℕ) : Entry :=
  ((t.getD j []).getD s (0, 0, 0, 0, 0))

private def duration (p : NatRows) (j s : ℕ) := (p.getD j []).getD s 0

private def Covers (u : List ℕ) (n : ℕ) : Prop :=
  0 ∈ u ∧ ∀ j ∈ u, j < n → ∃ k ∈ u, j + 1 = k

private def Each (u : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ u, j < n → P j

private def Different (μ : NatRows) (s r : ℕ) : Prop :=
  (∀ k ∈ μ.getD s [], k ∈ μ.getD r []) →
    (∀ k ∈ μ.getD r [], k ∈ μ.getD s []) → s = r

private def Shape (μ p : NatRows) (dues u : List ℕ) : Prop :=
  0 < μ.length ∧
  (∀ row ∈ μ, 0 < row.length ∧ ∀ k ∈ row, k < 2) ∧
  0 < p.length ∧
  (∀ row ∈ p, row.length = μ.length) ∧
  dues.length = p.length ∧
  Each u μ.length fun s => Each u μ.length fun r => Different μ s r

private def Fits (μ p : NatRows) (dues : List ℕ) (yp yn : ℕ) (t : EntryRows) (j s : ℕ) : Prop :=
  let z := cell t j s
  z.1 ∈ μ.getD s [] ∧ z.2.1 + duration p j s = z.2.2.1 ∧ z.2.2.1 + yn = z.2.2.2.1 ∧
    dues.getD j 0 + yp = z.2.2.2.2 ∧ z.2.2.2.1 ≤ z.2.2.2.2

private def Compatible (t : EntryRows) (j s k r : ℕ) : Prop :=
  let z := cell t j s
  let w := cell t k r
  z.2.1 < z.2.2.1 → w.2.1 < w.2.2.1 → z.2.1 < w.2.2.1 → w.2.1 < z.2.2.1 →
    (j = k → s = r) ∧ (z.1 = w.1 → j = k ∧ s = r)

private def Accept (i : Inst) (c : Cert) : Prop :=
  Covers c.1 i.1.length ∧ Covers c.1 i.2.1.length ∧
  Shape i.1 i.2.1 i.2.2.1 c.1 ∧
  Each c.1 i.2.1.length fun j => Each c.1 i.1.length fun s =>
    Fits i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 c.2 j s ∧
    Each c.1 i.2.1.length fun k => Each c.1 i.1.length fun r =>
      Compatible c.2 j s k r

section

open DecodedInputTests

variable {E A : Type} [BitstringEncoding E] [BitstringEncoding A]
variable {a b : E → ℕ} {l : E → List A}
variable {u : E → List ℕ} {μ p : E → List (List ℕ)} {t : E → List (List (ℕ × ℕ × ℕ × ℕ × ℕ))}

private theorem last : Reads (fun e : E × ℕ => e.2) := Reads.self.snd

private theorem subsetTest {v : E → List ℕ} (hu : Reads u) (hv : Reads v) :
    Checks (fun e => ∀ k ∈ u e, k ∈ v e) :=
  Checks.all hu (Checks.mem last hv.lift)

private theorem coversTest (hu : Reads u) (hl : Reads l) :
    Checks (fun e => Covers (u e) (l e).length) := by
  unfold Covers
  refine (Checks.mem (Reads.const 0) hu).and (Checks.all hu ?_)
  exact (Checks.lt last (Readable.len hl.lift)).imp
    (Checks.any hu.lift (Checks.eq (Readable.add last.lift (Reads.const 1)) last))

private theorem eachTest (hu : Reads u) (hl : Reads l) {R : E → ℕ → Prop}
    (hr : Checks (fun e : E × ℕ => R e.1 e.2)) :
    Checks (fun e => Each (u e) (l e).length (R e)) :=
  Checks.all hu ((Checks.lt last (Readable.len hl.lift)).imp hr)

private theorem shapeTest {dl : E → List ℕ} (hm : Reads μ) (hp : Reads p) (hd : Reads dl)
    (hu : Reads u) : Checks (fun e => Shape (μ e) (p e) (dl e) (u e)) := by
  have row := (Reads.self (α := E × List ℕ)).snd
  unfold Shape
  refine (Checks.lt (Reads.const 0) (Readable.len hm)).and <| (Checks.all hm ?_).and <|
    (Checks.lt (Reads.const 0) (Readable.len hp)).and <|
    (Checks.all hp (Checks.lengthEq row (Readable.len hm.lift))).and <|
    (Checks.lengthEq hd (Readable.len hp)).and ?_
  · exact (Checks.lt (Reads.const 0) (Readable.len row)).and
      (Checks.all row (Checks.lt last (Reads.const 2)))
  · apply eachTest hu hm
    apply eachTest hu.lift hm.lift
    have s := last (E := E)
    have r := last (E := E × ℕ)
    have left := Readable.get hm.lift.lift (s.lift (γ := ℕ)) []
    have right := Readable.get hm.lift.lift r []
    exact (subsetTest left right).imp ((subsetTest right left).imp (Checks.eq s.lift r))

private theorem entryRead (ht : Reads t) (ha : Reads a) (hb : Reads b) :
    Reads (fun e => cell (t e) (a e) (b e)) :=
  (Readable.get ht ha []).get hb (0, 0, 0, 0, 0)

private theorem fitsTest {dl : E → List ℕ} {yp yn : E → ℕ} (hm : Reads μ) (hp : Reads p)
    (hd : Reads dl) (hyp : Reads yp) (hyn : Reads yn) (ht : Reads t) (ha : Reads a)
    (hb : Reads b) :
    Checks (fun e => Fits (μ e) (p e) (dl e) (yp e) (yn e) (t e) (a e) (b e)) := by
  have z := entryRead ht ha hb
  have dur := (Readable.get hp ha []).get hb 0
  exact (Checks.mem z.fst (Readable.get hm hb [])).and <|
    (Checks.eq (Readable.add z.snd.fst dur) z.snd.snd.fst).and <|
    (Checks.eq (Readable.add z.snd.snd.fst hyn) z.snd.snd.snd.fst).and <|
    (Checks.eq (Readable.add (Readable.get hd ha 0) hyp) z.snd.snd.snd.snd).and <|
    Decoded.Test.le z.snd.snd.snd.fst z.snd.snd.snd.snd

private theorem compatibleTest {k r : E → ℕ} (ht : Reads t) (ha : Reads a) (hb : Reads b)
    (hk : Reads k) (hr : Reads r) :
    Checks (fun e => Compatible (t e) (a e) (b e) (k e) (r e)) := by
  have z := entryRead ht ha hb
  have w := entryRead ht hk hr
  exact (Checks.lt z.snd.fst z.snd.snd.fst).imp <| (Checks.lt w.snd.fst w.snd.snd.fst).imp <|
    (Checks.lt z.snd.fst w.snd.snd.fst).imp <| (Checks.lt w.snd.fst z.snd.snd.fst).imp <|
    ((Checks.eq ha hk).imp (Checks.eq hb hr)).and
      ((Checks.eq z.fst w.fst).imp ((Checks.eq ha hk).and (Checks.eq hb hr)))

private theorem testAccept : Checks (fun q : Inst × Cert => Accept q.1 q.2) := by
  have q := Reads.self (α := Inst × Cert)
  have m := q.fst.fst
  have jobs := q.fst.snd.fst
  have dues := q.fst.snd.snd.fst
  have yp := q.fst.snd.snd.snd.fst
  have yn := q.fst.snd.snd.snd.snd
  have idx := q.snd.fst
  have tab := q.snd.snd
  unfold Accept
  refine (coversTest idx m).and <| (coversTest idx jobs).and <| (shapeTest m jobs dues idx).and ?_
  apply eachTest idx jobs
  apply eachTest idx.lift m.lift
  refine Checks.and (fitsTest m.lift.lift jobs.lift.lift dues.lift.lift yp.lift.lift yn.lift.lift
    tab.lift.lift last.lift last) ?_
  apply eachTest idx.lift.lift jobs.lift.lift
  apply eachTest idx.lift.lift.lift m.lift.lift.lift
  exact compatibleTest tab.lift.lift.lift.lift last.lift.lift.lift last.lift.lift last.lift last

end

private theorem covers_range (n m : ℕ) (h : n ≤ m) : Covers (List.range (m + 1)) n := by
  refine ⟨List.mem_range.mpr (by omega), fun j _ hj => ⟨j + 1, List.mem_range.mpr ?_, rfl⟩⟩
  omega

private theorem each_iff {u : List ℕ} {n : ℕ} (h : Covers u n) {R : ℕ → Prop} :
    Each u n R ↔ ∀ j : Fin n, R j := by
  have mem (j : ℕ) (hj : j ≤ n) : j ∈ u := by
    induction j with
    | zero => exact h.1
    | succ j ih =>
      obtain ⟨k, hk, he⟩ := h.2 j (ih (by omega)) (by omega)
      exact he.symm ▸ hk
  exact ⟨fun f j => f j (mem j j.isLt.le) j.isLt, fun f j _ hj => f ⟨j, hj⟩⟩

private theorem get_fin {X : Type} (xs : List X) (j : Fin xs.length) (v : X) :
    xs.getD j.val v = xs.get j := by
  simp [List.getD, j.isLt]

private theorem different_iff (μ : NatRows) (s r : Fin μ.length) :
    Different μ s r ↔ ((μ.get s).toFinset = (μ.get r).toFinset → s = r) := by
  rw [Different, get_fin, get_fin]
  constructor
  · intro h he
    apply Fin.ext
    exact h (fun k hk => List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
      (fun k hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk))
  · intro h hsr hrs
    apply congrArg Fin.val
    apply h
    ext k
    simp only [List.mem_toFinset]
    exact ⟨hsr k, hrs k⟩

private theorem shape_iff (i : Inst) {u : List ℕ} (hu : Covers u i.1.length) :
    Shape i.1 i.2.1 i.2.2.1 u ↔ WellFormed i := by
  have nd (μ : NatRows) : (μ.map List.toFinset).Nodup ↔
      ∀ s r : Fin μ.length, (μ.get s).toFinset = (μ.get r).toFinset → s = r := by
    rw [List.nodup_iff_injective_get]
    simp [Function.Injective, Fin.forall_iff]
  simp only [Shape, each_iff hu, different_iff, WellFormed, StagesWellFormed, nd,
    List.length_pos_iff, forall_and]
  tauto

private theorem overlap {a b c d : ℕ} :
    ¬Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔ a < b ∧ c < d ∧ a < d ∧ c < b := by
  rw [Finset.not_disjoint_iff]
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨_, _⟩, _, _⟩
    omega
  · intro h
    exact ⟨max a c, by omega⟩

private def Checks (i : Inst) (t : EntryRows) : Prop :=
  ∀ (j : Job i) (s : Stage i), Fits i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 t j s ∧
    ∀ (k : Job i) (r : Stage i), Compatible t j s k r

private theorem accept_iff (i : Inst) (c : Cert) (hs : Covers c.1 i.1.length)
    (hj : Covers c.1 i.2.1.length) :
    Accept i c ↔ WellFormed i ∧ Checks i c.2 := by
  simp only [Accept, hs, hj, true_and, shape_iff i hs, each_iff hs, each_iff hj, Checks]

private theorem fits_iff (i : Inst) (t : EntryRows) (j : Job i) (s : Stage i) :
    Fits i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 t j s ↔
      (cell t j s).1 ∈ i.1.get s ∧
      (cell t j s).2.1 + processingTime i j s = (cell t j s).2.2.1 ∧
      (cell t j s).2.2.1 + i.2.2.2.2 = (cell t j s).2.2.2.1 ∧
      i.2.2.1.getD j 0 + i.2.2.2.1 = (cell t j s).2.2.2.2 ∧
      (cell t j s).2.2.2.1 ≤ (cell t j s).2.2.2.2 := by
  simp only [Fits, duration, processingTime, get_fin]

private theorem sound (i : Inst) (c : Cert) (h : Accept i c) :
    WellFormed i ∧ MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible i := by
  obtain ⟨hw, hc⟩ := (accept_iff i c h.1 h.2.1).mp h
  have fit (j : Job i) (s : Stage i) := (fits_iff i c.2 j s).mp (hc j s).1
  let σ (j : Job i) (s : Stage i) := (cell c.2 j s).2.1
  let a (j : Job i) (s : Stage i) : Fin 2 :=
    ⟨(cell c.2 j s).1, hw.1.2.1 _ (List.get_mem _ _) _ (fit j s).1⟩
  have clash (j k : Job i) (s r : Stage i)
      (hov : ¬Disjoint (Finset.Ico (σ j s) (σ j s + processingTime i j s))
        (Finset.Ico (σ k r) (σ k r + processingTime i k r))) :
      (j = k → s = r) ∧ (a j s = a k r → (j, s) = (k, r)) := by
    unfold σ at hov
    rw [(fit j s).2.1, (fit k r).2.1, overlap] at hov
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hov
    obtain ⟨hj, hm⟩ := (hc j s).2 k r h₁ h₂ h₃ h₄
    exact ⟨fun he => Fin.ext (hj (congrArg Fin.val he)), fun he =>
      Prod.ext (Fin.ext (hm (congrArg Fin.val he)).1) (Fin.ext (hm (congrArg Fin.val he)).2)⟩
  refine ⟨hw, σ, a, ⟨fun j s => (fit j s).1, ?_, ?_⟩, ?_⟩
  · intro j s r hsr
    by_contra hov
    exact hsr ((clash j j s r hov).1 rfl)
  · intro j s k r hne he
    by_contra hov
    exact hne ((clash j k s r hov).2 he)
  · intro j
    have hne : (Finset.univ : Finset (Stage i)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_iff.mpr hw.1.1⟩⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup _ hne (fun s => σ j s + processingTime i j s)
    have hC : completionTime (processingTime i) σ j = σ j s + processingTime i j s := hs
    have key : σ j s + processingTime i j s + i.2.2.2.2 ≤ i.2.2.1.getD j 0 + i.2.2.2.1 := by
      obtain ⟨-, h₁, h₂, h₃, h₄⟩ := fit j s
      change (cell c.2 j s).2.1 + processingTime i j s + i.2.2.2.2 ≤ _
      omega
    rw [hC]
    exact key

private def scheduleTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) : EntryRows :=
  List.ofFn fun j => List.ofFn fun s =>
    ((a j s).val, σ j s, σ j s + processingTime i j s,
      σ j s + processingTime i j s + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1)

private theorem readTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) (j : Job i) (s : Stage i) :
    cell (scheduleTable i σ a) j s = ((a j s).val, σ j s, σ j s + processingTime i j s,
      σ j s + processingTime i j s + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1) := by
  simp [cell, scheduleTable, List.getD, j.isLt, s.isLt]

private theorem checksTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) (h : IsMPMOpenShopSchedule 2 i.1 (processingTime i) σ a)
    (hk : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    Checks i (scheduleTable i σ a) := by
  intro j s
  constructor
  · rw [fits_iff, readTable]
    exact ⟨h.1 j s, rfl, rfl, rfl, (Nat.add_le_add_right (Finset.le_sup
      (f := fun r => σ j r + processingTime i j r) (Finset.mem_univ s)) _).trans (hk j)⟩
  · intro k r
    simp only [Compatible, readTable]
    intro h₁ h₂ h₃ h₄
    have hov := overlap.mpr ⟨h₁, h₂, h₃, h₄⟩
    constructor
    · intro he
      obtain rfl := Fin.ext he
      by_contra hn
      exact hov (h.2.1 j s r (fun he => hn (congrArg Fin.val he)))
    · intro he
      have heq : (j, s) = (k, r) := by
        by_contra hn
        exact hov (h.2.2 j s k r hn (Fin.ext he))
      exact ⟨congrArg Fin.val (Prod.mk.inj heq).1, congrArg Fin.val (Prod.mk.inj heq).2⟩

private theorem length_ofFn_le {A : Type} [BitstringEncoding A] {n L : ℕ} (f : Fin n → A)
    (h : ∀ j, (bitEncode (f j)).length ≤ L) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * L + 1) := by
  have hb := length_bitEncode_list_le (l := List.ofFn f) (m := L) (fun v hv => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact h j)
  simpa only [List.length_ofFn] using hb

private theorem getD_size_le (l : List ℕ) (j : ℕ) :
    (l.getD j 0).size ≤ (bitEncode l).length := by
  rcases lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj, ← BinaryNatEncoding.length_bitEncode]
    have := length_bitEncode_le_of_mem (List.getElem_mem hj)
    omega
  · rw [List.getD_eq_default _ _ hj]
    simp

private theorem length_cert_le {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin 2)
    (hk : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    (bitEncode ((List.range (i.1.length + i.2.1.length + 1), scheduleTable i σ a) :
      Cert)).length ≤ 200 * (x.length + 1) ^ 3 := by
  obtain ⟨μ, jobs, dues, yp, yn⟩ := i
  obtain ⟨Up, r₁, rfl, hU, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Jp, r₂, rfl, hJ, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Dp, Yp, rfl, hD, hY⟩ := decoded_pair_parts hr₂
  obtain ⟨Pp, Np, rfl, hP, hNn⟩ := decoded_pair_parts hY
  have hμ := decoded_list_length_le hU
  have hjobs := decoded_list_length_le hJ
  have hds := decoded_list_nat_encode_length_le hD
  have hyp := length_normalizeNat_le Pp
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, Option.some.inj hP] at hyp
  dsimp only at σ a hk hμ hjobs ⊢
  set N := (delimit Up ++ (delimit Jp ++ (delimit Dp ++ (delimit Pp ++ Np)))).length with hN
  have hlen : N = 2 * Up.length + 1 + (2 * Jp.length + 1 +
      (2 * Dp.length + 1 + (2 * Pp.length + 1 + Np.length))) := by
    simp only [hN, List.length_append, length_delimit]
  have hr : μ.length ≤ N := by omega
  have hn : jobs.length ≤ N := by omega
  have hdN : (bitEncode dues).length ≤ 3 * N := by omega
  have hypN : yp.size ≤ 3 * N := by omega
  have hidx := bounded_nat_list_encode_length_le (List.range (μ.length + jobs.length + 1))
    (μ.length + jobs.length + 1) List.length_range.le (fun _ hv => List.mem_range.mp hv)
  have htab := length_ofFn_le (L := μ.length * (2 * (25 * N + 25) + 1))
    (fun j : Fin jobs.length => List.ofFn fun s : Fin μ.length =>
        ((a j s).val, σ j s, σ j s + processingTime (μ, jobs, dues, yp, yn) j s,
          σ j s + processingTime (μ, jobs, dues, yp, yn) j s + yn, dues.getD j 0 + yp))
    (fun j => by
    refine length_ofFn_le (L := 25 * N + 25) _ (fun s => ?_)
    have hc : σ j s + processingTime (μ, jobs, dues, yp, yn) j s + yn ≤ dues.getD j 0 + yp :=
      (Nat.add_le_add_right (Finset.le_sup
        (f := fun r => σ j r + processingTime (μ, jobs, dues, yp, yn) j r)
        (Finset.mem_univ s)) _).trans (hk j)
    have hd1 : dues.getD j 0 < 2 ^ (3 * N) := Nat.size_le.mp ((getD_size_le dues j).trans hdN)
    have hy1 : yp < 2 ^ (3 * N) := Nat.size_le.mp hypN
    have hD : (dues.getD j 0 + yp).size ≤ 3 * N + 1 :=
      Nat.size_le.mpr (by rw [pow_succ]; omega)
    have h₁ : (a j s).val.size ≤ 1 := Nat.size_le.mpr (a j s).isLt
    have h₂ : (σ j s).size ≤ 3 * N + 1 := (Nat.size_le_size (by omega)).trans hD
    have h₃ : (σ j s + processingTime (μ, jobs, dues, yp, yn) j s).size ≤ 3 * N + 1 :=
      (Nat.size_le_size (by omega)).trans hD
    have h₄ := (Nat.size_le_size hc).trans hD
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega)
  change (delimit (bitEncode (List.range (μ.length + jobs.length + 1))) ++
    bitEncode (scheduleTable (μ, jobs, dues, yp, yn) σ a)).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : (μ.length + jobs.length + 1) * (2 * (μ.length + jobs.length + 1) + 1) ≤
      (2 * N + 1) * (4 * N + 3) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : μ.length * (2 * (25 * N + 25) + 1) ≤ N * (50 * N + 51) :=
    Nat.mul_le_mul hr (by omega)
  have h₃ : jobs.length * (2 * (μ.length * (2 * (25 * N + 25) + 1)) + 1) ≤
      N * (2 * (N * (50 * N + 51)) + 1) :=
    Nat.mul_le_mul hn (by omega)
  have htab' : (bitEncode (scheduleTable (μ, jobs, dues, yp, yn) σ a)).length ≤
      N * (2 * (N * (50 * N + 51)) + 1) := htab.trans h₃
  nlinarith

end Helpers

/-- **`OMPM2||L_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP
    := by
  have hinst : PolyDecodable Inst := by
    unfold Inst MultipurposeOpenShopTwoMachinesMaximumLatenessInstance
    repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  have hcert : PolyDecodable Cert := by
    unfold Cert EntryRows Entry
    repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  refine DecodedInputTests.mem_NP_of_checks (check := Accept)
    (good := fun i => WellFormed i ∧ MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible i)
    hinst hcert (Polynomial.C 200 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    testAccept sound (fun x i hx hg => ?_)
  · cases hx : BitstringEncoding.bitDecode (α := Inst) x <;>
      simp [multipurposeOpenShopTwoMachinesMaximumLatenessDec, hx]
  · obtain ⟨hw, σ, a, hs, hk⟩ := hg
    let c : Cert := (List.range (i.1.length + i.2.1.length + 1), scheduleTable i σ a)
    refine ⟨c, ?_, by simpa using length_cert_le hx σ a hk⟩
    rw [accept_iff i c (covers_range _ _ (by omega)) (covers_range _ _ (by omega))]
    exact ⟨hw, checksTable i σ a hs hk⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness
