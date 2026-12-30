/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopThreeMachinesDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Three-machine multipurpose open shop belongs to NP

`mpmOpenShopThreeMachines_mem_NP` uses tables of start times and machine assignments.
A list of indices, checked for coverage by induction, lets the verifier compare
every pair of operations even when two jobs have identical processing times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines

open MPMFlowShopThreeMachines (MPMFlowShopInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le size_le_self)
open DecodedInputTests (Checks mem_NP_of_checks)

section Helpers

private abbrev Bits := List Bool
private abbrev Table := List (List ℕ)
private abbrev Cert := List ℕ × Table × Table
private abbrev Input := MPMFlowShopInstance × Cert

variable {A : Type} [BitstringEncoding A]

private def Covers (l : List ℕ) (t : Table) : Prop :=
  0 ∈ l ∧ ∀ j ∈ l, j + 1 < t.length → j + 1 ∈ l

private def Each (l : List ℕ) (t : Table) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ l, j < t.length → P j

private theorem Covers.each {l : List ℕ} {t : Table} (h : Covers l t) {P : ℕ → Prop} :
    Each l t P ↔ ∀ j : Fin t.length, P j := by
  have incl (j : ℕ) (hj : j < t.length) : j ∈ l := by
    induction j with
    | zero => exact h.1
    | succ j ih => exact h.2 j (ih (by omega)) hj
  exact ⟨fun e j => e j (incl j j.isLt) j.isLt, fun e j _ hj => e ⟨j, hj⟩⟩

private theorem coversTest {l : A → List ℕ} {t : A → Table} (hl : Reads l) (ht : Reads t) :
    Tests (fun a => Covers (l a) (t a)) := by
  have step := (source (α := A × ℕ)).right.add (fixed 1)
  unfold Covers
  refine Tests.both (Checks.mem (fixed 0) hl) (hl.all ?_)
  exact (step.ltLen ht.up).imp (Checks.mem step hl.up)

private theorem eachTest {l : A → List ℕ} {t : A → Table} (hl : Reads l) (ht : Reads t)
    {P : A × ℕ → Prop} (hp : Tests P) :
    Tests (fun a => Each (l a) (t a) (fun j => P (a, j))) :=
  hl.all (R := fun a j => j < (t a).length → P (a, j)) ((source.right.ltLen ht.up).imp hp)

private theorem sameSet {f g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).toFinset = (g a).toFinset) := by
  have h := (hf.all (R := fun a j => j ∈ g a) (Checks.mem source.right hg.up)).both
    (hg.all (R := fun a j => j ∈ f a) (Checks.mem source.right hf.up))
  convert h using 1
  funext a
  apply propext
  rw [le_antisymm_iff]
  simp [Finset.subset_iff]

private def cell (t : Table) (j s : ℕ) := (t.getD j []).getD s 0

private theorem cellAt {t : A → Table} {j s : A → ℕ} (ht : Reads t)
    (hj : Reads j) (hs : Reads s) : Reads (fun a => cell (t a) (j a) (s a)) :=
  (ht.getD hj []).getD hs 0

private def Valid (i : MPMFlowShopInstance) (l : List ℕ) : Prop :=
  FlowShopScheduling.WellFormed i.1 ∧ i.2.length = i.1.1 ∧
    (∀ u ∈ i.2, u ≠ [] ∧ ∀ m ∈ u, m < 3) ∧
    Each l i.2 fun s => Each l i.2 fun t =>
      s < t → (i.2.getD s []).toFinset ≠ (i.2.getD t []).toFinset

private theorem valid_iff {i : MPMFlowShopInstance} {l : List ℕ} (h : Covers l i.2) :
    Valid i l ↔ WellFormed i := by
  simp only [Valid, h.each, WellFormed, MPMFlowShopThreeMachines.MPMWellFormed,
    List.Nodup, List.pairwise_iff_getElem, List.length_map, List.getElem_map]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  simp [Fin.forall_iff, List.getD]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

private theorem checkValid : Tests (fun a : Input => Valid a.1 a.2.1) := by
  have i := (source (α := Input)).left
  have l := (source (α := Input)).right.left
  have r := i.left.left
  have u := i.right
  have hw : Tests (fun a : Input => FlowShopScheduling.WellFormed a.1.1) := by
    unfold FlowShopScheduling.WellFormed
    refine ((fixed 0).lt r).both ((i.left.right.left.all ?_).both ((fixed 0).lt i.left.right.right))
    exact source.right.lenEq r.up
  have hn : Tests (fun a : Input × List ℕ => a.2 ≠ []) := by
    simpa only [List.length_pos_iff] using (fixed 0).ltLen (source (α := Input × List ℕ)).right
  have p := (source (α := (Input × ℕ) × ℕ)).left.right
  have q := (source (α := (Input × ℕ) × ℕ)).right
  have sets : Reads (fun a : (Input × ℕ) × ℕ => a.1.1.1.2) := u.up.up
  have hd := (p.lt q).imp (sameSet (sets.getD p []) (sets.getD q [])).neg
  unfold Valid
  refine hw.both ((u.lenEq r).both ((u.all ?_).both (eachTest l u (eachTest l.up u.up hd))))
  exact hn.both (source.right.all (source.right.lt (fixed 3)))

private def Fits (a : Input) (j s : ℕ) : Prop :=
  cell a.2.2.2 j s ∈ a.1.2.getD s [] ∧
    cell a.2.2.1 j s + cell a.1.1.2.1 j s ≤ a.1.1.2.2

private def Apart (a : Input) (j s k t : ℕ) : Prop :=
  ¬ (j = k ∧ s = t) → (j = k ∨ cell a.2.2.2 j s = cell a.2.2.2 k t) →
    cell a.1.1.2.1 j s = 0 ∨ cell a.1.1.2.1 k t = 0 ∨
    cell a.2.2.1 j s + cell a.1.1.2.1 j s ≤ cell a.2.2.1 k t ∨
    cell a.2.2.1 k t + cell a.1.1.2.1 k t ≤ cell a.2.2.1 j s

private def Accept (a : Input) : Prop :=
  Covers a.2.1 a.1.1.2.1 ∧ Covers a.2.1 a.1.2 ∧ Valid a.1 a.2.1 ∧
    Each a.2.1 a.1.1.2.1 fun j => Each a.2.1 a.1.2 fun s =>
      Fits a j s ∧ Each a.2.1 a.1.1.2.1 fun k => Each a.2.1 a.1.2 fun t =>
        Apart a j s k t

private theorem checkAccept : Tests Accept := by
  have x := source (α := Input)
  have l := x.right.left
  have jobs := x.left.left.right.left
  have stages := x.left.right
  have y := source (α := (Input × ℕ) × ℕ)
  have fits := Checks.mem (cellAt y.left.left.right.right.right y.left.right y.right)
    (stages.up.up.getD y.right [])
  have deadline := ((cellAt y.left.left.right.right.left y.left.right y.right).add
    (cellAt jobs.up.up y.left.right y.right)).le y.left.left.left.left.right.right
  have z := source (α := (((Input × ℕ) × ℕ) × ℕ) × ℕ)
  have j := z.left.left.left.right
  have s := z.left.left.right
  have k := z.left.right
  have t := z.right
  have a := z.left.left.left.left
  have m := a.right.right.right
  have p := a.left.left.right.left
  have b := a.right.right.left
  have diff := ((j.eq k).both (s.eq t)).neg
  have conflict := Checks.or (j.eq k) ((cellAt m j s).eq (cellAt m k t))
  have sep := Checks.or ((cellAt p j s).eq (fixed 0)) (Checks.or ((cellAt p k t).eq (fixed 0))
    (Checks.or (((cellAt b j s).add (cellAt p j s)).le (cellAt b k t))
      (((cellAt b k t).add (cellAt p k t)).le (cellAt b j s))))
  have pair := diff.imp (conflict.imp sep)
  have rest := eachTest l.up.up jobs.up.up (eachTest l.up.up.up stages.up.up.up pair)
  exact (coversTest l jobs).both ((coversTest l stages).both (checkValid.both
    (eachTest l jobs (eachTest l.up stages.up ((Tests.both fits deadline).both rest)))))

private theorem disjoint_iff (a p b q : ℕ) :
    Disjoint (Finset.Ico a (a + p)) (Finset.Ico b (b + q)) ↔
      p = 0 ∨ q = 0 ∨ a + p ≤ b ∨ b + q ≤ a := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or] at hc
    have hx : max a b ∉ Finset.Ico b (b + q) :=
      Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_max_left _ _, by omega⟩)
    exact hx (Finset.mem_Ico.mpr ⟨le_max_right _ _, by omega⟩)
  · intro h
    rw [Finset.disjoint_left]
    intro n hn hn'
    rw [Finset.mem_Ico] at hn hn'
    omega

private theorem finish_iff {n r : ℕ} (p σ : Fin n → Fin r → ℕ) (j : Fin n) (d : ℕ) :
    completionTime p σ j ≤ d ↔ ∀ s, σ j s + p j s ≤ d := by
  simp [completionTime, Finset.sup_le_iff]

private theorem cell_fin (t : Table) (j : Fin t.length) (s : ℕ) :
    cell t j s = (t.get j).getD s 0 := by
  rw [cell, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]

private def tableOf {n r : ℕ} (f : Fin n → Fin r → ℕ) : Table :=
  List.ofFn fun j => List.ofFn fun s => f j s

private theorem cell_tableOf {n r : ℕ} (f : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    cell (tableOf f) j s = f j s := by
  simp [cell, tableOf]

private theorem covers_range {t : Table} {N : ℕ} (h : t.length ≤ N) :
    Covers (List.range (N + 1)) t :=
  ⟨List.mem_range.mpr (by omega), fun _ _ hj => List.mem_range.mpr (by omega)⟩

private theorem sound {a : Input} (h : Accept a) :
    WellFormed a.1 ∧ MPMOpenShopThreeMachinesFeasible a.1 := by
  obtain ⟨i, l, st, mt⟩ := a
  obtain ⟨cj, cs, hv, he⟩ := h
  have hw := (valid_iff cs).mp hv
  have he' := fun j s => (cs.each.mp (cj.each.mp he j)) s
  have hm (j : Fin i.1.2.1.length) (s : Fin i.2.length) : cell mt j s < 3 := by
    have hf := (he' j s).1.1
    rw [List.getD_eq_getElem _ _ s.isLt] at hf
    exact (hw.2.2.1 _ (List.getElem_mem s.isLt)).2 _ hf
  refine ⟨hw, fun j s => cell st j s, fun j s => ⟨cell mt j s, hm j s⟩,
    ⟨fun j s => ?_, fun j s s' hne => ?_, fun j s k t hne hjk => ?_⟩,
    fun j => (finish_iff _ _ _ _).mpr fun s => ?_⟩
  · simpa [List.getD_eq_getElem _ _ s.isLt] using (he' j s).1.1
  · rw [disjoint_iff]
    have hp := cj.each.mp (he' j s).2 j
    have hq := cs.each.mp hp s' (fun h => hne (Fin.ext h.2)) (Or.inl rfl)
    simpa [cell_fin] using hq
  · rw [disjoint_iff]
    have hne' : ¬ ((j : ℕ) = k ∧ (s : ℕ) = t) := fun h => hne (by rw [Fin.ext h.1, Fin.ext h.2])
    have hp := cj.each.mp (he' j s).2 k
    have hq := cs.each.mp hp t hne' (Or.inr (congrArg Fin.val hjk))
    simpa [cell_fin] using hq
  · simpa [cell_fin] using (he' j s).1.2

private theorem complete {i : MPMFlowShopInstance} (hw : WellFormed i)
    {σ : Fin i.1.2.1.length → Fin i.2.length → ℕ}
    {a : Fin i.1.2.1.length → Fin i.2.length → Fin 3}
    (hs : IsMPMOpenShopSchedule 3 i.2 (fun j s => (i.1.2.1.get j).getD s 0) σ a)
    (hk : ∀ j, completionTime (fun j s => (i.1.2.1.get j).getD s 0) σ j ≤ i.1.2.2) :
    Accept (i, List.range (i.1.2.1.length + i.2.length + 1), tableOf σ,
      tableOf fun j s => (a j s : ℕ)) := by
  have cj : Covers (List.range (i.1.2.1.length + i.2.length + 1)) i.1.2.1 :=
    covers_range (by omega)
  have cs : Covers (List.range (i.1.2.1.length + i.2.length + 1)) i.2 :=
    covers_range (by omega)
  obtain ⟨hμ, hjob, hmach⟩ := hs
  refine ⟨cj, cs, (valid_iff cs).mpr hw, cj.each.mpr fun j => cs.each.mpr fun s =>
    ⟨⟨?_, ?_⟩, cj.each.mpr fun k => cs.each.mpr fun t => fun hne hor => ?_⟩⟩
  · simpa [cell_tableOf, List.getD_eq_getElem _ _ s.isLt] using hμ j s
  · simpa [cell_tableOf, cell_fin] using (finish_iff _ _ _ _).mp (hk j) s
  · rcases hor with h | h
    · obtain rfl : j = k := Fin.ext h
      have hd := (disjoint_iff _ _ _ _).mp (hjob j s t fun e => hne ⟨rfl, congrArg Fin.val e⟩)
      simpa [cell_tableOf, cell_fin] using hd
    · have hne' : (j, s) ≠ (k, t) := fun e =>
        hne ⟨congrArg (fun x => (x.1 : ℕ)) e, congrArg (fun x => (x.2 : ℕ)) e⟩
      have hd := (disjoint_iff _ _ _ _).mp
        (hmach j s k t hne' (Fin.ext (by simpa [cell_tableOf] using h)))
      simpa [cell_tableOf, cell_fin] using hd

private theorem size_decodeNat_le (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem input_bounds {x : Bits} {i : MPMFlowShopInstance} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ i.2.length ≤ x.length ∧ i.1.2.2.size ≤ x.length := by
  obtain ⟨⟨r, J, K⟩, μ⟩ := i
  obtain ⟨Ip, Mp, rfl, hI, hM⟩ := decoded_pair_parts hx
  obtain ⟨rp, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hI
  obtain ⟨Jp, Kp, rfl, hJ, hK⟩ := decoded_pair_parts hr₁
  have h₂ := decoded_list_length_le hJ
  have h₃ := decoded_list_length_le hM
  have h₄ := size_decodeNat_le Kp
  rw [show decodeNat Kp = K from Option.some.inj hK] at h₄
  simp only [List.length_append, length_delimit]
  omega

private theorem table_length_le {n r : ℕ} (f : Fin n → Fin r → ℕ) (L c : ℕ) (hn : n ≤ L)
    (hr : r ≤ L) (hc : ∀ j s, (f j s).size ≤ c) :
    (bitEncode (tableOf f)).length ≤ L * (2 * (L * (2 * c + 1)) + 1) := by
  have hrow : ∀ row ∈ tableOf f, (bitEncode row).length ≤ L * (2 * c + 1) := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_nat_encode_length_le _ c fun p hp => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
      exact hc j s
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul hr le_rfl
  refine (length_bitEncode_list_le hrow).trans ?_
  rw [tableOf, List.length_ofFn]
  exact Nat.mul_le_mul hn le_rfl

private theorem cert_length_le {x : Bits} {i : MPMFlowShopInstance} (hx : bitDecode x = some i)
    (σ : Fin i.1.2.1.length → Fin i.2.length → ℕ)
    (a : Fin i.1.2.1.length → Fin i.2.length → Fin 3) (hk : ∀ j s, σ j s ≤ i.1.2.2) :
    (bitEncode ((List.range (i.1.2.1.length + i.2.length + 1), tableOf σ,
      tableOf fun j s => (a j s : ℕ)) : Cert)).length ≤ 60 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hr, hK⟩ := input_bounds hx
  have h₁ := table_length_le σ (x.length + 1) (x.length + 1) (by omega) (by omega)
    fun j s => (Nat.size_le_size (hk j s)).trans (by omega)
  have h₂ := table_length_le (fun j s => (a j s : ℕ)) (x.length + 1) 2 (by omega) (by omega)
    fun j s => (size_le_self _).trans (Nat.le_of_lt_succ (a j s).isLt)
  have h₃ := bounded_nat_list_encode_length_le (List.range (i.1.2.1.length + i.2.length + 1))
    (2 * (x.length + 1)) (by rw [List.length_range]; omega)
    (fun _ hk' => (List.mem_range.mp hk').trans_le (by omega))
  simp only [length_bitEncode_prod]
  have h₄ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₅ : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  have h₆ : 1 ≤ x.length + 1 := by omega
  nlinarith

end Helpers

/-- **MPM OPEN SHOP WITH THREE MACHINES (OMPM3||C_max) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopThreeMachines_mem_NP :
    mpmOpenShopThreeMachinesDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_list hl
  have hi : PolyDecodable MPMFlowShopInstance :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod ht hn)) ht
  have hc : PolyDecodable Cert := polyDecodable_prod hl (polyDecodable_prod ht ht)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MPMOpenShopThreeMachinesFeasible i)
    (check := fun i c => Accept (i, c)) hi hc (Polynomial.C 60 * (Polynomial.X + 1) ^ 3)
    (fun x => ?_) checkAccept (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := MPMFlowShopInstance) x <;> simp [mpmOpenShopThreeMachinesDec, hx]
  · rintro x i hx ⟨hw, σ, a, hs, hk⟩
    refine ⟨(List.range (i.1.2.1.length + i.2.length + 1), tableOf σ,
      tableOf fun j s => (a j s : ℕ)), complete hw hs hk, ?_⟩
    have hb := cert_length_le hx σ a fun j s =>
      le_trans (Nat.le_add_right _ _) ((finish_iff _ _ _ _).mp (hk j) s)
    simpa using hb

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines
