/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSumsDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Numerical matching with target sums

The theorem `numericalMatchingWithTargetSums_npComplete` proves NP-completeness for binary
inputs. A certificate lists two permutations. The verifier checks that the items they assign
to each target have the required sum.

For NP-hardness, the reduction passes from SAT through 3-colorability and three-dimensional
matching. Each triple contributes three targets. Matching them uses either three vertex tokens
or three dummy tokens. Each vertex has exactly one vertex token, so the selected triples cover
every vertex exactly once.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SP17], p. 224.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums

open Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

private theorem polyGetD {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 d) := by
  refine ⟨fun s => if frameLt (afterFrame s) (firstFrame s) then
    frameAt (afterFrame s) (firstFrame s) else bitEncode d,
    polyIte (polyFrameLt polyAfterFrame polyFirstFrame)
      (polyFrameAt polyAfterFrame polyFirstFrame)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _), ?_⟩
  rintro ⟨l, k⟩
  have hl := bitDecode_bitEncode l
  have hb : undelimitBlocks (bitEncode l) = some (l.map bitEncode) := by
    rw [PolyRaw.encode_list, undelimitBlocks_flatten_delimit]
  rw [PolyRaw.encode_pair]
  simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hl]
  change (if decide (decodeNat (encodeNat k) < l.length) then
    frameAt (encodeNat k) (bitEncode l) else bitEncode d) = _
  rw [decode_encodeNat]
  by_cases hk : k < l.length
  · simp [hk, frameAt, hb, decode_encodeNat]
  · simp [hk]

private theorem polyAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) :
    PolyRaw (fun a => (l a).all (f a)) := by
  have hF : IsPolyTime (fun s => allF (fun _ b => b.headD false) [] s) :=
    polyAllF (polyHead polyAfterFrame)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) polyId
  have hB : PolyRaw (fun l : List Bool => l.all id) := by
    refine ⟨fun s => [allF (fun _ b => b.headD false) [] s], polyBit hF, fun l => ?_⟩
    change [allF (fun _ b => b.headD false) [] (bitEncode l)] = [l.all id]
    rw [allF_decode (Q := id) (bitDecode_bitEncode l)]
    intro b v hb
    rw [bool_eq_of_decode hb]
    rfl
  exact ((PolyRaw.listMap hl hf).comp hB).congr fun a => by simp [List.all_map]

private theorem polyEq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a == g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun a => by
    change decide (f a = g a) = (f a == g a)
    by_cases h : f a = g a
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne.mpr h]

private theorem polyIfEq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → ℕ} {x y : α → β} (hf : PolyRaw f) (hg : PolyRaw g)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw (fun a => if f a = g a then x a else y a) :=
  (PolyRaw.ite (polyEq hf hg) hx hy).congr fun a => by simp [beq_iff_eq]

private theorem polyLt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp PolyRaw.natLt

private abbrev Certificate := List ℕ × List ℕ

private def permCheck (n : ℕ) (l : List ℕ) : Bool :=
  (l.length == n) && l.all (fun a => decide (a < n)) &&
    (List.range l.length).all fun i =>
      (List.range l.length).all fun j =>
        (i == j) || !(l.getD i 0 == l.getD j 0)

private theorem polyPermCheck : PolyRaw (fun p : ℕ × List ℕ => permCheck p.1 p.2) := by
  apply PolyRaw.boolOp Bool.and
  · apply PolyRaw.boolOp Bool.and
    · exact polyEq (PolyRaw.snd.comp PolyRaw.length) PolyRaw.fst
    · exact polyAll PolyRaw.snd (polyLt PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst))
  · apply polyAll (PolyRaw.snd.comp PolyRaw.rangeLength)
    apply polyAll (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.rangeLength))
    let K := ((ℕ × List ℕ) × ℕ) × ℕ
    have hi : PolyRaw (fun p : K => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have hl : PolyRaw (fun p : K => p.1.1.2) :=
      (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
    exact PolyRaw.boolOp Bool.or (polyEq hi PolyRaw.snd)
      (PolyRaw.boolOp (fun b _ => !b)
        (polyEq ((hl.pair hi).comp (polyGetD (0 : ℕ)))
          ((hl.pair PolyRaw.snd).comp (polyGetD (0 : ℕ))))
        (PolyRaw.const false))

private theorem permCheck_iff (n : ℕ) (l : List ℕ) :
    permCheck n l = true ↔ l.length = n ∧ ∃ σ : Equiv.Perm (Fin n),
      ∀ k : Fin n, l.getD k 0 = σ k := by
  constructor
  · simp only [permCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    rintro ⟨⟨hlen, hlt⟩, hinj⟩
    let f (k : Fin n) : Fin n :=
      ⟨l.getD k 0, hlt _ (by
        have hk : k.val < l.length := hlen ▸ k.isLt
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem _)⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      exact (hinj a (by simp [hlen]) b (by simp [hlen])).resolve_right
        (fun h => h (congrArg Fin.val hab))
    exact ⟨hlen, Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, fun _ => rfl⟩
  · rintro ⟨hlen, σ, hσ⟩
    simp only [permCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    refine ⟨⟨hlen, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      let k : Fin n := ⟨j, hlen ▸ hj⟩
      rw [← List.getD_eq_getElem _ _ hj, hσ k]
      exact (σ k).isLt
    · intro i hi j hj
      let a : Fin n := ⟨i, hlen ▸ hi⟩
      let b : Fin n := ⟨j, hlen ▸ hj⟩
      rw [hσ a, hσ b]
      by_cases hab : i = j
      · exact Or.inl hab
      · exact Or.inr fun h => hab (congrArg Fin.val (σ.injective (Fin.ext h)))

private def check (p : NumericalMatchingWithTargetSumsInstance × Certificate) : Bool :=
  let (x, y, t) := p.1
  let (s, r) := p.2
  (y.length == x.length) && (t.length == x.length) &&
    x.all (fun a => decide (0 < a)) && y.all (fun a => decide (0 < a)) &&
    t.all (fun a => decide (0 < a)) && permCheck x.length s && permCheck x.length r &&
    (List.range x.length).all fun k =>
      x.getD (s.getD k 0) 0 + y.getD (r.getD k 0) 0 == t.getD k 0

private theorem polyCheck : PolyRaw check := by
  let I := NumericalMatchingWithTargetSumsInstance × Certificate
  have hx : PolyRaw (fun p : I => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hy : PolyRaw (fun p : I => p.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have ht : PolyRaw (fun p : I => p.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have hs : PolyRaw (fun p : I => p.2.1) := PolyRaw.snd_fst
  have hr : PolyRaw (fun p : I => p.2.2) := PolyRaw.snd_snd
  have hn := hx.comp PolyRaw.length
  have hpos {l : I → List ℕ} (h : PolyRaw l) :
      PolyRaw (fun p => (l p).all fun a => decide (0 < a)) :=
    polyAll h (polyLt (PolyRaw.const 0) PolyRaw.snd)
  have hg {l : I → List ℕ} (h : PolyRaw l) {k : I × ℕ → ℕ} (hk : PolyRaw k) :
      PolyRaw (fun p => (l p.1).getD (k p) 0) :=
    ((PolyRaw.fst.comp h).pair hk).comp (polyGetD (0 : ℕ))
  let both := @PolyRaw.boolOp I _ Bool.and
  refine both (both (both (both (both (both (both ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact polyEq (hy.comp PolyRaw.length) hn
  · exact polyEq (ht.comp PolyRaw.length) hn
  · exact hpos hx
  · exact hpos hy
  · exact hpos ht
  · exact (hn.pair hs).comp polyPermCheck
  · exact (hn.pair hr).comp polyPermCheck
  · exact polyAll (hx.comp PolyRaw.rangeLength)
      (polyEq ((hg hx (hg hs PolyRaw.snd)).natAdd (hg hy (hg hr PolyRaw.snd)))
        (hg ht PolyRaw.snd))

private def images {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun k => (σ k).val)

private theorem getD_images {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (images σ).getD k 0 = σ k := by
  rw [List.getD_eq_getElem _ _ (by simp [images])]
  simp [images]

private theorem check_sound {i : NumericalMatchingWithTargetSumsInstance} {c : Certificate}
    (h : check (i, c) = true) :
    WellFormed i ∧ NumericalMatchingWithTargetSumsFeasible i := by
  obtain ⟨x, y, t⟩ := i
  obtain ⟨s, r⟩ := c
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, permCheck_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hy, ht⟩, hxpos⟩, hypos⟩, htpos⟩, -, σ, hσ⟩, -, τ, hτ⟩, he⟩ := h
  exact ⟨⟨hy, ht, hxpos, hypos, htpos⟩, σ, τ, fun k => by
    simpa only [hσ k, hτ k] using he k k.isLt⟩

private theorem check_complete {i : NumericalMatchingWithTargetSumsInstance}
    (hw : WellFormed i) (σ τ : Equiv.Perm (Fin i.1.length))
    (h : ∀ k : Fin i.1.length,
      i.1.getD (σ k) 0 + i.2.1.getD (τ k) 0 = i.2.2.getD k 0) :
    check (i, (images σ, images τ)) = true := by
  obtain ⟨a, b, c⟩ := i
  obtain ⟨hb, hc, ha', hb', hc'⟩ := hw
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, permCheck_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨hb, hc⟩, ha'⟩, hb'⟩, hc'⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ⟨by simp [images], σ, getD_images σ⟩
  · exact ⟨by simp [images], τ, getD_images τ⟩
  · intro k hk
    simpa only [← getD_images σ ⟨k, hk⟩, ← getD_images τ ⟨k, hk⟩] using h ⟨k, hk⟩

private def verify (p : List Bool × List Bool) : Bool :=
  ((bitDecode (α := NumericalMatchingWithTargetSumsInstance × Certificate)
    (delimit p.1 ++ p.2))).elim false check

private theorem verify_eq (x w : List Bool) :
    verify (x, w) =
      ((bitDecode (α := NumericalMatchingWithTargetSumsInstance) x).elim false fun i =>
        (bitDecode (α := Certificate) w).elim false fun c => check (i, c)) := by
  rw [verify, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  dsimp only [Option.bind_some]
  cases bitDecode (α := NumericalMatchingWithTargetSumsInstance) x <;>
    cases bitDecode (α := Certificate) w <;> rfl

private theorem polyVerify : IsPolyTime verify := by
  have hc : PolyCanonical (List ℕ) := polyCanonical_list polyCanonical_nat
  have hd : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have he := PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_prod hc (polyCanonical_prod hc hc))
      (polyCanonical_prod hc hc))
    (polyDecodable_prod (polyDecodable_prod hd (polyDecodable_prod hd hd))
      (polyDecodable_prod hd hd)) polyCheck false
  have hp : PolyRaw (fun p : List Bool × List Bool => delimit p.1 ++ p.2) :=
    (PolyRaw.fst.comp (PolyRaw.of_bits polyDelimit)).append PolyRaw.snd
  exact hp.isPolyTime.comp he

private theorem check_complete_short {x : List Bool} {i : NumericalMatchingWithTargetSumsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (σ τ : Equiv.Perm (Fin i.1.length))
    (h : ∀ k : Fin i.1.length,
      i.1.getD (σ k) 0 + i.2.1.getD (τ k) 0 = i.2.2.getD k 0) :
    ∃ w : List Bool, w.length ≤ 10 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  let n := i.1.length
  have hn : n ≤ x.length := by
    obtain ⟨a, b, c⟩ := i
    exact decoded_fst_list_length_le hx
  have hlen (p : Equiv.Perm (Fin n)) : (bitEncode (images p)).length ≤ n * (2 * n + 1) := by
    apply bounded_nat_list_encode_length_le
    · simp [images, n]
    · intro a ha
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact (p k).isLt
  have hc := check_complete hw σ τ h
  refine ⟨bitEncode (images σ, images τ), ?_, ?_⟩
  · rw [PolyRaw.encode_pair, List.length_append, length_delimit]
    have hmono := Nat.mul_le_mul hn (show 2 * n + 1 ≤ 2 * x.length + 1 by omega)
    have hs := hlen σ
    have ht := hlen τ
    nlinarith
  · simp [verify_eq, hx, hc]

private theorem memNP : numericalMatchingWithTargetSumsDec ∈ NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NumericalMatchingWithTargetSumsInstance) x with
  | none => simp [numericalMatchingWithTargetSumsDec, hx, verify_eq]
  | some i =>
    simp only [numericalMatchingWithTargetSumsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, τ, h⟩
      simpa using check_complete_short hx hw σ τ h
    · rintro ⟨w, -, hw⟩
      rw [verify_eq, hx] at hw
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [hc] at hw
      | some c => exact check_sound (c := c) (by simpa [hc] using hw)

/-! ### The reduction from 3-dimensional matching -/

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Slot (ts : List Triple) := Fin ts.length × Fin 3

private def coord (t : Triple) (j : ℕ) : ℕ :=
  if j = 0 then t.1 else if j = 1 then t.2.1 else t.2.2

private def coordAt (ts : List Triple) (g j : ℕ) : ℕ :=
  coord (ts.getD g (0, 0, 0)) j

private theorem coordAt_fin (ts : List Triple) (g : Fin ts.length) (j : Fin 3) :
    coordAt ts g j = coord (ts.get g) j := by
  simp [coordAt, g.isLt]

private def firstAt (q : ℕ) (ts : List Triple) (g j : ℕ) : Bool :=
  decide (coordAt ts g j < q) &&
    (List.range ts.length).all fun h =>
      !(decide (h < g) && (coordAt ts h j == coordAt ts g j))

private theorem firstAt_iff (q : ℕ) (ts : List Triple) (g : Fin ts.length) (j : Fin 3) :
    firstAt q ts g j = true ↔
      coordAt ts g j < q ∧
      ∀ h : Fin ts.length, h < g → coordAt ts h j ≠ coordAt ts g j := by
  simp only [firstAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hg, hh⟩
    exact ⟨hg, fun h hlt => (hh h h.isLt).resolve_left (not_not_intro hlt)⟩
  · rintro ⟨hg, hh⟩
    exact ⟨hg, fun h hb => or_iff_not_imp_left.mpr fun hn =>
      hh ⟨h, hb⟩ (not_not.mp hn)⟩

private theorem firstAt_unique (q : ℕ) (ts : List Triple) (j : Fin 3) {v : ℕ}
    (hv : v < q) (h : ∃ g : Fin ts.length, coordAt ts g j = v) :
    ∃! g : Fin ts.length, coordAt ts g j = v ∧ firstAt q ts g j = true := by
  classical
  obtain ⟨g, hg⟩ := h
  have he : ∃ i : ℕ, i < ts.length ∧ coordAt ts i j = v :=
    ⟨g, g.isLt, hg⟩
  obtain ⟨hi, hv'⟩ := Nat.find_spec he
  let k : Fin ts.length := ⟨Nat.find he, hi⟩
  have hmin (g : Fin ts.length) (hg : coordAt ts g j = v) : k ≤ g :=
    Nat.find_min' he ⟨g.isLt, hg⟩
  refine ⟨k, ⟨hv', (firstAt_iff q ts k j).2 ⟨by rwa [hv'], ?_⟩⟩, ?_⟩
  · intro g hlt heq
    exact (not_lt_of_ge (hmin g (heq.trans hv'))) hlt
  · intro g hg
    apply le_antisymm _ (hmin g hg.1)
    exact le_of_not_gt fun hlt =>
      (firstAt_iff q ts g j).1 hg.2 |>.2 k hlt (hv'.trans hg.1.symm)

private def labelAt (ts : List Triple) (g j : ℕ) : ℕ :=
  3 * coordAt ts g j + j

private theorem label_eq {ts : List Triple} {k l : Slot ts} :
    labelAt ts k.1 k.2 = labelAt ts l.1 l.2 ↔
      k.2 = l.2 ∧ coordAt ts k.1 k.2 = coordAt ts l.1 l.2 := by
  have hk := k.2.isLt
  have hl := l.2.isLt
  simp only [labelAt, Fin.ext_iff]
  omega

private def token (v j : ℕ) (real : Bool) : ℕ :=
  8 * v + if real then 4 else if j = 2 then 6 else 3

private theorem token_step_converse (v : ℕ) (j : Fin 3) (b : Bool) :
    token v j b + (if b then j else j + 1 : Fin 3).val = token v j true + j := by
  cases b <;> fin_cases j <;> simp [token]

private theorem token_step {ts : List Triple} {k l : Slot ts} {r : Fin 3} {b : Bool}
    (h : token (labelAt ts l.1 l.2) l.2 b + r =
      token (labelAt ts k.1 k.2) k.2 true + k.2) :
    labelAt ts l.1 l.2 = labelAt ts k.1 k.2 ∧
      r = (if b then k.2 else k.2 + 1) := by
  have hr := r.isLt
  have hk := k.2.isLt
  have hl := l.2.isLt
  have he : labelAt ts l.1 l.2 = labelAt ts k.1 k.2 := by
    change 8 * labelAt ts l.1 l.2 + (if b then 4 else if l.2.val = 2 then 6 else 3) + r =
      8 * labelAt ts k.1 k.2 + 4 + k.2 at h
    split at h
    · omega
    · split at h <;> omega
  have hj := (label_eq.mp he).1
  rw [he, hj] at h
  exact ⟨he, Fin.ext (Nat.add_left_cancel (h.trans (token_step_converse _ _ _).symm))⟩

-- The residues modulo the common scale identify the triple independently of the token.
private theorem sameSlot {m a z g h : ℕ} (hm : 0 < m) (hg : g < m) (hh : h < m)
    (he : m * a + h = m * z + g) : a = z ∧ h = g := by
  have hr := congrArg (fun v : ℕ => v % m) he
  have h₀ : h = g := by
    simpa [Nat.add_comm (m * a), Nat.add_comm (m * z), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hh] using hr
  rw [h₀] at he
  exact ⟨Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he), h₀⟩

private def tabulate (n : ℕ) (f : ℕ → ℕ → ℕ) : List ℕ :=
  List.ofFn fun k : Fin (3 * n) => f (k.val / 3) (k.val % 3)

private def slotIndex (ts : List Triple) : Slot ts ≃ Fin (3 * ts.length) where
  toFun k := ⟨3 * k.1.val + k.2.val, by have := k.1.isLt; have := k.2.isLt; omega⟩
  invFun k := (⟨k.val / 3, by have := k.isLt; omega⟩,
    ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩)
  left_inv k := by
    obtain ⟨g, j⟩ := k
    have := j.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv k := by apply Fin.ext; dsimp; omega

private theorem getD_tabulate (ts : List Triple) (f : ℕ → ℕ → ℕ) (k : Slot ts) :
    (tabulate ts.length f).getD (slotIndex ts k) 0 = f k.1 k.2 := by
  rw [List.getD_eq_getElem _ _ (by simp [tabulate])]
  simp only [tabulate, List.getElem_ofFn]
  change f ((slotIndex ts).symm (slotIndex ts k)).1 ((slotIndex ts).symm (slotIndex ts k)).2 = _
  rw [Equiv.symm_apply_apply]

private def matchInstance (q : ℕ) (ts : List Triple) : NumericalMatchingWithTargetSumsInstance :=
  let m := ts.length + 1
  (tabulate ts.length (fun g j =>
    m * token (labelAt ts g j) j (firstAt q ts g j) + 1),
   tabulate ts.length (fun g j => m * j + g + 1),
   tabulate ts.length (fun g j => m * (token (labelAt ts g j) j true + j) + g + 2))

private theorem matchInstance_wf (q : ℕ) (ts : List Triple) : WellFormed (matchInstance q ts) := by
  simp only [WellFormed, matchInstance, tabulate, List.length_ofFn, true_and, List.mem_ofFn]
  refine ⟨?_, ?_, ?_⟩ <;> rintro _ ⟨k, rfl⟩ <;> omega

private theorem matchInstance_iff (q : ℕ) (ts : List Triple) :
    NumericalMatchingWithTargetSumsFeasible (matchInstance q ts) ↔
      ∃ σ τ : Equiv.Perm (Slot ts), ∀ k : Slot ts,
        let l := σ k
        let r := τ k
        r.1 = k.1 ∧ labelAt ts l.1 l.2 = labelAt ts k.1 k.2 ∧
          r.2 = if firstAt q ts l.1 l.2 then k.2 else k.2 + 1 := by
  have hlen : 3 * ts.length = (matchInstance q ts).1.length := by
    simp [matchInstance, tabulate]
  let e := (slotIndex ts).trans (finCongr hlen)
  have hx (k : Slot ts) : (matchInstance q ts).1.getD (e k) 0 =
      (ts.length + 1) * token (labelAt ts k.1 k.2) k.2 (firstAt q ts k.1 k.2) + 1 :=
    getD_tabulate ts
      (fun g j => (ts.length + 1) * token (labelAt ts g j) j (firstAt q ts g j) + 1) k
  have hy (k : Slot ts) : (matchInstance q ts).2.1.getD (e k) 0 =
      (ts.length + 1) * k.2 + k.1 + 1 :=
    getD_tabulate ts (fun g j => (ts.length + 1) * j + g + 1) k
  have ht (k : Slot ts) : (matchInstance q ts).2.2.getD (e k) 0 =
      (ts.length + 1) * (token (labelAt ts k.1 k.2) k.2 true + k.2) + k.1 + 2 :=
    getD_tabulate ts (fun g j => (ts.length + 1) * (token (labelAt ts g j) j true + j) + g + 2) k
  constructor
  · rintro ⟨σ, τ, h⟩
    let σ' := e.trans (σ.trans e.symm)
    let τ' := e.trans (τ.trans e.symm)
    refine ⟨σ', τ', fun k => ?_⟩
    change (τ' k).1 = k.1 ∧ _
    have he := h (e k)
    have hσ : σ (e k) = e (σ' k) := (e.apply_symm_apply _).symm
    have hτ : τ (e k) = e (τ' k) := (e.apply_symm_apply _).symm
    rw [hσ, hτ, hx, hy, ht] at he
    have hstep := sameSlot (by omega : 0 < ts.length + 1)
      (k.1.isLt.trans (Nat.lt_succ_self _)) ((τ' k).1.isLt.trans (Nat.lt_succ_self _))
      (a := token (labelAt ts (σ' k).1 (σ' k).2) (σ' k).2
        (firstAt q ts (σ' k).1 (σ' k).2) + (τ' k).2)
      (z := token (labelAt ts k.1 k.2) k.2 true + k.2) (by rw [Nat.mul_add]; omega)
    exact ⟨Fin.ext hstep.2, token_step hstep.1⟩
  · rintro ⟨σ, τ, h⟩
    refine ⟨e.symm.trans (σ.trans e), e.symm.trans (τ.trans e), ?_⟩
    intro a
    obtain ⟨k, rfl⟩ := e.surjective a
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hx, hy, ht]
    obtain ⟨h₁, h₂, h₃⟩ := h k
    have hj := (label_eq.mp h₂).1
    have hs := token_step_converse (labelAt ts k.1 k.2) k.2 (firstAt q ts (σ k).1 (σ k).2)
    rw [← h₃] at hs
    have hc := congrArg₂ (fun v (j : Fin 3) => token v j (firstAt q ts (σ k).1 (σ k).2)) h₂ hj
    rw [← hc] at hs
    rw [h₁, ← hs, Nat.mul_add]
    omega

private def Covers (q : ℕ) (ts : List Triple) : Prop :=
  ∀ (j : Fin 3) (v : ℕ), v < q → ∃ g : Fin ts.length, coordAt ts g j = v

private def Selects (q : ℕ) (ts : List Triple) (S : Fin ts.length → Prop) : Prop :=
  (∀ g, S g → ∀ j : Fin 3, coordAt ts g j < q) ∧
    ∀ (j : Fin 3) (v : ℕ), v < q → ∃! g : Fin ts.length, S g ∧ coordAt ts g j = v

private theorem select_iff (q : ℕ) (ts : List Triple) :
    (∃ S, Selects q ts S) ↔ ThreeDimensionalMatching.ThreeDimensionalMatchingFeasible (q, ts) := by
  classical
  constructor
  · rintro ⟨S, hs, hu⟩
    let I := (List.finRange ts.length).filter fun g => decide (S g)
    let T := I.map ts.get
    have hmem (t : Triple) : t ∈ T ↔ ∃ g : Fin ts.length, S g ∧ ts.get g = t := by
      simp [T, I]
    have hsub : T.Sublist ts := by
      have h : I.Sublist (List.finRange ts.length) := List.filter_sublist
      have he : (List.finRange ts.length).map ts.get = ts := by
        apply List.ext_getElem (by simp)
        intro j hj _
        simp
      simpa only [he] using h.map ts.get
    let f (g : {g : Fin ts.length // S g}) : Fin q :=
      ⟨coordAt ts g 0, hs g g.property 0⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        obtain ⟨g, -, he⟩ := hu 0 (f a) (f a).isLt
        apply Subtype.ext
        exact (he a ⟨a.property, rfl⟩).trans
          (he b ⟨b.property, congrArg Fin.val hab.symm⟩).symm
      · intro v
        obtain ⟨g, hg, -⟩ := hu 0 v v.isLt
        exact ⟨⟨g, hg.1⟩, Fin.ext hg.2⟩
    have hc : Fintype.card {g : Fin ts.length // S g} = I.length := by
      rw [Fintype.card_of_subtype (Finset.univ.filter S) (by simp)]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext g
      simp
    have hlen : T.length = q := by
      simpa [T, hc] using Fintype.card_congr (Equiv.ofBijective f hf)
    have hcoord (j : Fin 3) (v : ℕ) (hv : v < q) :
        ∃! t ∈ T, coord t j = v := by
      obtain ⟨g, hg, huniq⟩ := hu j v hv
      refine ⟨ts.get g, ⟨(hmem _).2 ⟨g, hg.1, rfl⟩, ?_⟩, ?_⟩
      · simpa only [coordAt_fin] using hg.2
      · rintro t ⟨ht, htv⟩
        obtain ⟨k, hk, rfl⟩ := (hmem t).1 ht
        rw [huniq k ⟨hk, by rwa [coordAt_fin]⟩]
    exact ⟨T, hsub, hlen, hcoord 0, hcoord 1, hcoord 2⟩
  · rintro ⟨T, hsub, hlen, h₀, h₁, h₂⟩
    obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    have hcoord (j : Fin 3) (v : Fin q) : ∃ a : Fin T.length, coord (T.get a) j = v := by
      have ht : ∃ t ∈ T, coord t j = v := by
        fin_cases j
        · exact ⟨_, (h₀ v v.isLt).choose_spec.1.1, (h₀ v v.isLt).choose_spec.1.2⟩
        · exact ⟨_, (h₁ v v.isLt).choose_spec.1.1, (h₁ v v.isLt).choose_spec.1.2⟩
        · exact ⟨_, (h₂ v v.isLt).choose_spec.1.1, (h₂ v v.isLt).choose_spec.1.2⟩
      obtain ⟨t, ht, hv⟩ := ht
      obtain ⟨k, hk, hkt⟩ := List.getElem_of_mem ht
      refine ⟨⟨k, hk⟩, ?_⟩
      change coord T[k] j = v
      rw [hkt]
      exact hv
    choose p hp using hcoord
    have hbij (j : Fin 3) : Function.Bijective (p j) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun a b hab => Fin.ext (by rw [← hp j a, ← hp j b, hab]), by simp [hlen]⟩
    refine ⟨fun g => ∃ a : Fin T.length, e a = g, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ j
      obtain ⟨v, rfl⟩ := (hbij j).2 a
      simpa only [coordAt_fin, ← he, hp] using v.isLt
    · intro j v hv
      let b : Fin q := ⟨v, hv⟩
      refine ⟨e (p j b), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · simp only [coordAt_fin, ← he, hp, b]
      · rintro _ ⟨⟨a, rfl⟩, ha⟩
        obtain ⟨b', rfl⟩ := (hbij j).2 a
        have hbb : b' = b := Fin.ext (by simpa only [coordAt_fin, ← he, hp] using ha)
        rw [hbb]

private theorem selects_covers {q : ℕ} {ts : List Triple} {S : Fin ts.length → Prop}
    (h : Selects q ts S) : Covers q ts :=
  fun j v hv => ⟨(h.2 j v hv).choose, (h.2 j v hv).choose_spec.1.2⟩

-- A permutation on the three positions may keep all of them or rotate all of them.
private theorem cycle_choices :
    ∀ f : Fin 3 → Fin 3, (∀ i j, f i = f j → i = j) →
      (∀ i, f i = i ∨ f i = i + 1) →
      (∀ i, f i = i) ∨ (∀ i, f i = i + 1) := by
  decide

private theorem advance_ne (j : Fin 3) : j + 1 ≠ j := by
  fin_cases j <;> decide

private theorem selection_sound {q : ℕ} {ts : List Triple} (hc : Covers q ts)
    (h : NumericalMatchingWithTargetSumsFeasible (matchInstance q ts)) :
    ∃ S, Selects q ts S := by
  obtain ⟨σ, τ, h⟩ := (matchInstance_iff q ts).1 h
  let S (g : Fin ts.length) := (τ (g, 0)).2 = 0
  have hf (g : Fin ts.length) :
      (∀ j : Fin 3, (τ (g, j)).2 = j) ∨ (∀ j : Fin 3, (τ (g, j)).2 = j + 1) := by
    apply cycle_choices
    · intro i j hij
      have he : τ (g, i) = τ (g, j) := Prod.ext ((h (g, i)).1.trans (h (g, j)).1.symm) hij
      exact congrArg Prod.snd (τ.injective he)
    · intro j
      have hj := (h (g, j)).2.2
      split at hj <;> tauto
  have hstatus (k : Slot ts) : S k.1 ↔ firstAt q ts (σ k).1 (σ k).2 = true := by
    obtain ⟨g, j⟩ := k
    have he := (h (g, j)).2.2
    rcases hf g with hi | hi
    · have hs : S g := hi 0
      rw [hi j] at he
      cases hb : firstAt q ts (σ (g, j)).1 (σ (g, j)).2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at he
        exact (advance_ne j he.symm).elim
      · simp [hs]
    · have hs : ¬S g := by
        intro hg
        exact advance_ne 0 ((hi 0).symm.trans hg)
      rw [hi j] at he
      cases hb : firstAt q ts (σ (g, j)).1 (σ (g, j)).2
      · simp [hs]
      · simp only [hb, ↓reduceIte] at he
        exact (advance_ne j he).elim
  have hlabel (k : Slot ts) := label_eq.mp (h k).2.1
  refine ⟨S, ?_, ?_⟩
  · intro g hg j
    have hr := (firstAt_iff q ts (σ (g, j)).1 (σ (g, j)).2).1 ((hstatus (g, j)).1 hg)
    exact (hlabel (g, j)).2 ▸ hr.1
  · intro j v hv
    obtain ⟨g, hg, hu⟩ := firstAt_unique q ts j hv (hc j v hv)
    obtain ⟨k, hk⟩ := σ.surjective (g, j)
    have hkj : j = k.2 := by simpa only [hk] using (hlabel k).1
    have hkv : coordAt ts k.1 k.2 = v := by
      have h' := (hlabel k).2
      rw [hk] at h'
      exact h'.symm.trans hg.1
    have hks : S k.1 := (hstatus k).2 (by simpa only [hk] using hg.2)
    refine ⟨k.1, ⟨hks, by simpa only [hkj] using hkv⟩, ?_⟩
    intro l hl
    have hsj := (hlabel (l, j)).1
    have hsv : coordAt ts (σ (l, j)).1 j = v := by
      have h' := (hlabel (l, j)).2
      simpa only [hsj, hl.2] using h'
    have hsf := (hstatus (l, j)).1 hl.1
    have he : σ (l, j) = (g, j) :=
      Prod.ext (hu _ ⟨hsv, by simpa only [hsj] using hsf⟩) hsj
    exact congrArg Prod.fst (σ.injective (he.trans hk.symm))

private theorem swap_marks {α : Type} {p r : α → Prop}
    (hp : ∃! x, p x) (hr : ∃! x, r x) :
    ∃ e : Equiv.Perm α, ∀ x, p x ↔ r (e x) := by
  classical
  obtain ⟨a, ha, hau⟩ := hp
  obtain ⟨b, hb, hbu⟩ := hr
  let e := Equiv.swap a b
  have he : e a = b := Equiv.swap_apply_left a b
  refine ⟨e, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rwa [hau x hx, he]
  · have hx' : e x = e a := (hbu _ hx).trans he.symm
    exact e.injective hx' ▸ ha

private theorem selection_complete {q : ℕ} {ts : List Triple} {S : Fin ts.length → Prop}
    (hs : Selects q ts S) : NumericalMatchingWithTargetSumsFeasible (matchInstance q ts) := by
  classical
  let key (k : Slot ts) := labelAt ts k.1 k.2
  let P (k : Slot ts) := S k.1
  let R (k : Slot ts) := firstAt q ts k.1 k.2 = true
  have hperm (v : ℕ) : ∃ e : Equiv.Perm {k : Slot ts // key k = v},
      ∀ k : {k : Slot ts // key k = v}, P k ↔ R (e k) := by
    by_cases hv : ∃ k : {k : Slot ts // key k = v}, coordAt ts k.val.1 k.val.2 < q
    · obtain ⟨k, hk⟩ := hv
      let j := k.val.2
      let a := coordAt ts k.val.1 j
      have H (Q : Slot ts → Prop) (hQ : ∃! g : Fin ts.length, coordAt ts g j = a ∧ Q (g, j)) :
          ∃! l : {l : Slot ts // key l = v}, Q l := by
        obtain ⟨g, hg, hgu⟩ := hQ
        have hkey : key (g, j) = v :=
          ((label_eq (k := (g, j)) (l := k.val)).2 ⟨rfl, hg.1⟩).trans k.property
        refine ⟨⟨(g, j), hkey⟩, hg.2, ?_⟩
        rintro ⟨⟨l, j'⟩, hl⟩ hQl
        obtain ⟨rfl, he⟩ := label_eq.mp (hl.trans k.property.symm)
        exact Subtype.ext (Prod.ext (hgu l ⟨he, hQl⟩) rfl)
      have hp : ∃! g : Fin ts.length, coordAt ts g j = a ∧ S g := by
        obtain ⟨g, hg, hu⟩ := hs.2 j a hk
        exact ⟨g, ⟨hg.2, hg.1⟩, fun l hl => hu l ⟨hl.2, hl.1⟩⟩
      exact swap_marks (H P hp) (H R (firstAt_unique q ts j hk ⟨k.val.1, rfl⟩))
    · refine ⟨Equiv.refl _, fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact (hv ⟨k, hs.1 k.val.1 h k.val.2⟩).elim
      · exact (hv ⟨k, ((firstAt_iff q ts _ _).1 h).1⟩).elim
  choose σ hσ using hperm
  let e := Equiv.sigmaFiberEquiv key
  let τ : Equiv.Perm (Slot ts) :=
    { toFun := fun k => (k.1, if S k.1 then k.2 else k.2 + 1)
      invFun := fun k => (k.1, if S k.1 then k.2 else k.2 - 1)
      left_inv := by rintro ⟨g, j⟩; by_cases h : S g <;> simp [h]
      right_inv := by rintro ⟨g, j⟩; by_cases h : S g <;> simp [h] }
  refine (matchInstance_iff q ts).2 ⟨e.symm.trans ((Equiv.sigmaCongrRight σ).trans e), τ, ?_⟩
  intro k
  let l := σ (key k) ⟨k, rfl⟩
  change k.1 = k.1 ∧ key l.val = key k ∧
    (if S k.1 then k.2 else k.2 + 1) =
      if firstAt q ts l.val.1 l.val.2 then k.2 else k.2 + 1
  have he := hσ (key k) ⟨k, rfl⟩
  exact ⟨rfl, l.property, if_congr he rfl rfl⟩

/-! ### Polynomial-time construction of the matching instance -/

private theorem polyNot {α : Type} [BitstringEncoding α] {f : α → Bool}
    (hf : PolyRaw f) : PolyRaw (fun a => !f a) :=
  PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const false)

private theorem polyMod {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a % g a) :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem polyMin {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => min (f a) (g a)) :=
  (PolyRaw.ite (polyLt hg hf) hg hf).congr fun a => by
    by_cases h : g a < f a
    · simp [h, min_eq_right h.le]
    · simp [h, min_eq_left (le_of_not_gt h)]

private theorem polyCoord : PolyRaw (fun p : Triple × ℕ => coord p.1 p.2) := by
  have h : PolyRaw (fun p : Triple × ℕ =>
      if p.2 == 0 then p.1.1 else if p.2 == 1 then p.1.2.1 else p.1.2.2) :=
    PolyRaw.ite (polyEq PolyRaw.snd (PolyRaw.const 0))
      (PolyRaw.fst.comp PolyRaw.fst)
      (PolyRaw.ite (polyEq PolyRaw.snd (PolyRaw.const 1))
        (PolyRaw.fst.comp PolyRaw.snd_fst) (PolyRaw.fst.comp PolyRaw.snd_snd))
  exact h.congr fun p => by simp [coord, beq_iff_eq]

private theorem polyCoordAt :
    PolyRaw (fun p : List Triple × ℕ × ℕ => coordAt p.1 p.2.1 p.2.2) :=
  ((((PolyRaw.fst.pair PolyRaw.snd_fst).comp (polyGetD (0, 0, 0))).pair PolyRaw.snd_snd).comp
    polyCoord)

private abbrev Source := ℕ × List Triple
private abbrev SlotInput := Source × ℕ × ℕ

private theorem polySourceLength : PolyRaw (fun a : Source => a.2.length) :=
  PolyRaw.snd.comp PolyRaw.length

private theorem polySlotCoord : PolyRaw (fun p : SlotInput => coordAt p.1.2 p.2.1 p.2.2) :=
  ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp polyCoordAt

private theorem polyFirstAt : PolyRaw (fun p : SlotInput => firstAt p.1.1 p.1.2 p.2.1 p.2.2) := by
  let J := SlotInput × ℕ
  have h := polySlotCoord
  have ha : PolyRaw (fun p : J => coordAt p.1.1.2 p.2 p.1.2.2) :=
    ((((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd).pair
      (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd_snd))).comp polyCoordAt)
  exact PolyRaw.boolOp Bool.and (polyLt h (PolyRaw.fst.comp PolyRaw.fst))
    (polyAll ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.rangeLength)
      (polyNot (PolyRaw.boolOp Bool.and (polyLt PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd_fst))
        (polyEq ha (PolyRaw.fst.comp h)))))

private theorem polyLabel : PolyRaw (fun p : SlotInput => labelAt p.1.2 p.2.1 p.2.2) :=
  ((PolyRaw.const 3).natMul polySlotCoord).natAdd PolyRaw.snd_snd

private theorem polyToken :
    PolyRaw (fun p : ℕ × ℕ × Bool => token p.1 p.2.1 p.2.2) := by
  have h : PolyRaw (fun p : ℕ × ℕ × Bool =>
      8 * p.1 + if p.2.2 then 4 else if p.2.1 == 2 then 6 else 3) :=
    ((PolyRaw.const 8).natMul PolyRaw.fst).natAdd
      (PolyRaw.ite PolyRaw.snd_snd (PolyRaw.const 4)
        (PolyRaw.ite (polyEq PolyRaw.snd_fst (PolyRaw.const 2))
          (PolyRaw.const 6) (PolyRaw.const 3)))
  exact h.congr fun p => by simp [token, beq_iff_eq]

private theorem polyTabulate {f : Source → ℕ → ℕ → ℕ}
    (hf : PolyRaw (fun p : SlotInput => f p.1 p.2.1 p.2.2)) :
    PolyRaw (fun a => tabulate a.2.length (f a)) := by
  have hr : PolyRaw (fun a : Source => List.range (3 * a.2.length)) :=
    PolyRaw.range ((PolyRaw.const 3).natMul polySourceLength)
      (Polynomial.C 3 * Polynomial.X) fun a => by
        have h := PolyRaw.length_le_encode_list a.2
        rw [PolyRaw.encode_prod, List.length_append]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
  have hi : PolyRaw (fun p : Source × ℕ => (p.1, p.2 / 3, p.2 % 3)) :=
    PolyRaw.fst.pair ((PolyRaw.snd.natDiv (PolyRaw.const 3)).pair
      (polyMod PolyRaw.snd (PolyRaw.const 3)))
  refine (PolyRaw.listMap (f := fun a k => f a (k / 3) (k % 3)) hr (hi.comp hf)).congr
    fun a => ?_
  apply List.ext_getElem (by simp [tabulate])
  intro k hk _
  simp [tabulate]

private theorem polyMatchInstance : PolyRaw (fun a : Source => matchInstance a.1 a.2) := by
  have hm : PolyRaw (fun p : SlotInput => p.1.2.length + 1) :=
    (PolyRaw.fst.comp polySourceLength).comp PolyRaw.succ
  have hg : PolyRaw (fun p : SlotInput => p.2.1) := PolyRaw.snd_fst
  have hj : PolyRaw (fun p : SlotInput => p.2.2) := PolyRaw.snd_snd
  have hw {f : SlotInput → Bool} (hf : PolyRaw f) :
      PolyRaw (fun p => token (labelAt p.1.2 p.2.1 p.2.2) p.2.2 (f p)) :=
    (polyLabel.pair (hj.pair hf)).comp polyToken
  exact (polyTabulate ((hm.natMul (hw polyFirstAt)).comp PolyRaw.succ)).pair
    ((polyTabulate (((hm.natMul hj).natAdd hg).comp PolyRaw.succ)).pair
      (polyTabulate ((hm.natMul ((hw (PolyRaw.const true)).natAdd hj)).natAdd
        (hg.natAdd (PolyRaw.const 2)) |>.congr fun p => by omega)))

private theorem polyAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) :
    PolyRaw (fun a => (l a).any (f a)) := by
  exact (polyNot (polyAll (f := fun a b => !f a b) hl (polyNot hf))).congr
    fun _ => List.any_eq_not_all_not.symm

private def coversCheck (a : Source) : Bool :=
  decide (a.1 ≤ a.2.length) &&
    (List.range (min a.1 a.2.length)).all fun v =>
      (List.range 3).all fun j =>
        (List.range a.2.length).any fun g => coordAt a.2 g j == v

private theorem coversCheck_iff (a : Source) :
    coversCheck a = true ↔ a.1 ≤ a.2.length ∧ Covers a.1 a.2 := by
  simp only [coversCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨hle, h⟩
    refine ⟨hle, fun j v hv => ?_⟩
    obtain ⟨g, hg, he⟩ := h v (by simpa [min_eq_left hle] using hv) j j.isLt
    exact ⟨⟨g, hg⟩, he⟩
  · rintro ⟨hle, h⟩
    refine ⟨hle, fun v hv j hj => ?_⟩
    obtain ⟨g, hg⟩ := h ⟨j, hj⟩ v (by simpa [min_eq_left hle] using hv)
    exact ⟨g, g.isLt, hg⟩

private theorem polyCoversCheck : PolyRaw coversCheck := by
  have hr : PolyRaw (fun a : Source => List.range (min a.1 a.2.length)) :=
    PolyRaw.range (polyMin PolyRaw.fst polySourceLength) Polynomial.X fun a => by
      have h := PolyRaw.length_le_encode_list a.2
      rw [PolyRaw.encode_prod, List.length_append, Polynomial.eval_X]
      exact (min_le_right _ _).trans (h.trans (Nat.le_add_left _ _))
  let J := ((Source × ℕ) × ℕ) × ℕ
  have ha : PolyRaw (fun p : J => p.1.1.1.2) :=
    ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst).comp PolyRaw.snd
  have hv : PolyRaw (fun p : J => p.1.1.2) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
  have hj : PolyRaw (fun p : J => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hrd : PolyRaw (fun p : (Source × ℕ) × ℕ => List.range p.1.1.2.length) :=
    (((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd).comp PolyRaw.rangeLength)
  exact PolyRaw.boolOp Bool.and
    ((polyNot (polyLt polySourceLength PolyRaw.fst)).congr fun a => by
      by_cases h : a.1 ≤ a.2.length
      · simp [h, Nat.not_lt_of_ge h]
      · simp [h, Nat.lt_of_not_ge h])
    (polyAll hr (polyAll (PolyRaw.const (List.range 3))
      (polyAny hrd (polyEq ((ha.pair (PolyRaw.snd.pair hj)).comp polyCoordAt) hv))))

private def reduceMatching (a : Source) : NumericalMatchingWithTargetSumsInstance :=
  if coversCheck a then matchInstance a.1 a.2 else ([0], [], [])

private theorem polyReduceMatching : PolyRaw reduceMatching :=
  PolyRaw.ite polyCoversCheck polyMatchInstance (PolyRaw.const ([0], [], []))

private theorem reduceMatching_correct (a : Source) :
    (WellFormed (reduceMatching a) ∧ NumericalMatchingWithTargetSumsFeasible (reduceMatching a)) ↔
      ThreeDimensionalMatching.ThreeDimensionalMatchingFeasible a := by
  constructor
  · intro h
    unfold reduceMatching at h
    split at h
    · rename_i hc
      exact (select_iff a.1 a.2).1 (selection_sound ((coversCheck_iff a).1 hc).2 h.2)
    · simpa [WellFormed] using h.1
  · intro h
    obtain ⟨S, hs⟩ := (select_iff a.1 a.2).2 h
    have hle : a.1 ≤ a.2.length := by
      obtain ⟨T, hT, hlen, -⟩ := h
      exact hlen ▸ hT.length_le
    rw [reduceMatching, ite_eq_left ((coversCheck_iff a).2 ⟨hle, selects_covers hs⟩)]
    exact ⟨matchInstance_wf a.1 a.2, selection_complete hs⟩

/-! ### The reduction from SAT -/

open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

private def frameRuns : List Bool → List Bool :=
  scan (fun () b => ((), if b then [true, true, true, true, true, false] else [false]))
    (fun () => []) ()

private theorem frameRuns_cons (n : ℕ) (r : List Bool) :
    frameRuns (List.replicate n true ++ false :: r) =
      delimit (bitEncode (List.replicate n true)) ++ frameRuns r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    change [true, true, true, true, true, false] ++
      frameRuns (List.replicate n true ++ false :: r) = _
    rw [ih, PolyRaw.encode_cons]
    rfl

private def edgeRuns (es : List (ℕ × ℕ)) : List (List Bool) :=
  es.flatMap fun (u, v) => [List.replicate u true, List.replicate v true]

private theorem frameRuns_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    frameRuns (encodeE n es) = bitEncode (List.replicate n true :: edgeRuns es) := by
  rw [encodeE_eq, frameRuns_cons, PolyRaw.encode_cons]
  congr 1
  induction es with
  | nil => rfl
  | cons uv es ih =>
    obtain ⟨u, v⟩ := uv
    have he : edgeBits ((u, v) :: es) = List.replicate u true ++ false ::
        (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [he, frameRuns_cons, frameRuns_cons, ih]
    rfl

private theorem length_edgeRuns (es : List (ℕ × ℕ)) : (edgeRuns es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons uv es ih =>
    change (edgeRuns es).length + 1 + 1 = 2 * (es.length + 1)
    omega

private theorem getD_edgeRuns (es : List (ℕ × ℕ)) (i : ℕ) :
    ((edgeRuns es).getD (2 * i) [], (edgeRuns es).getD (2 * i + 1) []) =
      (List.replicate (es.getD i (0, 0)).1 true, List.replicate (es.getD i (0, 0)).2 true) := by
  induction es generalizing i with
  | nil => simp [edgeRuns]
  | cons uv es ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hk]
      exact ih k

private abbrev GraphData := List Bool × List (ℕ × ℕ)

private def graphData (l : List (List Bool)) : GraphData :=
  (l.getD 0 [], (List.range (l.length / 2)).map fun k =>
    ((l.getD (2 * k + 1) []).length, (l.getD (2 * k + 2) []).length))

private theorem graphData_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    graphData (List.replicate n true :: edgeRuns es) = (List.replicate n true, es) := by
  apply Prod.ext
  · rfl
  change (List.range (((edgeRuns es).length + 1) / 2)).map (fun k =>
      ((edgeRuns es).getD (2 * k) [] |>.length,
        (edgeRuns es).getD (2 * k + 1) [] |>.length)) = es
  rw [length_edgeRuns, (by omega : (2 * es.length + 1) / 2 = es.length)]
  calc
    _ = (List.range es.length).map (fun k => es.getD k (0, 0)) := by
      apply List.map_congr_left
      intro k _
      have h := congrArg (fun uv : List Bool × List Bool => (uv.1.length, uv.2.length))
        (getD_edgeRuns es k)
      simpa using h
    _ = es := Cslib.Complexity.Karp.EmitClique.map_getD_range es (0, 0)

private theorem polyGraphData : PolyRaw graphData := by
  let R := List (List Bool)
  have hn : PolyRaw (fun l : R => l.length / 2) :=
    PolyRaw.length.natDiv (PolyRaw.const 2)
  have hr : PolyRaw (fun l : R => List.range (l.length / 2)) :=
    PolyRaw.range hn Polynomial.X fun l => by
      rw [Polynomial.eval_X]
      exact (Nat.div_le_self _ _).trans (PolyRaw.length_le_encode_list l)
  have hi : PolyRaw (fun p : R × ℕ => 2 * p.2) :=
    (PolyRaw.const 2).natMul PolyRaw.snd
  have hd {f : R × ℕ → ℕ} (hf : PolyRaw f) :
      PolyRaw (fun p : R × ℕ => (p.1.getD (f p) []).length) :=
    ((PolyRaw.fst.pair hf).comp (polyGetD [])).comp PolyRaw.length
  exact ((PolyRaw.id.pair (PolyRaw.const 0)).comp (polyGetD [])).pair
    (PolyRaw.listMap hr ((hd (hi.natAdd (PolyRaw.const 1))).pair
      (hd (hi.natAdd (PolyRaw.const 2)))))

private def readGraph (x : List Bool) : GraphData :=
  (bitDecode (α := List (List Bool)) (frameRuns x)).elim ([], []) graphData

private theorem polyReadGraph : IsPolyTime readGraph :=
  (polyScan _ _ () : IsPolyTime frameRuns).comp
    (PolyRaw.decodeElim (polyCanonical_list
      (polyCanonical_list polyCanonical_bool))
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyGraphData ([], []))

private theorem readGraph_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph (encodeE n es) = (List.replicate n true, es) := by
  simp [readGraph, frameRuns_graph, graphData_eq]

private def graphSource (a : GraphData) : Source :=
  ((4 * a.1.length + 1) * a.2.length, colorTriples a.1.length a.2)

private theorem polyGraphSource : PolyRaw graphSource := by
  have hN : PolyRaw (fun a : GraphData => a.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hM : PolyRaw (fun a : GraphData => a.2.length) := PolyRaw.snd.comp PolyRaw.length
  have hEr : PolyRaw (fun a : GraphData => List.range a.2.length) :=
    PolyRaw.snd.comp PolyRaw.rangeLength
  have hVr : PolyRaw (fun a : GraphData => List.range a.1.length) :=
    PolyRaw.fst.comp PolyRaw.rangeLength
  let F := GraphData × ℕ
  let G := (GraphData × ℕ) × ℕ
  have hFbase : PolyRaw (fun p : F =>
      3 * p.1.1.length * p.1.2.length + p.2 * (p.1.1.length + 1)) :=
    (((PolyRaw.const 3).natMul (PolyRaw.fst.comp hN)).natMul (PolyRaw.fst.comp hM)).natAdd
      (PolyRaw.snd.natMul ((PolyRaw.fst.comp hN).comp PolyRaw.succ))
  have hn : PolyRaw (fun p : G => p.1.1.1.length) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp hN
  have hm : PolyRaw (fun p : G => p.1.1.2.length) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp hM
  have hv : PolyRaw (fun p : G => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have he : PolyRaw (fun p : G => p.2) := PolyRaw.snd
  have hbase : PolyRaw (fun p : G =>
      3 * p.1.1.1.length * p.1.1.2.length + p.2 * (p.1.1.1.length + 1)) :=
    ((PolyRaw.fst.comp PolyRaw.fst).pair he).comp hFbase
  have hindex (c : ℕ) : PolyRaw (fun p : G => 3 * (p.2 * p.1.1.1.length + p.1.2) + c) :=
    ((PolyRaw.const 3).natMul ((he.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
  have hgrid {f : GraphData → ℕ → ℕ → Triple}
      (hf : PolyRaw (fun p : G => f p.1.1 p.1.2 p.2)) :
      PolyRaw (fun a => (List.range a.1.length).flatMap fun v =>
        (List.range a.2.length).map (f a v)) :=
    PolyRaw.listFlatMap hVr (PolyRaw.listMap (PolyRaw.fst.comp hEr) hf)
  have hfree (c : ℕ) :
      PolyRaw (fun a : GraphData => freeTriples a.1.length a.2.length c) :=
    PolyRaw.listMap hEr
      ((hFbase.natAdd (PolyRaw.const 2)).pair
        ((hFbase.natAdd (PolyRaw.const c)).pair (hFbase.natAdd (PolyRaw.fst.comp hN))))
  have hpass (c : ℕ) :
      PolyRaw (fun a : GraphData => passTriples a.1.length a.2.length c) :=
    hgrid ((hindex c).pair ((hindex c).pair (hbase.natAdd hv)))
  have habsorb (c : ℕ) :
      PolyRaw (fun a : GraphData => absorbTriples a.1.length a.2.length c) := by
    have hnext := polyMod (he.comp PolyRaw.succ) hm
    have h := ((PolyRaw.const 3).natMul ((hnext.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
    exact hgrid ((hindex c).pair (h.pair (hindex c)))
  have hport (c : ℕ) : PolyRaw (fun a : GraphData => portTriples a.1.length a.2 c) := by
    have hes : PolyRaw (fun p : G => p.1.1.2) :=
      (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.snd
    have huv := (hes.pair he).comp (polyGetD (0, 0))
    have hu := huv.comp PolyRaw.fst
    have hw := huv.comp PolyRaw.snd
    have hi {f : G → ℕ} (hf : PolyRaw f) :
        PolyRaw (fun p => if f p < p.1.2 then (1 : ℕ) else 0) :=
      (PolyRaw.ite (polyLt hf hv) (PolyRaw.const 1) (PolyRaw.const 0)).congr fun p => by simp
    have hd := (hv.natSub (hi hu)).natSub (hi hw)
    have hb := (hbase.natAdd (PolyRaw.const 3)).natAdd hd
    exact hgrid (polyIfEq hv hu
      (hbase.pair ((hbase.natAdd (PolyRaw.const c)).pair (hindex c)))
      (polyIfEq hv hw
        ((hbase.natAdd (PolyRaw.const 1)).pair
          ((hbase.natAdd (PolyRaw.const c)).pair (hindex c)))
        (hb.pair (hb.pair (hindex c)))))
  let colors {f : GraphData → List Triple} (hf : PolyRaw f)
      {g : GraphData → List Triple} (hg : PolyRaw g)
      {h : GraphData → List Triple} (hh : PolyRaw h) := (hf.append hg).append hh
  have ht := (((colors (hfree 0) (hfree 1) (hfree 2)).append
    (colors (hpass 0) (hpass 1) (hpass 2))).append
    (colors (habsorb 0) (habsorb 1) (habsorb 2))).append
    (colors (hport 0) (hport 1) (hport 2))
  exact ((((PolyRaw.const 4).natMul hN).comp PolyRaw.succ).natMul hM).pair ht

private def satToMatching (x : List Bool) : List Bool :=
  bitEncode (reduceMatching (graphSource (readGraph (reduceCol x))))

private theorem polySatToMatching : IsPolyTime satToMatching :=
  isPolyTime_reduceCol.comp (polyReadGraph.comp
    (polyGraphSource.isPolyTime.comp (polyReduceMatching.isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode)))

private theorem graphReduction_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      numericalMatchingWithTargetSumsDec
        (bitEncode (reduceMatching (graphSource (readGraph (encodeE n es))))) := by
  rw [readGraph_encode, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [graphSource, List.length_replicate, numericalMatchingWithTargetSumsDec,
    bitDecode_bitEncode, decide_eq_true_eq, reduceMatching_correct]
  rw [← colorable_iff_threeDM n es hn hm he]
  exact ⟨And.right, fun hc => ⟨fun e h => ⟨(he e h).1, (he e h).2.1⟩, hc⟩⟩

private theorem satToMatching_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = numericalMatchingWithTargetSumsDec (satToMatching x) := by
  rw [satDec_eq_col3Dec_reduceCol, satToMatching]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [reduceCol, hd, noCol]
    exact graphReduction_correct 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
      (by decide) (by decide) (by decide)
  | some φ =>
    simp only [reduceCol, hd, toCol]
    have hg := colGood_colSt φ
    apply graphReduction_correct _ _ hg.three_le
    · exact List.length_pos_iff.mpr
        (List.ne_nil_of_mem (List.mem_reverse.mpr hg.palette.1))
    · exact fun e he => hg.em_lt e (List.mem_reverse.mp he)

private theorem satReduction :
    Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec numericalMatchingWithTargetSumsDec :=
  ⟨satToMatching, polySatToMatching, satToMatching_correct⟩

-- A loose bound suffices here, even if the graph is malformed.
private theorem coordinate_bound (n : ℕ) (es : List (ℕ × ℕ)) {t : Triple}
    (ht : t ∈ colorTriples n es) (j : ℕ) : coord t j ≤ (4 * n + 1) * es.length + 3 := by
  let m := es.length
  let good (t : Triple) := coord t j ≤ (4 * n + 1) * m + 3
  have block (e : ℕ) (he : e < m) :
      3 * n * m + e * (n + 1) + n ≤ (4 * n + 1) * m := by
    nlinarith [Nat.mul_le_mul_right (n + 1) he]
  have grid (e v : ℕ) (he : e < m) (hv : v < n) : 3 * (e * n + v) ≤ (4 * n + 1) * m := by
    nlinarith [Nat.mul_le_mul_right n he]
  have all (c : ℕ) (hc : c ≤ 2) :
      (∀ u ∈ freeTriples n m c, good u) ∧ (∀ u ∈ passTriples n m c, good u) ∧
      (∀ u ∈ absorbTriples n m c, good u) ∧ ∀ u ∈ portTriples n es c, good u := by
    simp only [freeTriples, passTriples, absorbTriples, portTriples, List.forall_mem_flatMap,
      List.forall_mem_map, List.mem_range, show es.length = m from rfl]
    refine ⟨fun e he => ?_, fun v hv e he => ?_, fun v hv e he => ?_, fun v hv e he => ?_⟩
    · have := block e he
      simp only [good, coord]; split_ifs <;> omega
    · have := block e he
      have := grid e v he hv
      simp only [good, coord]; split_ifs <;> omega
    · have := grid e v he hv
      have := grid ((e + 1) % m) v (Nat.mod_lt _ (by omega)) hv
      simp only [good, coord]; split_ifs <;> omega
    · have := block e he
      have := grid e v he hv
      split_ifs <;> simp only [good, coord, dummyRank] <;> split_ifs <;> omega
  have h : ∀ u ∈ colorTriples n es, good u := by
    simp only [colorTriples, List.forall_mem_append]
    have h0 := all 0 (by decide)
    have h1 := all 1 (by decide)
    have h2 := all 2 (by decide)
    exact ⟨⟨⟨⟨⟨h0.1, h1.1⟩, h2.1⟩, ⟨⟨h0.2.1, h1.2.1⟩, h2.2.1⟩⟩,
      ⟨⟨h0.2.2.1, h1.2.2.1⟩, h2.2.2.1⟩⟩, ⟨⟨h0.2.2.2, h1.2.2.2⟩, h2.2.2.2⟩⟩
  exact h t ht

/-- **SAT reduces to bounded numerical matching.** The polynomial-time map outputs three lists
of equal length `p` with entries at most `128 (p + 1)²`. On every bit string SAT accepts exactly
when the two permutations realize the target sums. -/
public theorem satToBoundedMatching :
    ∃ f : List Bool → NumericalMatchingWithTargetSumsInstance, IsPolyTime f ∧
      ∀ x, let a := f x
           a.2.1.length = a.1.length ∧ a.2.2.length = a.1.length ∧
           (∀ v ∈ a.1 ++ a.2.1 ++ a.2.2, v ≤ 128 * (a.1.length + 1) ^ 2) ∧
           (Cslib.CookLevin.satDec x = true ↔ NumericalMatchingWithTargetSumsFeasible a) := by
  let bad : NumericalMatchingWithTargetSumsInstance := ([1], [1], [1])
  have hmap := PolyRaw.ite polyCoversCheck polyMatchInstance (PolyRaw.const bad)
  refine ⟨_, isPolyTime_reduceCol.comp (polyReadGraph.comp (polyGraphSource.comp hmap).isPolyTime),
    fun x => ?_⟩
  rw [satToMatching_correct, satToMatching]
  let g := readGraph (reduceCol x)
  let a := graphSource g
  simp only [Function.comp_apply, numericalMatchingWithTargetSumsDec, bitDecode_bitEncode,
    decide_eq_true_eq, reduceMatching]
  by_cases h : coversCheck a = true
  · simp only [show coversCheck (graphSource (readGraph (reduceCol x))) = true from h, ↓reduceIte]
    have hw := matchInstance_wf a.1 a.2
    refine ⟨hw.1, hw.2.1, ?_, and_iff_right hw⟩
    have hq := ((coversCheck_iff a).mp h).1
    have bound (k : Fin (3 * a.2.length)) :
        labelAt a.2 (k.val / 3) (k.val % 3) ≤ 3 * a.2.length + 11 := by
      have hk : k.val / 3 < a.2.length := by omega
      have he := coordinate_bound g.1.length g.2 (List.getElem_mem (l := a.2) hk) (k.val % 3)
      change coord a.2[k.val / 3] (k.val % 3) ≤ a.1 + 3 at he
      rw [labelAt, coordAt, List.getD_eq_getElem _ _ hk]
      omega
    change ∀ v ∈ (matchInstance a.1 a.2).1 ++ (matchInstance a.1 a.2).2.1 ++
      (matchInstance a.1 a.2).2.2, v ≤ 128 * ((matchInstance a.1 a.2).1.length + 1) ^ 2
    simp only [matchInstance, tabulate, List.length_ofFn, List.forall_mem_append, List.mem_ofFn,
      token]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro _ ⟨k, rfl⟩ <;> have hb := bound k
    all_goals
      have hm := Nat.mod_lt k.val (by decide : 0 < 3)
      try split_ifs
      all_goals nlinarith [Nat.mul_le_mul_left (a.2.length + 1) hb, k.isLt,
        Nat.mul_le_mul_left (a.2.length + 1) hm, Nat.div_le_self k.val 3]
  · have hn : ¬NumericalMatchingWithTargetSumsFeasible bad := by
      rintro ⟨σ, τ, he⟩
      have hh := he 0
      have h0 (i : Fin bad.1.length) : i = 0 := by
        have hi : i.val < 1 := i.isLt
        exact Fin.ext (show i.val = 0 by omega)
      rw [h0 (σ 0), h0 (τ 0)] at hh
      exact absurd hh (by decide)
    simpa [show coversCheck (graphSource (readGraph (reduceCol x))) ≠ true from h,
      WellFormed, bad] using hn

/-- **NUMERICAL MATCHING WITH TARGET SUMS is NP-complete.** Source: Garey and Johnson (1979),
[SP17]. -/
public theorem numericalMatchingWithTargetSums_npComplete :
    numericalMatchingWithTargetSumsDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L numericalMatchingWithTargetSumsDec
    := by
  refine ⟨memNP, fun L hL => ?_⟩
  obtain ⟨f, hf, he⟩ :=
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 L hL
  obtain ⟨g, hg, hge⟩ := satReduction
  exact ⟨g ∘ f, hf.comp hg, fun x => (he x).trans (hge (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums
