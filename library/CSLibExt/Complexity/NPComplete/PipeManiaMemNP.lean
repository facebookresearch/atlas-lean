/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeManiaDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# PIPE MANIA belongs to NP

The certificate lists the tiles in order, with both visits to a cross. The verifier scans
positions of this list, not a range of size given by the binary target. The multiplicity
bound in `Route` gives a polynomial bound on the certificate even for a large target.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Cell := ℕ × ℕ

private theorem certificate_bound {x : List Bool} {i : PipeManiaInstance} {w : List Cell}
    (hx : bitDecode x = some i) (hw : Route i w) :
    (bitEncode w).length ≤ 2 * x.length ^ 2 * (6 * x.length + 3) := by
  have hr : rows i ≤ x.length := decoded_fst_list_length_le hx
  have hc : cols i ≤ x.length := by
    obtain ⟨p, r, he, hp, _⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    unfold cols
    cases h : i.1 with
    | nil => simp
    | cons a l =>
      rw [h] at hp
      have := decoded_list_length_le (ListChecks.bitDecode_firstFrame_of_bitDecode_eq_cons hp)
      have := length_frames p
      rw [he, List.length_append, length_delimit]
      change a.length ≤ _
      omega
  have ht (v : Cell) (hv : v ∈ w) : v.1 < x.length ∧ v.2 < x.length := by
    obtain ⟨h, k, _⟩ := (hw.2.1 v hv).1
    exact ⟨h.trans_le hr, k.trans_le hc⟩
  have hsize (v : Cell) (hv : v ∈ w) : (bitEncode v).length ≤ 3 * x.length + 1 := by
    obtain ⟨h, k⟩ := ht v hv
    have h₁ := Nat.size_le.mpr (Nat.lt_two_pow_self (n := v.1))
    have h₂ := Nat.size_le.mpr (Nat.lt_two_pow_self (n := v.2))
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  let s := Finset.range x.length ×ˢ Finset.range x.length
  have hm : ∀ v ∈ (w : Multiset Cell), v ∈ s := fun v hv => by
    simpa [s] using ht v hv
  have hl : w.length ≤ 2 * x.length ^ 2 := by
    calc
      w.length = ∑ v ∈ s, w.count v := by
        simpa only [Multiset.coe_count, Multiset.coe_card] using
          (Multiset.sum_count_eq_card hm).symm
      _ ≤ ∑ _v ∈ s, 2 := Finset.sum_le_sum fun v _ => by
        by_cases h : v ∈ w
        · exact hw.2.2.2.2.2.1 v h
        · simp [List.count_eq_zero_of_not_mem h]
      _ = 2 * x.length ^ 2 := by simp [s, sq, mul_comm]
  refine (MinimumEquivalentDigraph.length_encode_list_le w _ hsize).trans ?_
  exact Nat.mul_le_mul hl (by omega)

/-! ## Polynomial-time tests on a decoded instance and route -/

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def Test (P : α → Prop) : Prop :=
  ∃ f : α → Bool, PolyRaw f ∧ ∀ a, f a = true ↔ P a

namespace Test

variable {P Q : α → Prop}

private theorem congr (hp : Test P) (h : ∀ a, P a ↔ Q a) : Test Q := by
  obtain ⟨f, hf, e⟩ := hp
  exact ⟨f, hf, fun a => (e a).trans (h a)⟩

private theorem and (hp : Test P) (hq : Test Q) : Test fun a => P a ∧ Q a := by
  obtain ⟨f, hf, e⟩ := hp
  obtain ⟨g, hg, d⟩ := hq
  exact ⟨_, PolyRaw.boolOp Bool.and hf hg, fun a => by simp [e, d]⟩

private theorem or (hp : Test P) (hq : Test Q) : Test fun a => P a ∨ Q a := by
  obtain ⟨f, hf, e⟩ := hp
  obtain ⟨g, hg, d⟩ := hq
  exact ⟨_, PolyRaw.boolOp Bool.or hf hg, fun a => by simp [e, d]⟩

private theorem neg (hp : Test P) : Test fun a => ¬P a := by
  obtain ⟨f, hf, e⟩ := hp
  refine ⟨_, hf.ite (PolyRaw.const false) (PolyRaw.const true), fun a => ?_⟩
  simp only [← e a]
  cases f a <;> decide

private theorem imp (hp : Test P) (hq : Test Q) : Test fun a => P a → Q a :=
  (hp.neg.or hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem iff (hp : Test P) (hq : Test Q) : Test fun a => P a ↔ Q a :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem eq {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    Test fun a => u a = v a :=
  ⟨_, (hu.pair hv).comp PolyRaw.natEq, fun _ => decide_eq_true_iff⟩

private theorem lt {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    Test fun a => u a < v a :=
  ⟨_, (hu.pair hv).comp PolyRaw.natLt, fun _ => decide_eq_true_iff⟩

private theorem le {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
    Test fun a => u a ≤ v a := (lt hv hu).neg.congr fun _ => not_lt

private theorem same {u v : α → Cell} (hu : PolyRaw u) (hv : PolyRaw v) :
    Test fun a => u a = v a :=
  ((eq (hu.comp .fst) (hv.comp .fst)).and (eq (hu.comp .snd) (hv.comp .snd))).congr
    fun _ => Prod.ext_iff.symm

private theorem all {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (h : Test fun z : α × β => p z.1 z.2) : Test fun a => ∀ b ∈ l a, p a b := by
  obtain ⟨f, hf, e⟩ := h
  have hbad := hl.listFlatMap (f := fun a b => if f (a, b) then [] else [true])
    (hf.ite .nil (.const [true]))
  apply (eq (hbad.comp .length) (.const 0)).congr
  intro a
  rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp [e]

private theorem below {l : α → List β} {p : α → ℕ → Prop} (hl : PolyRaw l)
    (h : Test fun z : α × ℕ => p z.1 z.2) : Test fun a => ∀ k < (l a).length, p a k :=
  (all (p := p) (hl.comp .rangeLength) h).congr fun _ => by simp

end Test

/-- A list lookup with a fixed default is raw polynomial-time if the list and index are,
even when the index is larger than the list length. -/
public theorem polyRaw_getD {l : α → List β} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k)
    (d : β) :
    PolyRaw fun a => (l a).getD (k a) d := by
  obtain ⟨f, hf, e⟩ := ((hl.pair hk).comp .dropTakeOne).append (.const [d])
  refine ⟨_, hf.comp polyFirstFrame, fun a => ?_⟩
  simp only [Function.comp_apply, e, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases (l a).drop (k a) <;> simp [PolyRaw.encode_cons]

private theorem multiplicity {l : α → List Cell} {u : α → Cell} (hl : PolyRaw l)
    (hu : PolyRaw u) : PolyRaw fun a => (l a).count (u a) := by
  obtain ⟨f, hf, e⟩ := Test.same (PolyRaw.snd (α := α) (β := Cell)) (PolyRaw.fst.comp hu)
  have h := hl.listFlatMap (f := fun a b => if f (a, b) then [true] else [])
    (hf.ite (.const [true]) .nil)
  apply (h.comp .length).congr
  intro a
  induction l a with
  | nil => simp
  | cons b t ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.count_cons]
    by_cases hb : b = u a <;> simp [e, hb, Nat.add_comm]

private theorem columns : PolyRaw cols := by
  have B := PolyRaw.fst (α := List (List Bool)) (β := (ℕ × ℕ × ℕ) × ℕ)
  apply ((polyRaw_getD B (.const 0) []).comp .length).congr
  intro i
  unfold cols
  cases i.1 <;> rfl

private theorem free {i : α → PipeManiaInstance} {v : α → Cell}
    (hi : PolyRaw i) (hv : PolyRaw v) : Test fun a => IsFree (i a) (v a) := by
  have B := hi.comp .fst
  have row := polyRaw_getD B (hv.comp .fst) []
  have hh := hi.comp columns
  have val := polyRaw_getD row (hv.comp .snd) true
  exact (Test.lt (hv.comp .fst) (B.comp .length)).and
    ((Test.lt (hv.comp .snd) hh).and
      ⟨_, val.ite (.const false) (.const true), fun a => by simp⟩)

private theorem direction {u v : α → Cell} {d : α → ℕ}
    (hu : PolyRaw u) (hd : PolyRaw d) (hv : PolyRaw v) :
    Test fun a => Toward (u a) (d a) (v a) := by
  have x := hu.comp .fst
  have y := hu.comp .snd
  have r := hv.comp .fst
  have c := hv.comp .snd
  exact ((Test.eq hd (.const 0)).and
    ((Test.eq (r.natAdd (.const 1)) x).and (Test.eq c y))).or
    (((Test.eq hd (.const 1)).and ((Test.eq r x).and (Test.eq c (y.natAdd (.const 1))))).or
    (((Test.eq hd (.const 2)).and ((Test.eq r (x.natAdd (.const 1))).and (Test.eq c y))).or
    ((Test.eq hd (.const 3)).and ((Test.eq r x).and (Test.eq (c.natAdd (.const 1)) y)))))

private theorem neighbors {u v : α → Cell} (hu : PolyRaw u) (hv : PolyRaw v) :
    Test fun a => Adjacent (u a) (v a) := by
  have h := Test.all (p := fun a d => ¬ Toward (u a) d (v a))
    (PolyRaw.const (List.range 4))
    (direction (PolyRaw.fst.comp hu) .snd (PolyRaw.fst.comp hv)).neg
  exact h.neg.congr fun _ => by simp [Adjacent]

private theorem straight {u v w : α → Cell} (hu : PolyRaw u) (hv : PolyRaw v) (hw : PolyRaw w) :
    Test fun a => Straight (u a) (v a) (w a) :=
  ((Test.eq (hu.comp .fst) (hv.comp .fst)).and (Test.eq (hv.comp .fst) (hw.comp .fst))).or
    ((Test.eq (hu.comp .snd) (hv.comp .snd)).and (Test.eq (hv.comp .snd) (hw.comp .snd)))

private theorem start {i : α → PipeManiaInstance} (hi : PolyRaw i) :
    PolyRaw fun a => source (i a) := by
  have s := hi.comp .snd_fst
  exact (s.comp .fst).pair (s.comp .snd_fst)

private theorem valid : Test WellFormed := by
  have B := PolyRaw.fst (α := List (List Bool)) (β := (ℕ × ℕ × ℕ) × ℕ)
  have rectangular := Test.all (p := fun i row => row.length = cols i) B
    (Test.eq (PolyRaw.snd.comp .length) (PolyRaw.fst.comp columns))
  have hOut : PolyRaw outlet := PolyRaw.snd_fst.comp .snd_snd
  exact (Test.lt (.const 0) (B.comp .length)).and ((Test.lt (.const 0) columns).and
    (rectangular.and ((free .id (start .id)).and (Test.lt hOut (.const 4)))))

private abbrev Input := PipeManiaInstance × List Cell

private theorem atTile {p : α → Input} {k : α → ℕ} (hp : PolyRaw p) (hk : PolyRaw k) :
    PolyRaw fun a => tile (p a).1 (p a).2 (k a) :=
  polyRaw_getD ((start (hp.comp .fst)).cons (hp.comp .snd)) hk (0, 0)

private def cross (p : Input) (k j : ℕ) : Prop :=
  let t := tile p.1 p.2
  1 ≤ j → t j = t k → Straight (t (j - 1)) (t j) (t (j + 1)) ∧
    ((t (j - 1)).1 = (t j).1 ↔ (t (k - 1)).1 ≠ (t k).1) ∧
    (k < p.2.length → Straight (t (k - 1)) (t k) (t (k + 1)))

private theorem crossings : Test fun p : Input => ∀ k ≤ p.2.length, ∀ j < k, cross p k j := by
  let r := fun p : Input => (0, 0) :: p.2
  have hr : PolyRaw r := (PolyRaw.const (0, 0)).cons .snd
  have h : Test fun z : Input × ℕ => ∀ j < z.1.2.length, j < z.2 → cross z.1 z.2 j := by
    apply Test.below (PolyRaw.fst.comp .snd)
    have p : PolyRaw (fun z : (Input × ℕ) × ℕ => z.1.1) := PolyRaw.fst.comp .fst
    have k : PolyRaw (fun z : (Input × ℕ) × ℕ => z.1.2) := PolyRaw.fst.comp .snd
    have j := PolyRaw.snd (α := Input × ℕ) (β := ℕ)
    have a := atTile p j
    have b := atTile p k
    have u := atTile p (j.natSub (.const 1))
    have v := atTile p (k.natSub (.const 1))
    have hdir := (Test.eq (u.comp .fst) (a.comp .fst)).iff
      (Test.eq (v.comp .fst) (b.comp .fst)).neg
    exact (Test.lt j k).imp ((Test.le (.const 1) j).imp ((Test.same a b).imp
      ((straight u a (atTile p (j.natAdd (.const 1)))).and (hdir.and
        ((Test.lt k ((p.comp .snd).comp .length)).imp
          (straight v b (atTile p (k.natAdd (.const 1)))))))))
  apply (Test.below (p := fun p k => ∀ j < p.2.length, j < k → cross p k j) hr h).congr
  intro p
  simp only [r, List.length_cons, Nat.lt_succ_iff]
  exact ⟨fun h k hk j hj => h k hk j (hj.trans_le hk) hj, fun h k hk j _ => h k hk j⟩

private theorem steps : Test fun p : Input =>
    (∀ k < p.2.length, Adjacent (tile p.1 p.2 k) (tile p.1 p.2 (k + 1))) ∧
    (∀ k < p.2.length - 1, tile p.1 p.2 k ≠ tile p.1 p.2 (k + 2)) := by
  have p := PolyRaw.fst (α := Input) (β := ℕ)
  have k := PolyRaw.snd (α := Input) (β := ℕ)
  refine Test.and (Test.below .snd ?_) ?_
  · exact neighbors (atTile p k) (atTile p (k.natAdd (.const 1)))
  have hn : Test fun t : Input => ∀ j < t.2.length, j < t.2.length - 1 →
      tile t.1 t.2 j ≠ tile t.1 t.2 (j + 2) := by
    refine Test.below .snd ?_
    exact (Test.lt k ((p.comp (PolyRaw.snd.comp .length)).natSub (.const 1))).imp
      (Test.same (atTile p k) (atTile p (k.natAdd (.const 2)))).neg
  exact hn.congr fun t =>
    ⟨fun h j hj => h j (by omega) hj, fun h j _ => h j⟩

private def checks (p : Input) : Prop :=
  p.2.length = target p.1 ∧
    (∀ v ∈ p.2, IsFree p.1 v ∧ v ≠ source p.1) ∧
    (0 < p.2.length → Toward (source p.1) (outlet p.1) (tile p.1 p.2 1)) ∧
    ((∀ k < p.2.length, Adjacent (tile p.1 p.2 k) (tile p.1 p.2 (k + 1))) ∧
      (∀ k < p.2.length - 1, tile p.1 p.2 k ≠ tile p.1 p.2 (k + 2))) ∧
    (∀ v ∈ p.2, p.2.count v ≤ 2) ∧
    (∀ k ≤ p.2.length, ∀ j < k, cross p k j)

private theorem checks_iff (p : Input) : checks p ↔ Route p.1 p.2 := by
  unfold checks Route cross
  apply and_congr_right
  intro h
  rw [← h, and_assoc (a := ∀ k < p.2.length,
    Adjacent (tile p.1 p.2 k) (tile p.1 p.2 (k + 1)))]

private theorem route_test : Test fun p : Input => Route p.1 p.2 := by
  refine Test.congr (P := checks) ?_ checks_iff
  have i := PolyRaw.fst (α := PipeManiaInstance) (β := List Cell)
  have w := PolyRaw.snd (α := PipeManiaInstance) (β := List Cell)
  have v := PolyRaw.snd (α := Input) (β := Cell)
  have hd : PolyRaw (fun p : Input => outlet p.1) := (i.comp .snd_fst).comp .snd_snd
  have ht : PolyRaw (fun p : Input => target p.1) := i.comp .snd_snd
  unfold checks
  refine (Test.eq (w.comp .length) ht).and (Test.and (Test.all w ?_)
    (Test.and ?_ (steps.and (Test.and (Test.all w ?_) crossings))))
  · exact (free (PolyRaw.fst.comp i) v).and (Test.same v (start (PolyRaw.fst.comp i))).neg
  · exact (Test.lt (.const 0) (w.comp .length)).imp
      (direction (start i) hd (atTile PolyRaw.id (.const 1)))
  · exact Test.le (multiplicity (PolyRaw.fst.comp w) v) (.const 2)

/-- **PIPE MANIA belongs to NP.** The certificate is the list of traversed tiles, counting
both visits to any cross traversed twice. -/
public theorem pipeMania_mem_NP : pipeManiaDec ∈ NP := by
  classical
  obtain ⟨f, hf, spec⟩ := ((show Test fun p : Input => WellFormed p.1 from by
    obtain ⟨g, hg, e⟩ := valid
    exact ⟨_, PolyRaw.fst.comp hg, fun p => e p.1⟩).and route_test)
  have di : PolyDecodable PipeManiaInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have dw : PolyDecodable (List Cell) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cc : PolyCanonical Input :=
    polyCanonical_prod (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  let raw := fun x w : List Bool => (bitDecode (α := Input) (delimit x ++ w)).elim false f
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ PipeManiaFeasible i) (check := fun i w => f (i, w))
    (R := raw) ?_ ?_ di dw (fun hX hW => (polyPack hX hW).comp
      (PolyRaw.decodeElim cc (polyDecodable_prod di dw) hf false))
    (Polynomial.C 2 * Polynomial.X ^ 2 * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) ?_ ?_
  · intro x
    cases h : bitDecode (α := PipeManiaInstance) x <;> simp [pipeManiaDec, h]
  · intro x w i c hx hw
    simp [raw, EnvyFreeAllocation.decode_pair_delimit hx hw]
  · intro i w h
    obtain ⟨hi, hw⟩ := (spec (i, w)).mp h
    exact ⟨hi, w, hw⟩
  · rintro x i hx ⟨hi, w, hw⟩
    exact ⟨w, (spec (i, w)).mpr ⟨hi, hw⟩, by simpa using certificate_bound hx hw⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania
