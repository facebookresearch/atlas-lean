/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Certificate
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time verification of binary quadratic certificates

Products and sums act on pairs of unsigned parts. No transition computes the lifted endpoint:
the checks on two adjacent rows only involve the fields given in those rows. The final decoding
step follows `CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2MemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def Signed {α : Type} [BitstringEncoding α] (f : α → ℤ) : Prop :=
  ∃ u v : α → ℕ, PolyRaw u ∧ PolyRaw v ∧ ∀ a, f a = (u a : ℤ) - v a

private def Test {α : Type} [BitstringEncoding α] (p : α → Prop) : Prop :=
  PolyRaw fun a => @decide (p a) (Classical.propDecidable _)

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
variable {f g : α → ℤ} {P Q : α → Prop}

private theorem Test.congr (hp : Test P) (h : ∀ x, P x ↔ Q x) : Test Q := by
  rwa [show Q = P from funext fun x => propext (h x).symm]

private theorem Test.and (hp : Test P) (hq : Test Q) : Test fun x => P x ∧ Q x := by
  unfold Test at *
  exact (PolyRaw.boolOp (· && ·) hp hq).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem Test.or (hp : Test P) (hq : Test Q) : Test fun x => P x ∨ Q x := by
  unfold Test at *
  exact (PolyRaw.boolOp (· || ·) hp hq).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem Test.not (hp : Test P) : Test fun x => ¬P x := by
  unfold Test at *
  exact (PolyRaw.boolOp (fun a _ => !a) hp hp).congr fun x => by rw [Bool.eq_iff_iff]; simp

private theorem Test.all {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Test fun q : α × β => p q.1 q.2) : Test fun x => ∀ y ∈ l x, p x y := by
  classical
  unfold Test at *
  have h := PolyRaw.listFlatMap (f := fun x y => if decide (p x y) then [] else [(0 : ℕ)]) hl
    (PolyRaw.ite hp PolyRaw.nil (PolyRaw.const [0]))
  refine ((PolyRaw.pair (h.comp PolyRaw.length) (PolyRaw.const 0)).comp PolyRaw.natEq).congr
    fun x => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp

private theorem Signed.const (c : ℤ) : Signed fun _ : α => c :=
  ⟨_, _, PolyRaw.const c.toNat, PolyRaw.const (-c).toNat, fun _ => by dsimp; omega⟩

private theorem Signed.nat {n : α → ℕ} (hn : PolyRaw n) : Signed fun x => n x :=
  ⟨_, _, hn, PolyRaw.const 0, fun _ => by simp⟩

private theorem Signed.read {a : α → ℕ × ℕ} (ha : PolyRaw a) : Signed fun x => intOf (a x) :=
  ⟨_, _, ha.comp PolyRaw.fst, ha.comp PolyRaw.snd, fun _ => rfl⟩

private theorem Signed.add (hf : Signed f) (hg : Signed g) : Signed fun x => f x + g x := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  obtain ⟨c,d,hc,hd,e'⟩ := hg
  exact ⟨_, _, ha.natAdd hc, hb.natAdd hd, fun x => by dsimp; rw [e, e']; ring⟩

private theorem Signed.sub (hf : Signed f) (hg : Signed g) : Signed fun x => f x - g x := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  obtain ⟨c,d,hc,hd,e'⟩ := hg
  exact ⟨_, _, ha.natAdd hd, hb.natAdd hc, fun x => by dsimp; rw [e, e']; ring⟩

private theorem Signed.mul (hf : Signed f) (hg : Signed g) : Signed fun x => f x * g x := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  obtain ⟨c,d,hc,hd,e'⟩ := hg
  exact ⟨_, _, (ha.natMul hc).natAdd (hb.natMul hd), (ha.natMul hd).natAdd (hb.natMul hc),
    fun x => by dsimp; rw [e, e']; ring⟩

private theorem Signed.pow (hf : Signed f) (n : ℕ) : Signed fun x => f x ^ n := by
  induction n with
  | zero => simpa using (Signed.const (α := α) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem Signed.natAbs (hf : Signed f) : PolyRaw fun x => (f x).natAbs := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  exact ((ha.natSub hb).natAdd (hb.natSub ha)).congr fun x => by rw [e]; omega

private theorem Signed.abs (hf : Signed f) : Signed fun x => |f x| := by
  simpa only [Int.natCast_natAbs] using Signed.nat hf.natAbs

private theorem Signed.eq (hf : Signed f) (hg : Signed g) : Test fun x => f x = g x := by
  obtain ⟨a,b,ha,hb,e⟩ := hf.sub hg
  exact ((ha.pair hb).comp PolyRaw.natEq).congr fun x => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have eh := e x
    dsimp at eh
    omega

private theorem Signed.lt (hf : Signed f) (hg : Signed g) : Test fun x => f x < g x := by
  obtain ⟨a,b,ha,hb,e⟩ := hf.sub hg
  exact ((ha.pair hb).comp PolyRaw.natLt).congr fun x => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have eh := e x
    dsimp at eh
    omega

private theorem Signed.le (hf : Signed f) (hg : Signed g) : Test fun x => f x ≤ g x :=
  (hg.lt hf).not.congr fun _ => not_lt

private theorem Signed.dvd (hf : Signed f) (hg : Signed g) : Test fun x => f x ∣ g x := by
  have h := (hg.natAbs.pair hf.natAbs).comp BinaryNatArith.natMod_raw
  exact ((h.pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun x => by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, Int.natAbs_dvd_natAbs]

-- Only integer comparisons are needed for the sign of an embedding, even when a malformed
-- instance supplies a negative discriminant (whose real square root is zero).
private theorem root_test (a b d : ℤ) :
    (0 ≤ a ∧ (0 ≤ b ∨ d * b ^ 2 ≤ a ^ 2) ∨ 0 ≤ b ∧ a ^ 2 ≤ d * b ^ 2) ↔
      0 ≤ (a : ℝ) + b * Real.sqrt d := by
  have h : (0 ≤ (a : ℝ) ∧ (0 ≤ (b : ℝ) ∨ (d : ℝ) * (b : ℝ) ^ 2 ≤ (a : ℝ) ^ 2) ∨
      0 ≤ (b : ℝ) ∧ (a : ℝ) ^ 2 ≤ (d : ℝ) * (b : ℝ) ^ 2) ↔
      0 ≤ (a : ℝ) + b * Real.sqrt d := by
    rcases le_or_gt (0 : ℝ) d with hd | hd
    · have e : (d : ℝ) * (b : ℝ) ^ 2 = ((b : ℝ) * Real.sqrt d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd, mul_comm]
      rw [e, sq_le_sq, sq_le_sq]
      rcases le_or_gt (0 : ℝ) b with hb | hb
      · rw [abs_of_nonneg (mul_nonneg hb (Real.sqrt_nonneg _))]
        rcases le_or_gt (0 : ℝ) a with ha | ha
        · exact iff_of_true (Or.inl ⟨ha, Or.inl hb⟩)
            (add_nonneg ha (mul_nonneg hb (Real.sqrt_nonneg _)))
        · simp only [ha.not_ge, false_and, false_or, hb, true_and, abs_of_neg ha]
          constructor <;> intro h <;> linarith
      · have he := mul_nonpos_of_nonpos_of_nonneg hb.le (Real.sqrt_nonneg (d : ℝ))
        rw [abs_of_nonpos he]
        rcases le_or_gt (0 : ℝ) a with ha | ha
        · simp only [ha, hb.not_ge, true_and, false_or, false_and, or_false, abs_of_nonneg ha]
          constructor <;> intro h <;> linarith
        · exact iff_of_false (by simp [ha.not_ge, hb.not_ge]) (by linarith)
    · have he := mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg (b : ℝ))
      rw [Real.sqrt_eq_zero_of_nonpos hd.le, mul_zero, add_zero]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact h
        · nlinarith
      · exact fun h => Or.inl ⟨h, Or.inr (he.trans (sq_nonneg _))⟩
  exact_mod_cast h

private theorem test_value {d a b c k : α → ℤ} (hd : Signed d) (ha : Signed a)
    (hb : Signed b) (hc : Signed c) (hk : Signed k) :
    Test fun x => (c x : ℝ) ≤ (k x : ℝ) * value (⟨a x, b x⟩ : ℤ√(d x)) := by
  have hu := (hk.mul ha).sub hc
  have hv := hk.mul hb
  have hz := Signed.const (α := α) 0
  refine ((hz.le hu).and ((hz.le hv).or ((hd.mul (hv.pow 2)).le (hu.pow 2))) |>.or
    ((hz.le hv).and ((hu.pow 2).le (hd.mul (hv.pow 2))))).congr fun x => ?_
  rw [root_test]
  simp only [value, Int.cast_sub, Int.cast_mul]
  constructor <;> intro h <;> linarith

private theorem signed_row {w : α → Block} (hw : PolyRaw w) :
    Signed (fun x => (row (w x)).m) ∧ Signed (fun x => (row (w x)).u) ∧
    Signed (fun x => (row (w x)).r) ∧ Signed (fun x => (row (w x)).n) ∧
    Signed (fun x => (row (w x)).q) ∧ Signed (fun x => (row (w x)).a) ∧
    Signed (fun x => (row (w x)).b) := by
  have h := hw.comp PolyRaw.fst
  have h₁ := h.comp PolyRaw.snd
  have h₂ := h₁.comp PolyRaw.snd
  have h₃ := h₂.comp PolyRaw.snd
  have h₄ := h₃.comp PolyRaw.snd
  exact ⟨Signed.read (h.comp PolyRaw.fst), Signed.read (h₁.comp PolyRaw.fst),
    Signed.read (h₂.comp PolyRaw.fst), Signed.read (h₃.comp PolyRaw.fst),
    Signed.read (h₄.comp PolyRaw.fst), Signed.read (h₄.comp PolyRaw.snd),
    Signed.read (hw.comp PolyRaw.snd)⟩

private theorem test_step {D : α → ℤ} {B : α → ℕ} {s t : α → Block}
    (hd : Signed D) (hB : Signed fun x => (B x : ℤ) ^ 12) (hs : PolyRaw s) (ht : PolyRaw t) :
    Test fun x => Step (B x) (D x) (row (s x)) (row (t x)) := by
  obtain ⟨hm, hu, hr, hn, _, _, _⟩ := signed_row hs
  obtain ⟨hm', hu', hr', hn', hq, ha, hb⟩ := signed_row ht
  have hz := Signed.const (α := α) 0
  have hu₂ := (hu.mul hu).add ((hd.mul hr).mul hr)
  have hr₂ := (hu.mul hr).add (hr.mul hu)
  have hf := (ha.mul ha).sub ((hd.mul hb).mul hb)
  have hreal := ((hu₂.mul ha).add ((hd.mul hr₂).mul hb)).sub (hq.mul hu')
  have him := ((hu₂.mul hb).add (hr₂.mul ha)).sub (hq.mul hr')
  have hcopy := (hm.eq hm').and ((hn.eq hn').and
    ((hm'.dvd (hu.sub hu')).and (hm'.dvd (hr.sub hr'))))
  have hmul := (hm.dvd hreal).and (hm.dvd him)
  have hnorm := ((hn.pow 2).mul hf).eq ((hq.pow 2).mul hn')
  have hg := test_value hd ha hb hq hB
  refine (hcopy.or ((hz.lt hm').and ((hz.lt hq).and ((hm.eq (hq.mul hm')).and
    (hmul.and (hnorm.and hg)))))).congr fun x => ?_
  simp only [Step, matches_iff, Row.rep, Row.factor, sq, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, mul_zero, add_zero, Zsqrtd.norm_def,
    Int.cast_pow, Int.cast_natCast]

private theorem Signed.comp {k : β → α} (hf : Signed f) (hk : PolyRaw k) :
    Signed fun x => f (k x) := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  exact ⟨_, _, hk.comp ha, hk.comp hb, fun x => e (k x)⟩

private theorem test_path {D : α → ℤ} {B : α → ℕ} {s t : α → Block} {xs : α → List Block}
    (hd : Signed D) (hB : Signed fun x => (B x : ℤ) ^ 12)
    (hs : PolyRaw s) (ht : PolyRaw t) (hx : PolyRaw xs) :
    Test fun x => Path (B x) (D x) (row (s x)) ((xs x).map row) (row (t x)) := by
  have hz := ((hs.cons hx).pair (hx.append ht.singleton)).comp PolyRaw.zip
  have hall : Test fun x => ∀ p ∈ (s x :: xs x).zip (xs x ++ [t x]),
      Step (B x) (D x) (row p.1) (row p.2) := by
    exact Test.all (p := fun x p => Step (B x) (D x) (row p.1) (row p.2)) hz
      (test_step (α := α × Block × Block) (B := fun x => B x.1) (D := fun x => D x.1)
        (s := fun x => x.2.1) (t := fun x => x.2.2) (hd.comp PolyRaw.fst) (hB.comp PolyRaw.fst)
        PolyRaw.snd_fst PolyRaw.snd_snd)
  refine hall.congr fun x => ?_
  unfold Path
  rw [← List.map_cons, show (xs x).map row ++ [row (t x)] = (xs x ++ [t x]).map row by simp,
    List.zip_map, List.forall_mem_map]
  rfl

private theorem test_compressed {p : α → Form} {w : α → Certificate}
    (ha : Signed fun x => (p x).a) (hb : Signed fun x => (p x).b)
    (hc : Signed fun x => (p x).c) (hd : Signed fun x => (p x).d)
    (he : Signed fun x => (p x).e) (hf : Signed fun x => (p x).f) (hw : PolyRaw w) :
    Test fun x => Compressed (p x) (w x).2.2.1 (intOf (w x).2.2.2.1) (row (w x).2.2.2.2.1)
      (row (w x).2.2.2.2.2.1) ((w x).2.2.2.2.2.2.map row) := by
  have hw' := hw.comp PolyRaw.snd_snd
  have hH := Signed.nat (hw'.comp PolyRaw.fst)
  have ht := Signed.read (hw'.comp PolyRaw.snd_fst)
  have hrows := hw'.comp PolyRaw.snd_snd
  have hfirst := hrows.comp PolyRaw.fst
  have hlast := hrows.comp PolyRaw.snd_fst
  have hxs := hrows.comp PolyRaw.snd_snd
  obtain ⟨hm, hu, hr, hn, _, _, _⟩ := signed_row hfirst
  obtain ⟨hm', hu', hr', hn', _, _, _⟩ := signed_row hlast
  have hz := Signed.const (α := α) 0
  have h2 := Signed.const (α := α) 2
  have h4 := Signed.const (α := α) 4
  have hD : Signed fun x => (p x).D := (hb.pow 2).sub ((h4.mul ha).mul hc)
  have hE : Signed fun x => (p x).E := (hb.mul hd).sub ((h2.mul ha).mul he)
  have hF : Signed fun x => (p x).F := (hd.pow 2).sub ((h4.mul ha).mul hf)
  have hM := (h2.mul ha).mul hD
  have hN := (hE.pow 2).sub (hD.mul hF)
  have hB : Signed fun x => (((w x).2.2.1 ^ 8 : ℕ) : ℤ) ^ 12 := by
    simp only [Int.natCast_pow]
    exact (hH.pow 8).pow 12
  have hheight : Test fun x => (p x).Height (w x).2.2.1 := by
    refine (((Signed.const 100).le hH).and ((ha.abs.le hH).and ((hb.abs.le hH).and
      ((hc.abs.le hH).and ((hd.abs.le hH).and ((he.abs.le hH).and (hf.abs.le hH))))))).congr
      fun x => ?_
    simp [Form.Height]
  have hat := ha.mul ht
  have hab := ha.mul hb
  have hac := ha.mul hc
  have hsign := ((hz.lt hat).and ((hab.le hz).or (hac.lt hz))).or
    ((hat.lt hz).and ((hab.lt hz).and (hz.lt hac)))
  have ht' := (ht.eq (Signed.const 1)).or (ht.eq (Signed.const (-1)))
  have hdiv := (hD.dvd (hu'.sub hE)).and
    (hM.dvd ((((hD.mul ht).mul hr').sub (hb.mul (hu'.sub hE))).sub (hd.mul hD)))
  have hend : Test fun x => (p x).End (intOf (w x).2.2.2.1)
      (row (w x).2.2.2.2.2.1).u (row (w x).2.2.2.2.2.1).r := by
    refine ((ha.eq hz).not.and ((hc.eq hz).not.and ((hz.lt hD).and (ht'.and
      (hdiv.and hsign))))).congr fun x => ?_
    simp only [Form.End, and_assoc, ne_eq]
  have hstart : Test fun x => Start ((w x).2.2.1 ^ 8) (p x).D (row (w x).2.2.2.2.1) := by
    have hn₀ := ((hu.mul hu).sub ((hD.mul hr).mul hr)).eq hn
    refine ((hz.lt hm).and (hn₀.and (test_value hD hu hr hB (Signed.const 1)))).congr
      fun x => ?_
    simp only [Start, Row.rep, Zsqrtd.norm_def, Int.cast_pow, Int.cast_natCast, Int.cast_one,
      one_mul]
  exact hheight.and (hend.and ((hm'.eq hM.abs).and ((hn'.eq hN).and
    (hstart.and (test_path (B := fun x => (w x).2.2.1 ^ 8) hD hB hfirst hlast hxs)))))

end

private theorem test_accept : Test fun x : BinaryQuadraticDiophantineInstance × Certificate =>
    Accept x.1 x.2 := by
  have hi : PolyRaw fun x : BinaryQuadraticDiophantineInstance × Certificate => x.1 := PolyRaw.fst
  have hw : PolyRaw fun x : BinaryQuadraticDiophantineInstance × Certificate => x.2 := PolyRaw.snd
  have ha := Signed.read (hi.comp PolyRaw.fst)
  have hb := Signed.read (hi.comp PolyRaw.snd_fst)
  have hi' := hi.comp PolyRaw.snd_snd
  have hc := Signed.read (hi'.comp PolyRaw.fst)
  have hd := Signed.read (hi'.comp PolyRaw.snd_fst)
  have he := Signed.read ((hi'.comp PolyRaw.snd_snd).comp PolyRaw.fst)
  have hf := Signed.read ((hi'.comp PolyRaw.snd_snd).comp PolyRaw.snd)
  have hx := Signed.nat (hw.comp PolyRaw.fst)
  have hy := Signed.nat (hw.comp PolyRaw.snd_fst)
  have hv := ((ha.mul (hx.pow 2)).add ((hb.mul hx).mul hy)).add (hc.mul (hy.pow 2))
  have heval := (((hv.add (hd.mul hx)).add (he.mul hy)).add hf).eq (Signed.const 0)
  have h₁ := test_compressed (α := BinaryQuadraticDiophantineInstance × Certificate)
    (p := fun x => form x.1) (w := Prod.snd) ha hb hc hd he hf hw
  have h₂ := test_compressed (α := BinaryQuadraticDiophantineInstance × Certificate)
    (p := fun x => (form x.1).swap) (w := Prod.snd) hc hb ha he hd hf hw
  exact heval.or (h₁.or h₂)

/-- Decode a pair of bitstrings and run the local checks, rejecting a failed decode. -/
@[expose] public noncomputable def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BinaryQuadraticDiophantineInstance × Certificate) (delimit q.1 ++ q.2)).elim
    false fun x => @decide (Accept x.1 x.2) (Classical.propDecidable _)

/-- The verifier is polynomial-time on the raw input and witness. -/
public theorem poly_verify : IsPolyTime verify := by
  have hc : PolyCanonical (BinaryQuadraticDiophantineInstance × Certificate) := by
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  have hd : PolyDecodable (BinaryQuadraticDiophantineInstance × Certificate) := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
      (PolyRaw.decodeElim hc hd test_accept false)) fun q => ?_
  simp only [verify, PolyRaw.encode_prod, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit, StreamScan.unframeBits_encode]

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
