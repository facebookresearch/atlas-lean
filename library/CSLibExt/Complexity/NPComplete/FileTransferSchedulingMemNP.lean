/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FILE TRANSFER SCHEDULING belongs to NP

Source:
E. G. Coffman, Jr., M. R. Garey, D. S. Johnson and A. S. LaPaugh, "Scheduling file transfers",
SIAM Journal on Computing 14(3) (1985), 744-780, doi:10.1137/0214054.
-/
module

public import CSLibExt.Complexity.NPComplete.FileTransferSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# FILE TRANSFER SCHEDULING belongs to NP

A certificate is a list of records, one per file and in the order of the files: a tag, the start
time of the file, and, for each endpoint of the file, a list of the tags of the files incident to
that endpoint that are in transfer at that start time. The check `check i T` asks that the
instance is well formed, that there are as many records as files, that the tags strictly increase,
and that every file ends by `K`, that its two lists are no longer than the port constraints of its
endpoints, and that every file incident to one of its endpoints and in transfer at its start time
has its tag in the list of that endpoint. Times are only added and compared, never enumerated, so
the certificate stays short when `K` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and a
  schedule that meets the port constraints: at a vertex and a time, the files in transfer are all
  in transfer at the latest start among them, which is the start of one of them, and the list of
  that file's record at that vertex holds their distinct tags. A well-formed instance with such a
  schedule `s` passes the certificate whose `k`-th record has tag `k`, start `s k` and the
  positions of the files in transfer at `s k` at each endpoint; on an encoding `x` it has at most
  `16 (|x| + 1)³` bits (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The sums of start times and lengths are compared with binary naturals by
  `polyAddLe`, a bit-serial addition and comparison private to this module, built as the binary
  comparison of `FrameLoop` is.
* `fileTransferScheduling_mem_NP`: FILE TRANSFER SCHEDULING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Comparing a sum of binary naturals with a binary natural

`polyAddLe` tests `a + b ≤ c` for binary naturals. It is private to this module: the bits of `a`,
`b` and `c` are read from the low end, one per step, carrying the sum and remembering whether the
low part of the sum read so far is at most the low part of `c`, as the private comparison of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` reads two numbers. -/

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- The state `delimit a ++ delimit b ++ delimit c ++ [le, carry]` of the comparison of `a + b` with
-- `c`, read from the low bits: the bits of `a`, `b` and `c` still to read, whether the low part of
-- the sum read so far is at most the low part of `c`, and the carry into the next bit.
private def stepA (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  let x := a.headD false
  let y := b.headD false
  let z := c.headD false
  let le := v.headD false
  let cin := v.tail.headD false
  let sum := (x ^^ y) ^^ cin
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [if sum == z then le else z, (x && y) || (cin && (x ^^ y))]))

private theorem add_bit (x y z cin le : Bool) (A B C : ℕ) :
    (x.toNat + 2 * A + (y.toNat + 2 * B) + cin.toNat < z.toNat + 2 * C ∨
        (x.toNat + 2 * A + (y.toNat + 2 * B) + cin.toNat = z.toNat + 2 * C ∧ le = true)) ↔
      (A + B + ((x && y) || (cin && (x ^^ y))).toNat < C ∨
        (A + B + ((x && y) || (cin && (x ^^ y))).toNat = C ∧
          (if ((x ^^ y) ^^ cin) == z then le else z) = true)) := by
  cases x <;> cases y <;> cases z <;> cases cin <;> cases le <;> simp <;> omega

private theorem stepA_iterate : ∀ (k : ℕ) (a b c : List Bool) (le cin : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      stepA^[k + 1] (delimit a ++ (delimit b ++ (delimit c ++ [le, cin]))) =
        delimit [] ++ (delimit [] ++ (delimit [] ++
          [decide (bitsVal a + bitsVal b + cin.toNat < bitsVal c ∨
            (bitsVal a + bitsVal b + cin.toNat = bitsVal c ∧ le = true)), false])) := by
  intro k
  induction k with
  | zero =>
    intro a b c le cin ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    cases cin <;> cases le <;> simp [stepA, bitsVal]
  | succ k ih =>
    intro a b c le cin ha hb hc
    rw [Function.iterate_succ_apply]
    have hs : stepA (delimit a ++ (delimit b ++ (delimit c ++ [le, cin]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [if ((a.headD false ^^ b.headD false) ^^ cin) == c.headD false then le
            else c.headD false,
            (a.headD false && b.headD false) || (cin && (a.headD false ^^ b.headD false))])) := by
      simp [stepA]
    rw [hs, ih _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega), bitsVal_eq a,
      bitsVal_eq b, bitsVal_eq c]
    congr 4
    exact decide_eq_decide.mpr (add_bit _ _ _ _ _ _ _ _).symm

private theorem length_stepA (s : List Bool) : (stepA s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [stepA, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

private theorem polyStepA : IsPolyTime stepA := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := polyHead hF
  have hy := polyHead (hA.comp hF)
  have hz := polyHead ((hA.comp hA).comp hF)
  have hle := polyHead ((hA.comp hA).comp hA)
  have hcin := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hxy := combine (fun p q => p ^^ q) hx hy
  have hsum := combine (fun p q => p ^^ q) hxy hcin
  have heq := combine (fun p q => p == q) hsum hz
  have hnew := polyIteB heq hle hz
  have hcout := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hcin hxy)
  have h := polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (polyAppend (polyBit hnew) (polyBit hcout))))
  convert h using 2 with s
  simp only [stepA, Function.comp_apply, List.singleton_append]

-- The comparison of `normalizeNat a + normalizeNat b` with `normalizeNat c` on
-- `delimit a ++ delimit b ++ c`.
private def addCompare (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) ++
        [true, false]))
  afterFrame (afterFrame (afterFrame (stepA^[(bitEncode t).length + 1] t)))

private theorem polyAddCompare : IsPolyTime addCompare := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN) (polyConst [true, false])))
  have hiter := IsPolyTime.iterate polyStepA 18 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepA t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem bitsVal_normalizeNat (p : List Bool) :
    bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem addCompare_eq (s : List Bool) :
    addCompare s = [decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) ≤
      decodeNat (afterFrame (afterFrame s))), false] := by
  simp only [addCompare]
  rw [stepA_iterate]
  · simp only [afterFrame_delimit, bitsVal_normalizeNat, Bool.toNat_false, add_zero, and_true,
      List.cons.injEq, and_true]
    exact decide_eq_decide.mpr le_iff_lt_or_eq.symm
  all_goals rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

/-- Comparing a sum of two binary naturals with a binary natural is polynomial-time. -/
private theorem polyAddLe {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) := by
  have h := (polyPack ha (polyPack hb hc)).comp (polyHead polyAddCompare)
  simpa [Function.comp_def, addCompare_eq] using h


/-! ### The check on decoded instances -/

private abbrev File := ℕ × ℕ × ℕ
private abbrev Rec := ℕ × ℕ × List ℕ × List ℕ
private abbrev Certificate := List Rec

private def runs (v τ : ℕ) (f : File) (r : Rec) : Bool :=
  (decide (f.1 = v) || decide (f.2.1 = v)) && !decide (τ < r.2.1) && !decide (r.2.1 + f.2.2 ≤ τ)

private theorem runs_iff {v τ : ℕ} {f : File} {r : Rec} :
    runs v τ f r = true ↔ (f.1 = v ∨ f.2.1 = v) ∧ r.2.1 ≤ τ ∧ τ < r.2.1 + f.2.2 := by
  simp [runs, not_lt, not_le, and_assoc]

private def covers (v τ : ℕ) (R : List ℕ) (F : List File) (T : Certificate) : Bool :=
  (F.zip T).all fun p => !runs v τ p.1 p.2 || R.any fun t => decide (t = p.2.1)

private def fileOk (n : ℕ) (f : File) : Bool :=
  decide (f.1 < n) && decide (f.2.1 < n) && !decide (f.1 = f.2.1) && !decide (f.2.2 = 0)

private def recOk (F : List File) (P : List ℕ) (K : ℕ) (T : Certificate) (f : File) (r : Rec) :
    Bool :=
  decide (r.2.1 + f.2.2 ≤ K) && !decide (P.getD f.1 0 < r.2.2.1.length) &&
    !decide (P.getD f.2.1 0 < r.2.2.2.length) &&
    (decide (F.length = T.length) && covers f.1 r.2.1 r.2.2.1 F T) &&
    (decide (F.length = T.length) && covers f.2.1 r.2.1 r.2.2.2 F T)

private def tagsInc : Certificate → Bool
  | a :: b :: T => decide (a.1 < b.1) && tagsInc (b :: T)
  | _ => true

private def wf (i : FileTransferSchedulingInstance) : Bool :=
  i.2.1.all (fileOk i.1) && decide (i.2.2.1.length = i.1) &&
    i.2.2.1.all (fun p => !decide (p = 0)) && !decide (i.2.2.2 = 0)

private def check (i : FileTransferSchedulingInstance) (T : Certificate) : Bool :=
  wf i && (decide (i.2.1.length = T.length) &&
    (i.2.1.zip T).all fun p => recOk i.2.1 i.2.2.1 i.2.2.2 T p.1 p.2) && tagsInc T

private theorem wf_iff {i : FileTransferSchedulingInstance} : wf i = true ↔ WellFormed i := by
  obtain ⟨n, F, P, K⟩ := i
  simp [wf, fileOk, WellFormed, Nat.pos_iff_ne_zero, and_assoc]

private theorem all_zip_getElem {α β : Type} {g : α × β → Bool} {xs : List α} {ys : List β}
    (h : (xs.zip ys).all g = true) (hl : xs.length = ys.length) (k : ℕ) (hk : k < xs.length) :
    g (xs[k], ys[k]'(hl ▸ hk)) = true := by
  have hk' : k < (xs.zip ys).length := by simp; omega
  have := List.all_eq_true.mp h _ (List.getElem_mem hk')
  simpa [List.getElem_zip] using this

private theorem all_zip_of_getElem {α β : Type} {g : α × β → Bool} {xs : List α} {ys : List β}
    (hl : xs.length = ys.length) (h : ∀ k (hk : k < xs.length), g (xs[k], ys[k]'(hl ▸ hk)) = true) :
    (xs.zip ys).all g = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hkx : k < xs.length := by simp at hk; omega
  simpa [List.getElem_zip] using h k hkx

private theorem covers_spec {v τ : ℕ} {R : List ℕ} {F : List File} {T : Certificate}
    (hc : covers v τ R F T = true) (k : ℕ) (hk : k < F.length) (hk' : k < T.length)
    (hrun : runs v τ F[k] T[k] = true) : T[k].1 ∈ R := by
  have hzip : k < (F.zip T).length := by simp [hk, hk']
  have := List.all_eq_true.mp hc _ (List.getElem_mem hzip)
  simp only [List.getElem_zip, hrun, Bool.not_true, Bool.false_or, List.any_eq_true,
    decide_eq_true_eq] at this
  obtain ⟨t, ht, rfl⟩ := this
  exact ht

private theorem covers_of_spec {v τ : ℕ} {R : List ℕ} {F : List File} {T : Certificate}
    (h : ∀ k (hk : k < F.length) (hk' : k < T.length), runs v τ F[k] T[k] = true → T[k].1 ∈ R) :
    covers v τ R F T = true := by
  rw [covers, List.all_eq_true]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hk₁ : k < F.length := by simp at hk; omega
  have hk₂ : k < T.length := by simp at hk; omega
  simp only [List.getElem_zip]
  cases hr : runs v τ F[k] T[k]
  · rfl
  · simpa using h k hk₁ hk₂ hr

private theorem tagsInc_pairwise : ∀ {T : Certificate}, tagsInc T = true →
    T.Pairwise fun a b => a.1 < b.1
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: T, h => by
    simp only [tagsInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := tagsInc_pairwise h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih hc)

private theorem tagsInc_of_getElem : ∀ {T : Certificate},
    (∀ j (hj : j + 1 < T.length), T[j].1 < T[j + 1].1) → tagsInc T = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: T, h => by
    simp only [tagsInc, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h 0 (by simp), tagsInc_of_getElem fun j hj => ?_⟩
    have := h (j + 1) (by simp at hj ⊢; omega)
    simpa only [List.getElem_cons_succ] using this

private theorem tags_inj {T : Certificate} (hpair : T.Pairwise fun a b => a.1 < b.1) (i j : ℕ)
    (hi : i < T.length) (hj : j < T.length) (h : T[i].1 = T[j].1) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hpair i j hi hj hij))
  · exact hij
  · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hpair j i hj hi hij))

private theorem card_le_of_covers {F : List File} {T : Certificate} (hlen : F.length = T.length)
    (hpair : T.Pairwise fun a b => a.1 < b.1) {v τ : ℕ} {R : List ℕ}
    (hc : covers v τ R F T = true) (S : Finset (Fin F.length))
    (hS : ∀ e ∈ S, runs v τ F[e] (T[e.1]'(hlen ▸ e.2)) = true) : S.card ≤ R.length := by
  calc S.card ≤ R.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun e => (T[e.1]'(hlen ▸ e.2)).1) ?_ ?_
        · intro e he
          simpa using covers_spec hc e.1 e.2 (hlen ▸ e.2) (hS e he)
        · intro e _ e' _ heq
          exact Fin.ext (tags_inj hpair _ _ _ _ heq)
    _ ≤ R.length := List.toFinset_card_le R

private theorem recOk_spec {F : List File} {P : List ℕ} {K : ℕ} {T : Certificate} {f : File}
    {r : Rec} (h : recOk F P K T f r = true) :
    r.2.1 + f.2.2 ≤ K ∧ r.2.2.1.length ≤ P.getD f.1 0 ∧ r.2.2.2.length ≤ P.getD f.2.1 0 ∧
      covers f.1 r.2.1 r.2.2.1 F T = true ∧ covers f.2.1 r.2.1 r.2.2.2 F T = true := by
  simp only [recOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2.2, h.2.2⟩

/-- **Soundness.** A passing certificate gives a well-formed instance and a schedule that ends
every file by `K` and meets the port constraints. -/
private theorem check_sound {i : FileTransferSchedulingInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ FileTransferSchedulingFeasible i := by
  obtain ⟨n, F, P, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hwf, hlen, hall⟩, htags⟩ := h
  refine ⟨wf_iff.mp hwf, ?_⟩
  have hpair := tagsInc_pairwise htags
  have hrec : ∀ k (hk : k < F.length), recOk F P K T F[k] (T[k]'(hlen ▸ hk)) = true :=
    fun k hk => all_zip_getElem (g := fun p => recOk F P K T p.1 p.2) hall hlen k hk
  refine ⟨fun e => (T[e.1]'(hlen ▸ e.2)).2.1, fun e => (recOk_spec (hrec e.1 e.2)).1, ?_⟩
  intro v _ t
  set S := Finset.univ.filter fun e : Fin F.length => (F[e].1 = v ∨ F[e].2.1 = v) ∧
    (T[e.1]'(hlen ▸ e.2)).2.1 ≤ t ∧ t < (T[e.1]'(hlen ▸ e.2)).2.1 + F[e].2.2 with hSdef
  by_cases hS : S.Nonempty
  · obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image S (fun e => (T[e.1]'(hlen ▸ e.2)).2.1) hS
    have he₀' := (Finset.mem_filter.mp he₀).2
    obtain ⟨-, hu, hw, hcu, hcw⟩ := recOk_spec (hrec e₀.1 e₀.2)
    -- Every file in transfer at `t` is in transfer at the latest start among them.
    have hrun : ∀ e ∈ S, runs v (T[e₀.1]'(hlen ▸ e₀.2)).2.1 F[e] (T[e.1]'(hlen ▸ e.2)) = true := by
      intro e he
      have he' := (Finset.mem_filter.mp he).2
      exact runs_iff.mpr ⟨he'.1, hmax e he, by have := he₀'.2.1; omega⟩
    rcases he₀'.1 with hv | hv
    · have hv' : F[e₀.1].1 = v := hv
      rw [hv'] at hcu hu
      exact (card_le_of_covers hlen hpair hcu S hrun).trans hu
    · have hv' : F[e₀.1].2.1 = v := hv
      rw [hv'] at hcw hw
      exact (card_le_of_covers hlen hpair hcw S hrun).trans hw
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- The positions of the files incident to `v` in transfer at time `τ` under `s`. -/
private def active (F : List File) (s : Fin F.length → ℕ) (v τ : ℕ) : List ℕ :=
  ((List.finRange F.length).filter fun k =>
    decide ((F[k].1 = v ∨ F[k].2.1 = v) ∧ s k ≤ τ ∧ τ < s k + F[k].2.2)).map Fin.val

private def certificateOf (F : List File) (s : Fin F.length → ℕ) : Certificate :=
  List.ofFn fun e : Fin F.length =>
    (e.1, s e, active F s F[e].1 (s e), active F s F[e].2.1 (s e))

private theorem length_active (F : List File) (s : Fin F.length → ℕ) (v τ : ℕ) :
    (active F s v τ).length = (Finset.univ.filter fun e : Fin F.length =>
      (F[e].1 = v ∨ F[e].2.1 = v) ∧ s e ≤ τ ∧ τ < s e + F[e].2.2).card := by
  rw [active, List.length_map, Fin.univ_def]
  rfl

private theorem mem_active {F : List File} {s : Fin F.length → ℕ} {v τ : ℕ} (k : ℕ)
    (hk : k < F.length) (h : (F[k].1 = v ∨ F[k].2.1 = v) ∧ s ⟨k, hk⟩ ≤ τ ∧
      τ < s ⟨k, hk⟩ + F[k].2.2) : k ∈ active F s v τ := by
  simp only [active, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨⟨k, hk⟩, h, rfl⟩

private theorem getElem_certificateOf {F : List File} {s : Fin F.length → ℕ} (k : ℕ)
    (hk : k < F.length) (hk' : k < (certificateOf F s).length) :
    (certificateOf F s)[k] =
      (k, s ⟨k, hk⟩, active F s F[k].1 (s ⟨k, hk⟩), active F s F[k].2.1 (s ⟨k, hk⟩)) := by
  simp [certificateOf]

/-- **Completeness.** A well-formed instance with a schedule that ends every file by `K` and meets
the port constraints passes the certificate of the schedule. -/
private theorem check_complete {i : FileTransferSchedulingInstance} (hw : WellFormed i)
    {s : Fin i.2.1.length → ℕ} (hK : ∀ e, s e + i.2.1[e].2.2 ≤ i.2.2.2)
    (hport : ∀ v < i.1, ∀ t : ℕ, (Finset.univ.filter fun e : Fin i.2.1.length =>
      (i.2.1[e].1 = v ∨ i.2.1[e].2.1 = v) ∧ s e ≤ t ∧ t < s e + i.2.1[e].2.2).card ≤
        i.2.2.1.getD v 0) :
    check i (certificateOf i.2.1 s) = true := by
  obtain ⟨n, F, P, K⟩ := i
  dsimp only at hK hport s ⊢
  have hlen : F.length = (certificateOf F s).length := by simp [certificateOf]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨wf_iff.mpr hw, hlen, all_zip_of_getElem hlen fun k hk => ?_⟩, ?_⟩
  · have hT := getElem_certificateOf (s := s) k hk (hlen ▸ hk)
    simp only [hT, recOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, decide_eq_true_eq]
    have hu := (hw.1 _ (List.getElem_mem hk)).1
    have hw' := (hw.1 _ (List.getElem_mem hk)).2.1
    have hcov : ∀ v, covers v (s ⟨k, hk⟩) (active F s v (s ⟨k, hk⟩)) F (certificateOf F s) =
        true := by
      intro v
      apply covers_of_spec
      intro k' hk' hk''
      rw [getElem_certificateOf k' hk' hk'', runs_iff]
      exact mem_active k' hk'
    refine ⟨⟨⟨⟨hK ⟨k, hk⟩, ?_⟩, ?_⟩, hlen, hcov _⟩, hlen, hcov _⟩
    · rw [length_active]; exact hport _ hu _
    · rw [length_active]; exact hport _ hw' _
  · apply tagsInc_of_getElem
    intro j hj
    have hj' : j + 1 < F.length := by rw [hlen]; exact hj
    rw [getElem_certificateOf j (by omega), getElem_certificateOf (j + 1) hj']
    omega


/-! ### The check on raw bit strings -/

/-- A raw file `f = delimit u ++ delimit w ++ L` with record `r` is incident to `v` and in transfer
at `τ`, read on the context `c = delimit v ++ delimit τ ++ R`. -/
private def runsRaw (c f r : List Bool) : Bool :=
  (decide (decodeNat (firstFrame f) = decodeNat (firstFrame c)) ||
      decide (decodeNat (firstFrame (afterFrame f)) = decodeNat (firstFrame c))) &&
    !decide (decodeNat (firstFrame (afterFrame c)) < decodeNat (firstFrame (afterFrame r))) &&
    !decide (decodeNat (firstFrame (afterFrame r)) + decodeNat (afterFrame (afterFrame f)) ≤
      decodeNat (firstFrame (afterFrame c)))

/-- Two binary naturals are equal, read on `delimit u ++ v`. -/
private def natEqRaw (u v : List Bool) : Bool :=
  decide (decodeNat v = decodeNat u)

/-- `covers` for one file and its record, read on the context `c = delimit v ++ delimit τ ++ R`. -/
private def coverRaw (c f r : List Bool) : Bool :=
  !runsRaw c f r || anyF natEqRaw (firstFrame r) (afterFrame (afterFrame c))

/-- `recOk`, read on the context `c = delimit K ++ delimit P ++ delimit F ++ T`. -/
private def recOkRaw (c f r : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame r)) + decodeNat (afterFrame (afterFrame f)) ≤
      decodeNat (firstFrame c)) &&
    !frameLt (frameAt (firstFrame f) (firstFrame (afterFrame c)))
      (firstFrame (afterFrame (afterFrame r))) &&
    !frameLt (frameAt (firstFrame (afterFrame f)) (firstFrame (afterFrame c)))
      (afterFrame (afterFrame (afterFrame r))) &&
    all2 coverRaw (delimit (firstFrame f) ++ (delimit (firstFrame (afterFrame r)) ++
      firstFrame (afterFrame (afterFrame r))))
      (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c))) &&
    all2 coverRaw (delimit (firstFrame (afterFrame f)) ++ (delimit (firstFrame (afterFrame r)) ++
      afterFrame (afterFrame (afterFrame r))))
      (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c)))

/-- `fileOk`, read on `delimit N ++ f`. -/
private def fileOkRaw (N f : List Bool) : Bool :=
  decide (decodeNat (firstFrame f) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame f)) < decodeNat N) &&
    !decide (decodeNat (firstFrame f) = decodeNat (firstFrame (afterFrame f))) &&
    !(afterFrame (afterFrame f)).isEmpty

/-- A positive binary natural, read on `delimit c ++ p`. -/
private def posRaw (_c p : List Bool) : Bool :=
  !p.isEmpty

/-- The tag of the record `a` is below that of the record `b`, or `b` is the end marker `[]`. -/
private def tagLtRaw (_c a b : List Bool) : Bool :=
  b.isEmpty || decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  (allF fileOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
      frameCountEq (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
      allF posRaw [] (firstFrame (afterFrame (afterFrame x))) &&
      !(afterFrame (afterFrame (afterFrame x))).isEmpty) &&
    (all2 recOkRaw (delimit (afterFrame (afterFrame (afterFrame x))) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++
        (delimit (firstFrame (afterFrame x)) ++ w))) (firstFrame (afterFrame x)) w) &&
    (w.isEmpty || all2 tagLtRaw [] w (afterFrame w ++ delimit []))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FileTransferSchedulingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq_decide (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have h := (decodeNat_eq_zero_iff (b :: p)).not.mpr (List.cons_ne_nil b p)
    simp [h]

private theorem decodeNat_frameAt {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) (j : List Bool) :
    decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [decodeNat_eq_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
  · change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    simp only [frameAt, hb]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem runsRaw_eq {V S R f r : List Bool} {v τ : ℕ} {file : File} {rec : Rec}
    (hV : decodeNat V = v) (hS : decodeNat S = τ) (hf : bitDecode f = some file)
    (hr : bitDecode r = some rec) :
    runsRaw (delimit V ++ (delimit S ++ R)) f r = runs v τ file rec := by
  obtain ⟨u, w, L⟩ := file
  obtain ⟨t, st, R₁, R₂⟩ := rec
  obtain ⟨hu, hwL⟩ := decode_pair_fields hf
  obtain ⟨hw, hL⟩ := decode_pair_fields hwL
  obtain ⟨-, hsR⟩ := decode_pair_fields hr
  obtain ⟨hst, -⟩ := decode_pair_fields hsR
  simp only [runsRaw, runs, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hu,
    decodeNat_eq_of_decode hw, decodeNat_eq_of_decode hL, decodeNat_eq_of_decode hst, hV, hS]

private theorem coverRaw_eq {V S Rr f r : List Bool} {v τ : ℕ} {R : List ℕ} {file : File}
    {rec : Rec} (hV : decodeNat V = v) (hS : decodeNat S = τ) (hR : bitDecode Rr = some R)
    (hf : bitDecode f = some file) (hr : bitDecode r = some rec) :
    coverRaw (delimit V ++ (delimit S ++ Rr)) f r =
      (!runs v τ file rec || R.any fun t => decide (t = rec.1)) := by
  obtain ⟨t, rest⟩ := rec
  obtain ⟨ht, -⟩ := decode_pair_fields hr
  simp only [coverRaw, runsRaw_eq hV hS hf hr, afterFrame_delimit]
  rw [anyF_decode hR (fun b a hb => by rw [natEqRaw, decodeNat_eq_of_decode hb,
    decodeNat_eq_of_decode ht])]

private theorem all2_cover_eq {V S Rr Fr Tr : List Bool} {v τ : ℕ} {R : List ℕ} {F : List File}
    {T : Certificate} (hV : decodeNat V = v) (hS : decodeNat S = τ) (hR : bitDecode Rr = some R)
    (hF : bitDecode Fr = some F) (hT : bitDecode Tr = some T) :
    all2 coverRaw (delimit V ++ (delimit S ++ Rr)) Fr Tr =
      (decide (F.length = T.length) && covers v τ R F T) := by
  rw [all2_decode hF hT (fun f r file rec hf hr => coverRaw_eq hV hS hR hf hr)]
  rfl

private theorem recOkRaw_eq {Kr Pr Fr Tr f r : List Bool} {K : ℕ} {P : List ℕ} {F : List File}
    {T : Certificate} {file : File} {rec : Rec} (hK : decodeNat Kr = K)
    (hP : bitDecode Pr = some P) (hF : bitDecode Fr = some F) (hT : bitDecode Tr = some T)
    (hf : bitDecode f = some file) (hr : bitDecode r = some rec) :
    recOkRaw (delimit Kr ++ (delimit Pr ++ (delimit Fr ++ Tr))) f r = recOk F P K T file rec := by
  obtain ⟨u, w, L⟩ := file
  obtain ⟨t, st, R₁, R₂⟩ := rec
  obtain ⟨hu, hwL⟩ := decode_pair_fields hf
  obtain ⟨hw, hL⟩ := decode_pair_fields hwL
  obtain ⟨-, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hst, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hR₁, hR₂⟩ := decode_pair_fields hr₂
  simp only [recOkRaw, recOk, firstFrame_delimit, afterFrame_delimit,
    frameLt_decode hR₁, frameLt_decode hR₂, decodeNat_frameAt hP,
    all2_cover_eq (decodeNat_eq_of_decode hu) (decodeNat_eq_of_decode hst) hR₁ hF hT,
    all2_cover_eq (decodeNat_eq_of_decode hw) (decodeNat_eq_of_decode hst) hR₂ hF hT,
    decodeNat_eq_of_decode hst, decodeNat_eq_of_decode hL, decodeNat_eq_of_decode hu,
    decodeNat_eq_of_decode hw, hK]

private theorem fileOkRaw_eq (N f : List Bool) {file : File} (hf : bitDecode f = some file) :
    fileOkRaw N f = fileOk (decodeNat N) file := by
  obtain ⟨u, w, L⟩ := file
  obtain ⟨hu, hwL⟩ := decode_pair_fields hf
  obtain ⟨hw, hL⟩ := decode_pair_fields hwL
  simp only [fileOkRaw, fileOk, isEmpty_eq_decide, decodeNat_eq_of_decode hu,
    decodeNat_eq_of_decode hw, decodeNat_eq_of_decode hL]

private theorem tag_of_decode {b : List Bool} {r : Rec} (h : bitDecode (α := Rec) b = some r) :
    decodeNat (firstFrame b) = r.1 := by
  obtain ⟨t, rest⟩ := r
  exact decodeNat_eq_of_decode (decode_pair_fields h).1

private theorem isEmpty_of_decode {b : List Bool} {r : Rec} (h : bitDecode (α := Rec) b = some r) :
    b.isEmpty = false := by
  obtain ⟨t, rest⟩ := r
  obtain ⟨p, q, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  cases hp : delimit p ++ q with
  | nil =>
    have := congrArg List.length hp
    simp [length_delimit] at this
  | cons _ _ => rfl

private theorem tagLt_zip {bs : List (List Bool)} {T : Certificate}
    (hf : List.Forall₂ (fun b r => bitDecode (α := Rec) b = some r) bs T) :
    ((bs.zip (bs.tail ++ [[]])).all fun p => tagLtRaw [] p.1 p.2) = tagsInc T := by
  induction hf with
  | nil => rfl
  | @cons b r bs T hbr hrest ih =>
    cases hrest with
    | nil => simp [tagLtRaw, tagsInc]
    | @cons b' r' bs' T' hbr' hrest' =>
      have hz : (b :: b' :: bs').zip ((b :: b' :: bs').tail ++ [[]]) =
          (b, b') :: (b' :: bs').zip ((b' :: bs').tail ++ [[]]) := by simp
      rw [hz, List.all_cons, ih]
      simp only [tagsInc, tagLtRaw, isEmpty_of_decode hbr', Bool.false_or, tag_of_decode hbr,
        tag_of_decode hbr']

private theorem tagsRaw_eq {w : List Bool} {T : Certificate} (hw : bitDecode w = some T) :
    (w.isEmpty || all2 tagLtRaw [] w (afterFrame w ++ delimit [])) = tagsInc T := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some T at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases hf with
  | nil => rfl
  | @cons b r bs' T' hbr hrest =>
    have hne : ((b :: bs').map delimit).flatten.isEmpty = false := by
      cases h : delimit b with
      | nil => have := congrArg List.length h; simp [length_delimit] at this
      | cons _ _ => simp [h]
    have hafter : afterFrame ((b :: bs').map delimit).flatten = (bs'.map delimit).flatten := by
      simp [afterFrame_delimit]
    have hys : (bs'.map delimit).flatten ++ delimit [] = ((bs' ++ [[]]).map delimit).flatten := by
      simp
    rw [hne, Bool.false_or, hafter, hys, all2_frames]
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, decide_true,
      Bool.true_and]
    exact tagLt_zip (.cons hbr hrest)

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : FileTransferSchedulingInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨n, F, P, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hF, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hK⟩ := decode_pair_fields hx₂
  simp only [checkRaw, check, wf]
  rw [allF_decode hF (fun f file hf => fileOkRaw_eq _ f hf), frameCountEq_decode hP,
    allF_decode hP (fun p a hp => by rw [posRaw, isEmpty_eq_decide, decodeNat_eq_of_decode hp]),
    all2_decode hF hw (fun f r file rec hf hr =>
      recOkRaw_eq (decodeNat_eq_of_decode hK) hP hF hw hf hr),
    tagsRaw_eq hw, isEmpty_eq_decide, decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hK]

private theorem verify_of_decode {x w : List Bool} {i : FileTransferSchedulingInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := FileTransferSchedulingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On `delimit c ++ delimit x ++ y`: the context, the middle frame and the rest.
  have hc := hF
  have hx := hA.comp hF
  have hy := hA.comp hA
  have hRuns : IsPolyTime fun s => runsRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (combine Bool.or (polyNatEq (hx.comp hF) (hc.comp hF))
        (polyNatEq (hx.comp (hA.comp hF)) (hc.comp hF)))
      (polyNotB (polyNatLt (hc.comp (hA.comp hF)) (hy.comp (hA.comp hF)))))
      (polyNotB (polyAddLe (hy.comp (hA.comp hF)) (hx.comp (hA.comp hA))
        (hc.comp (hA.comp hF))))
  have hNatEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hCover : IsPolyTime fun s => coverRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB hRuns) (polyAnyF hNatEq (hy.comp hF) (hc.comp (hA.comp hA)))
  have hK := hc.comp hF
  have hP := hc.comp (hA.comp hF)
  have hFs := hc.comp ((hA.comp hA).comp hF)
  have hT := hc.comp ((hA.comp hA).comp hA)
  have hu := hx.comp hF
  have hw := hx.comp (hA.comp hF)
  have hL := hx.comp (hA.comp hA)
  have hst := hy.comp (hA.comp hF)
  have hR₁ := hy.comp ((hA.comp hA).comp hF)
  have hR₂ := hy.comp ((hA.comp hA).comp hA)
  have hRec : IsPolyTime fun s => recOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAddLe hst hL hK)
      (polyNotB (polyFrameLt (polyFrameAt hu hP) hR₁)))
      (polyNotB (polyFrameLt (polyFrameAt hw hP) hR₂)))
      (polyAll2 hCover (polyPack hu (polyPack hst hR₁)) hFs hT))
      (polyAll2 hCover (polyPack hw (polyPack hst hR₂)) hFs hT)
  have hFile : IsPolyTime fun s => fileOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) hF) (polyNatLt ((hA.comp hA).comp hF) hF))
      (polyNotB (polyNatEq (hA.comp hF) ((hA.comp hA).comp hF))))
      (polyNotB (((hA.comp hA).comp hA).comp polyIsEmpty))
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    polyNotB (hA.comp polyIsEmpty)
  have hTag : IsPolyTime fun s => tagLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (hy.comp polyIsEmpty) (polyNatLt (hx.comp hF) (hy.comp hF))
  have hN := hX.comp hF
  have hXF := hX.comp (hA.comp hF)
  have hXP := hX.comp ((hA.comp hA).comp hF)
  have hXK := hX.comp ((hA.comp hA).comp hA)
  have hwf := combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hFile hN hXF) (polyFrameCountEq hN hXP)) (polyAllF hPos (polyConst []) hXP))
    (polyNotB (hXK.comp polyIsEmpty))
  have hrecs := polyAll2 hRec (polyPack hXK (polyPack hXP (polyPack hXF hW))) hXF hW
  have htags := combine Bool.or (hW.comp polyIsEmpty)
    (polyAll2 hTag (polyConst []) hW (polyAppend (hW.comp hA) (polyConst (delimit []))))
  exact combine Bool.and (combine Bool.and hwf hrecs) htags

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable FileTransferSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_rec_le (r : Rec) (a b c : ℕ) (ht : r.1.size ≤ a)
    (hs : r.2.1.size ≤ b) (hA : (bitEncode r.2.2.1).length ≤ c)
    (hB : (bitEncode r.2.2.2).length ≤ c) :
    (bitEncode r).length ≤ 2 * a + 2 * b + 3 * c + 3 := by
  obtain ⟨t, st, A, B⟩ := r
  change (delimit (bitEncode t) ++ (delimit (bitEncode st) ++
    (delimit (bitEncode A) ++ bitEncode B))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  dsimp only at ht hs hA hB
  omega

private theorem length_encode_list_le (T : Certificate) (B : ℕ)
    (h : ∀ r ∈ T, (bitEncode r).length ≤ B) : (bitEncode T).length ≤ T.length * (2 * B + 1) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r T ih =>
    have hr := h r (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode r) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_active_le (F : List File) (s : Fin F.length → ℕ) (v τ : ℕ) :
    (active F s v τ).length ≤ F.length := by
  simp only [active, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem lt_of_mem_active {F : List File} {s : Fin F.length → ℕ} {v τ k : ℕ}
    (hk : k ∈ active F s v τ) : k < F.length := by
  simp only [active, List.mem_map] at hk
  obtain ⟨e, -, rfl⟩ := hk
  exact e.2

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of a schedule
that ends every file by `K` is at most `16 (|x| + 1)³` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : FileTransferSchedulingInstance}
    (hx : bitDecode x = some i) {s : Fin i.2.1.length → ℕ}
    (hK : ∀ e, s e + i.2.1[e].2.2 ≤ i.2.2.2) :
    (bitEncode (certificateOf i.2.1 s)).length ≤ 16 * (x.length + 1) ^ 3 := by
  obtain ⟨n, F, P, K⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Fp, r₂, rfl, hFp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Pp, Kp, rfl, -, hKp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  dsimp only at hK ⊢
  have hm : F.length ≤ Fp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hFp
  have hSK : K.size ≤ Kp.length + 1 := decodeNat_eq_of_decode hKp ▸ size_decodeNat_le Kp
  have hM : F.length.size ≤ F.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlist : ∀ A : List ℕ, A.length ≤ F.length → (∀ a ∈ A, a < F.length) →
      (bitEncode A).length ≤ F.length * (2 * F.length.size + 1) := fun A hA ha =>
    (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le A F.length.size
      (fun a h => Nat.size_le_size (ha a h).le)).trans (Nat.mul_le_mul_right _ hA)
  have hrec : ∀ r ∈ certificateOf F s, (bitEncode r).length ≤
      2 * F.length.size + 2 * K.size + 3 * (F.length * (2 * F.length.size + 1)) + 3 := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    have hk' : k < F.length := by simpa [certificateOf] using hk
    rw [getElem_certificateOf k hk' hk]
    apply length_encode_rec_le
    · exact Nat.size_le_size hk'.le
    · exact Nat.size_le_size (show s ⟨k, hk'⟩ ≤ K by have := hK ⟨k, hk'⟩; omega)
    · exact hlist _ (length_active_le _ _ _ _) fun a ha => lt_of_mem_active ha
    · exact hlist _ (length_active_le _ _ _ _) fun a ha => lt_of_mem_active ha
  have hlen : (certificateOf F s).length = F.length := by simp [certificateOf]
  have h := length_encode_list_le _ _ hrec
  rw [hlen] at h
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Fp.length + 1 + (2 * Pp.length + 1 + Kp.length)) with hX
  have hmX : F.length ≤ X := by omega
  have hKX : K.size ≤ X + 1 := by omega
  have hB : 2 * F.length.size + 2 * K.size + 3 * (F.length * (2 * F.length.size + 1)) + 3 ≤
      6 * (X + 1) ^ 2 := by
    have h₁ : F.length * (2 * F.length.size + 1) ≤ X * (2 * X + 1) :=
      Nat.mul_le_mul hmX (by omega)
    nlinarith
  calc (bitEncode (certificateOf F s)).length ≤ _ := h
    _ ≤ X * (2 * (6 * (X + 1) ^ 2) + 1) := Nat.mul_le_mul hmX (by omega)
    _ ≤ 16 * (X + 1) ^ 3 := by nlinarith

/-- **FILE TRANSFER SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem fileTransferScheduling_mem_NP :
    fileTransferSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FileTransferSchedulingInstance) x with
  | none =>
    simp [fileTransferSchedulingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [fileTransferSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hK, hport⟩
      refine ⟨bitEncode (certificateOf i.2.1 s), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hK
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hK hport
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling
