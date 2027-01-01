/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# MPM flow shop with precedence constraints and total completion time belongs to NP

`multipurposeFlowShopPrecedenceTotalCompletionTime_mem_NP`: `FMPM|prec; p_ij = 1|ΣC_i` belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed PrecedenceWellFormed Prec
  IsMPMFlowShopSchedule IsPrecedenceSchedule completionTime)

private abbrev Instance := MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance

section Encoded

variable {A B D E : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]
  [BitstringEncoding E]

-- The map `g` on bit strings sends every encoding of `a` to an encoding of `f a`.
private def Tracks (g : List Bool → List Bool) (f : A → B) : Prop :=
  ∀ {a : A} {y : List Bool}, bitDecode y = some a → bitDecode (g y) = some (f a)

-- The test `t` on bit strings holds on an encoding of `a` exactly when `P a` does.
private def Recognizes (t : List Bool → Bool) (P : A → Prop) : Prop :=
  ∀ {a : A} {y : List Bool}, bitDecode y = some a → (t y = true ↔ P a)

-- A polynomial-time map on bit strings that tracks `f`.
private abbrev Computes (f : A → B) : Type :=
  {g : List Bool → List Bool // Tracks g f ∧ IsPolyTime g}

-- A polynomial-time test on bit strings that recognizes `P`.
private abbrev Decides (P : A → Prop) : Type :=
  {t : List Bool → Bool // Recognizes t P ∧ IsPolyTime t}

private def Computes.self : Computes fun a : A => a :=
  ⟨id, fun h => h, Cslib.Complexity.isPolyTime_id⟩

private def Computes.const (b : B) : Computes fun _ : A => b :=
  ⟨fun _ => bitEncode b, fun _ => bitDecode_bitEncode b, polyConst _⟩

private def Computes.comp {f : A → B} {g : B → D} (hf : Computes f) (hg : Computes g) :
    Computes fun a => g (f a) :=
  ⟨fun x => hg.1 (hf.1 x), fun h => hg.2.1 (hf.2.1 h), hf.2.2.comp hg.2.2⟩

private def Computes.fst {f : A → B × D} (hf : Computes f) : Computes fun a => (f a).1 :=
  hf.comp ⟨firstFrame, fun h => (decode_pair_fields h).1, polyFirstFrame⟩

private def Computes.snd {f : A → B × D} (hf : Computes f) : Computes fun a => (f a).2 :=
  hf.comp ⟨afterFrame, fun h => (decode_pair_fields h).2, polyAfterFrame⟩

-- A value of the context, read in the context extended by one more component.
private def Computes.up {f : A → B} (h : Computes f) : Computes fun p : A × E => f p.1 :=
  Computes.self.fst.comp h

-- The entry of a computed list at a computed position, or the default past its end.
private def Computes.getD {l : A → List B} {j : A → ℕ} (hl : Computes l) (hj : Computes j)
    (d : B) : Computes fun a => (l a).getD (j a) d := by
  refine ⟨fun x => if frameLt (hj.1 x) (hl.1 x) then frameAt (hj.1 x) (hl.1 x) else bitEncode d,
    fun {a x} h => ?_, polyIte (polyFrameLt hj.2.2 hl.2.2) (polyFrameAt hj.2.2 hl.2.2)
      (polyConst _)⟩
  have hd : decodeNat (hj.1 x) = j a := Option.some.inj (hj.2.1 h)
  dsimp only
  rw [frameLt_decode (hl.2.1 h)]
  by_cases hlt : j a < (l a).length
  · have e := frameAt_decode (hl.2.1 h) (j := hj.1 x) (hd ▸ hlt)
    simp only [hd, hlt, decide_true, ite_true, List.getD_eq_getElem _ _ hlt]
    simpa only [hd] using e
  · simp only [hd, hlt, decide_false, Bool.false_eq_true, ite_false, bitDecode_bitEncode]
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

private def Computes.add {u v : A → ℕ} (hu : Computes u) (hv : Computes v) :
    Computes fun a => u a + v a := by
  refine ⟨fun x => encodeNat (decodeNat (hu.1 x) + decodeNat (hv.1 x)), fun {a x} h => ?_,
    polyEncodeAdd hu.2.2 hv.2.2⟩
  have e₁ : decodeNat (hu.1 x) = u a := Option.some.inj (hu.2.1 h)
  have e₂ : decodeNat (hv.1 x) = v a := Option.some.inj (hv.2.1 h)
  change some (decodeNat (encodeNat _)) = _
  rw [decode_encodeNat, e₁, e₂]

private def Decides.iff {P Q : A → Prop} (hp : Decides P) (e : ∀ a, P a ↔ Q a) : Decides Q :=
  ⟨hp.1, fun h => (hp.2.1 h).trans (e _), hp.2.2⟩

private def Decides.and {P Q : A → Prop} (hp : Decides P) (hq : Decides Q) :
    Decides fun a => P a ∧ Q a :=
  ⟨fun x => hp.1 x && hq.1 x, fun h => by rw [Bool.and_eq_true, hp.2.1 h, hq.2.1 h],
    IsPolyTime.combine _ hp.2.2 hq.2.2⟩

private def Decides.not {P : A → Prop} (hp : Decides P) : Decides fun a => ¬ P a :=
  ⟨fun x => !hp.1 x, fun h => by simp [← hp.2.1 h], polyNotB hp.2.2⟩

private def Decides.or {P Q : A → Prop} (hp : Decides P) (hq : Decides Q) :
    Decides fun a => P a ∨ Q a :=
  (hp.not.and hq.not).not.iff fun _ => by tauto

private def Decides.imp {P Q : A → Prop} (hp : Decides P) (hq : Decides Q) :
    Decides fun a => P a → Q a :=
  (hp.and hq.not).not.iff fun _ => by tauto

-- A relation between two computed values that a polynomial-time test on their bit strings
-- decides.
private def Computes.rel {u : A → B} {v : A → D} {R : B → D → Prop} (hu : Computes u)
    (hv : Computes v) (t : List Bool → List Bool → Bool)
    (ht : ∀ {p q : List Bool → List Bool}, IsPolyTime p → IsPolyTime q →
      IsPolyTime fun x => t (p x) (q x))
    (et : ∀ {y z : List Bool} {b : B} {e : D}, bitDecode y = some b → bitDecode z = some e →
      (t y z = true ↔ R b e)) :
    Decides fun a => R (u a) (v a) :=
  ⟨fun x => t (hu.1 x) (hv.1 x), fun h => et (hu.2.1 h) (hv.2.1 h), ht hu.2.2 hv.2.2⟩

private def Computes.lt {u v : A → ℕ} (hu : Computes u) (hv : Computes v) :
    Decides fun a => u a < v a :=
  hu.rel hv (fun y z => decide (decodeNat y < decodeNat z)) polyNatLt fun hy hz => by
    rw [decide_eq_true_iff, Option.some.inj hy, Option.some.inj hz]

private def Computes.eq {u v : A → ℕ} (hu : Computes u) (hv : Computes v) :
    Decides fun a => u a = v a :=
  hu.rel hv (fun y z => decide (decodeNat y = decodeNat z)) polyNatEq fun hy hz => by
    rw [decide_eq_true_iff, Option.some.inj hy, Option.some.inj hz]

private def Computes.le {u v : A → ℕ} (hu : Computes u) (hv : Computes v) :
    Decides fun a => u a ≤ v a :=
  (hv.lt hu).not.iff fun _ => not_lt

-- A computed position lies inside a computed list.
private def Computes.inRange {j : A → ℕ} {l : A → List B} (hj : Computes j) (hl : Computes l) :
    Decides fun a => j a < (l a).length :=
  hj.rel (R := fun k (e : List B) => k < e.length) hl frameLt polyFrameLt fun hy hz => by
    rw [frameLt_decode hz, decide_eq_true_iff, Option.some.inj hy]

-- A computed list has a computed length.
private def Computes.hasLength {n : A → ℕ} {l : A → List B} (hn : Computes n)
    (hl : Computes l) : Decides fun a => (l a).length = n a :=
  hn.rel (R := fun k (e : List B) => e.length = k) hl frameCountEq polyFrameCountEq fun hy hz => by
    rw [frameCountEq_decode hz, decide_eq_true_iff, Option.some.inj hy]

-- Every element of a computed list satisfies a decided condition.
private def Computes.all {l : A → List B} (hl : Computes l) {P : A × B → Prop}
    (hp : Decides P) : Decides fun a => ∀ b ∈ l a, P (a, b) := by
  refine ⟨fun x => allF (fun c y => hp.1 (delimit c ++ y)) (id x) (hl.1 x), fun {a x} h => ?_,
    polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp hp.2.2) Cslib.Complexity.isPolyTime_id
      hl.2.2⟩
  classical
  dsimp only
  rw [id, allF_decode (Q := fun b => decide (P (a, b))) (hl.2.1 h) fun y b hy => ?_]
  · simp
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hp.2.1 (by simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, h, hy])

-- Some element of a computed list satisfies a decided condition.
private def Computes.any {l : A → List B} (hl : Computes l) {P : A × B → Prop}
    (hp : Decides P) : Decides fun a => ∃ b ∈ l a, P (a, b) := by
  refine ⟨fun x => anyF (fun c y => hp.1 (delimit c ++ y)) (id x) (hl.1 x), fun {a x} h => ?_,
    polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp hp.2.2) Cslib.Complexity.isPolyTime_id
      hl.2.2⟩
  classical
  dsimp only
  rw [id, anyF_decode (Q := fun b => decide (P (a, b))) (hl.2.1 h) fun y b hy => ?_]
  · simp
  · rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hp.2.1 (by simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, h, hy])

end Encoded

/-! ### The checks -/

-- The entry of a table at job `j` and stage `s`, or `0` when missing.
private def entry (T : List (List ℕ)) (j s : ℕ) : ℕ :=
  ((T.getD j []).getD s 0 : ℕ)

-- The list `l` contains exactly the numbers below `n`, in any order and with repetitions.
private def Enumerates (n : ℕ) (l : List ℕ) : Prop :=
  (0 < n → 0 ∈ l) ∧ ∀ s ∈ l, s < n ∧ (s + 1 < n → s + 1 ∈ l)

private theorem Enumerates.mem_iff {n : ℕ} {l : List ℕ} (h : Enumerates n l) (s : ℕ) :
    s ∈ l ↔ s < n :=
  ⟨fun hs => (h.2 s hs).1, Nat.rec (motive := fun k => k < n → k ∈ l) h.1
    (fun k ih hk => (h.2 k (ih (Nat.lt_of_succ_lt hk))).2 hk) s⟩

-- The certificate: the stage count `r`, the job count `n`, the job indices, the stage indices,
-- the start times and the machines by job and stage, the completion times and their running sums.
private abbrev Cert := ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) × List (List ℕ) × List ℕ × List ℕ

private abbrev Data := MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance × Cert

-- The checks on an instance `(m, μ, jobs, prs, K)` and a certificate `(r, n, js, ss, S, A, C, R)`.
private def Accepts (m : ℕ) (μ jobs : List (List ℕ)) (prs : List (ℕ × ℕ)) (K r n : ℕ)
    (js ss : List ℕ)
    (S A : List (List ℕ)) (C R : List ℕ) : Prop :=
  μ.length = r ∧ 0 < r ∧ jobs.length = n ∧ Enumerates r ss ∧ Enumerates n js ∧
  (∀ M ∈ μ, 0 < M.length ∧ ∀ k ∈ M, k < m) ∧
  (∀ s ∈ ss, ∀ t ∈ ss, (∀ k ∈ μ.getD s [], k ∈ μ.getD t []) →
    (∀ k ∈ μ.getD t [], k ∈ μ.getD s []) → s = t) ∧
  (∀ job ∈ jobs, job.length = r ∧ ∀ p ∈ job, p = 1) ∧
  (∀ q ∈ prs, q.1 < n ∧ q.2 < n ∧ q.1 ≠ q.2) ∧
  (∀ q ∈ prs, ∀ q' ∈ prs, q.2 = q'.1 → ∃ q'' ∈ prs, q''.1 = q.1 ∧ q''.2 = q'.2) ∧
  (∀ j ∈ js, ∀ s ∈ ss, entry A j s ∈ μ.getD s [] ∧ entry S j s < C.getD j 0 ∧
    (s + 1 < r → entry S j s < entry S j (s + 1)) ∧
    ∀ j' ∈ js, ∀ s' ∈ ss, entry A j s = entry A j' s' →
      (j = j' ∧ s = s') ∨ entry S j s ≠ entry S j' s') ∧
  (∀ q ∈ prs, ∀ s ∈ ss, C.getD q.1 0 ≤ entry S q.2 s) ∧
  R.getD 0 0 = 0 ∧ (∀ j ∈ js, R.getD (j + 1) 0 = R.getD j 0 + C.getD j 0) ∧ R.getD n 0 ≤ K

private def accepts (z : Data) : Prop :=
  Accepts z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1
    z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2

-- Membership of a computed number in a computed list of numbers.
private def Computes.mem {E : Type} [BitstringEncoding E] {u : E → ℕ} {l : E → List ℕ}
    (hu : Computes u) (hl : Computes l) : Decides fun a => u a ∈ l a :=
  (hl.any (hu.up.eq Computes.self.snd)).iff fun _ => by simp [eq_comm]

private def checkAccepts : Decides accepts := by
  have z := (Computes.self : Computes fun z : Data => z)
  have m := z.fst.fst
  have μ := z.fst.snd.fst
  have jobs := z.fst.snd.snd.fst
  have prs := z.fst.snd.snd.snd.fst
  have K := z.fst.snd.snd.snd.snd
  have r := z.snd.fst
  have n := z.snd.snd.fst
  have js := z.snd.snd.snd.fst
  have ss := z.snd.snd.snd.snd.fst
  have S := z.snd.snd.snd.snd.snd.fst
  have A := z.snd.snd.snd.snd.snd.snd.fst
  have C := z.snd.snd.snd.snd.snd.snd.snd.fst
  have R := z.snd.snd.snd.snd.snd.snd.snd.snd
  -- the element of a list in the extended context, and the context itself
  have top {X : Type} [BitstringEncoding X] : Computes fun p : X × ℕ => p.2 := Computes.self.snd
  have one {X : Type} [BitstringEncoding X] : Computes fun _ : X => (1 : ℕ) := Computes.const 1
  have zero {X : Type} [BitstringEncoding X] : Computes fun _ : X => (0 : ℕ) := Computes.const 0
  -- the index lists
  have enum {lst : Data → List ℕ} {bound : Data → ℕ} (hl : Computes lst) (hb : Computes bound) :
      Decides fun w => Enumerates (bound w) (lst w) :=
    (((zero.lt hb).imp (zero.mem hl)).and (hl.all ((top.lt hb.up).and
      (((top.add one).lt hb.up).imp ((top.add one).mem hl.up))))).iff fun _ => Iff.rfl
  have shape := (r.hasLength μ).and ((zero.lt r).and ((n.hasLength jobs).and
    ((enum ss r).and (enum js n))))
  -- the stage machine sets
  have M : Computes fun p : Data × List ℕ => p.2 := Computes.self.snd
  have stageSets := μ.all ((zero.inRange M).and
    (M.all ((Computes.self.snd : Computes fun p : (Data × List ℕ) × ℕ => p.2).lt m.up.up)))
  have setAt {X : Type} [BitstringEncoding X] {f : X → Data} {s : X → ℕ} (hf : Computes f)
      (hs : Computes s) : Computes fun w => (f w).1.2.1.getD (s w) [] :=
    (hf.fst.snd.fst).getD hs []
  have sub {X : Type} [BitstringEncoding X] {f : X → Data} {s t : X → ℕ} (hf : Computes f)
      (hs : Computes s) (ht : Computes t) :
      Decides fun w => ∀ k ∈ (f w).1.2.1.getD (s w) [], k ∈ (f w).1.2.1.getD (t w) [] :=
    (setAt hf hs).all (top.mem (setAt hf.up ht.up))
  have stageDistinct := ss.all ((ss.up).all (((sub (Computes.self.fst.fst) (Computes.self.fst.snd)
    Computes.self.snd).imp ((sub (Computes.self.fst.fst) Computes.self.snd
      (Computes.self.fst.snd)).imp ((Computes.self.fst.snd).eq Computes.self.snd)))))
  -- the jobs
  have J : Computes fun p : Data × List ℕ => p.2 := Computes.self.snd
  have jobsOk := jobs.all ((r.up.hasLength J).and
    (J.all ((Computes.self.snd : Computes fun p : (Data × List ℕ) × ℕ => p.2).eq one)))
  -- the precedence pairs
  have Q : Computes fun p : Data × (ℕ × ℕ) => p.2 := Computes.self.snd
  have pairsOk := prs.all ((Q.fst.lt n.up).and ((Q.snd.lt n.up).and (Q.fst.eq Q.snd).not))
  have Q₂ : Computes fun p : (Data × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2 := Computes.self.fst.snd
  have Q₂' : Computes fun p : (Data × (ℕ × ℕ)) × (ℕ × ℕ) => p.2 := Computes.self.snd
  have Q₃ : Computes fun p : ((Data × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2 := Computes.self.snd
  have closed := prs.all ((prs.up).all ((Q₂.snd.eq Q₂'.fst).imp ((prs.up.up).any
    ((Q₃.fst.eq Q₂.up.fst).and (Q₃.snd.eq Q₂'.up.snd)))))
  -- the schedule
  have z₂ : Computes fun p : (Data × ℕ) × ℕ => p.1.1 := Computes.self.fst.fst
  have j₂ : Computes fun p : (Data × ℕ) × ℕ => p.1.2 := Computes.self.fst.snd
  have s₂ : Computes fun p : (Data × ℕ) × ℕ => p.2 := Computes.self.snd
  have S₂ := z₂.snd.snd.snd.snd.snd.fst
  have A₂ := z₂.snd.snd.snd.snd.snd.snd.fst
  have C₂ := z₂.snd.snd.snd.snd.snd.snd.snd.fst
  have r₂ := z₂.snd.fst
  have js₂ := z₂.snd.snd.snd.fst
  have ss₂ := z₂.snd.snd.snd.snd.fst
  have z₄ : Computes fun p : (((Data × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1 :=
    Computes.self.fst.fst.fst.fst
  have j₄ : Computes fun p : (((Data × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2 :=
    Computes.self.fst.fst.fst.snd
  have s₄ : Computes fun p : (((Data × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2 := Computes.self.fst.fst.snd
  have j₄' : Computes fun p : (((Data × ℕ) × ℕ) × ℕ) × ℕ => p.1.2 := Computes.self.fst.snd
  have s₄' : Computes fun p : (((Data × ℕ) × ℕ) × ℕ) × ℕ => p.2 := Computes.self.snd
  have S₄ := z₄.snd.snd.snd.snd.snd.fst
  have A₄ := z₄.snd.snd.snd.snd.snd.snd.fst
  have mach₄ := (A₄.getD j₄ []).getD s₄ 0
  have mach₄' := (A₄.getD j₄' []).getD s₄' 0
  have start₄ := (S₄.getD j₄ []).getD s₄ 0
  have start₄' := (S₄.getD j₄' []).getD s₄' 0
  have pairs := js₂.all ((ss₂.up).all ((mach₄.eq mach₄').imp
    (((j₄.eq j₄').and (s₄.eq s₄')).or (start₄.eq start₄').not)))
  have start₂ := (S₂.getD j₂ []).getD s₂ 0
  have ops := (((A₂.getD j₂ []).getD s₂ 0).mem (setAt z₂ s₂)).and ((start₂.lt (C₂.getD j₂ 0)).and
    ((((s₂.add one).lt r₂).imp (start₂.lt ((S₂.getD j₂ []).getD (s₂.add one) 0))).and pairs))
  have schedule := js.all ((ss.up).all ops)
  have zq : Computes fun p : (Data × (ℕ × ℕ)) × ℕ => p.1.1 := Computes.self.fst.fst
  have q₁ : Computes fun p : (Data × (ℕ × ℕ)) × ℕ => p.1.2 := Computes.self.fst.snd
  have Sq := zq.snd.snd.snd.snd.snd.fst
  have Cq := zq.snd.snd.snd.snd.snd.snd.snd.fst
  have order := prs.all ((ss.up).all
    ((Cq.getD q₁.fst 0).le ((Sq.getD q₁.snd []).getD Computes.self.snd 0)))
  -- the running sums
  have Rj := R.up (E := ℕ)
  have Cj := C.up (E := ℕ)
  have sums := (((R.getD zero 0).eq zero).and ((js.all ((Rj.getD (top.add one) 0).eq
    ((Rj.getD top 0).add (Cj.getD top 0)))).and ((R.getD n 0).le K)))
  refine (shape.and (stageSets.and (stageDistinct.and (jobsOk.and (pairsOk.and (closed.and
    (schedule.and (order.and sums)))))))).iff fun w => ?_
  simp only [accepts, Accepts, entry, and_assoc]

/-! ### Reading a schedule from a certificate and conversely -/

-- Running sums that start at `0` and add one completion time per job end at the total.
private theorem running_total {C R js : List ℕ} {n : ℕ} (hjs : Enumerates n js)
    (h0 : R.getD 0 0 = 0) (hs : ∀ j ∈ js, R.getD (j + 1) 0 = R.getD j 0 + C.getD j 0) :
    R.getD n 0 = ∑ j : Fin n, C.getD j 0 := by
  have h : ∀ t ≤ n, R.getD t 0 = ∑ j ∈ Finset.range t, C.getD j 0 := by
    intro t ht
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      rw [hs t ((hjs.mem_iff t).2 (by omega)), ih (by omega), Finset.sum_range_succ]
  rw [h n le_rfl, Fin.sum_univ_eq_sum_range (fun j => C.getD j 0)]

private theorem sound {m : ℕ} {μ jobs : List (List ℕ)} {prs : List (ℕ × ℕ)} {K r n : ℕ}
    {js ss : List ℕ} {S A : List (List ℕ)} {C R : List ℕ}
    (h : Accepts m μ jobs prs K r n js ss S A C R) :
    WellFormed (m, μ, jobs, prs, K) ∧
      MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible (m, μ, jobs, prs, K) := by
  obtain ⟨rfl, hr, rfl, hss, hjs, hM, hinj, hjob, hpr, htr, hsch, hord, hR0, hRs, hRK⟩ := h
  have inS (s : Fin μ.length) : (s : ℕ) ∈ ss := (hss.mem_iff _).2 s.isLt
  have inJ (j : Fin jobs.length) : (j : ℕ) ∈ js := (hjs.mem_iff _).2 j.isLt
  have getμ (s : Fin μ.length) : μ.getD s [] = μ.get s := List.getD_eq_getElem _ _ s.isLt
  have wf : WellFormed (m, μ, jobs, prs, K) := by
    refine ⟨⟨List.ne_nil_of_length_pos hr, fun M hm => (hM M hm).2, ?_⟩,
      fun M hm => List.ne_nil_of_length_pos (hM M hm).1, hjob,
      fun q hq => ⟨(hpr q hq).1, (hpr q hq).2.1⟩, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro s t he
      have hs : (s : ℕ) < μ.length := by simpa using s.isLt
      have ht : (t : ℕ) < μ.length := by simpa using t.isLt
      simp only [List.getElem_map] at he
      have hst (k : ℕ) : k ∈ μ[(s : ℕ)] ↔ k ∈ μ[(t : ℕ)] := by
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp he k
      apply Fin.ext
      apply hinj _ ((hss.mem_iff _).2 hs) _ ((hss.mem_iff _).2 ht)
      · intro k hk
        rw [List.getD_eq_getElem _ _ hs] at hk
        rw [List.getD_eq_getElem _ _ ht]
        exact (hst k).mp hk
      · intro k hk
        rw [List.getD_eq_getElem _ _ ht] at hk
        rw [List.getD_eq_getElem _ _ hs]
        exact (hst k).mpr hk
    · exact
        { irrefl := fun a ha => (hpr _ ha).2.2 rfl
          trans := fun a b c hab hbc => by
            obtain ⟨q, hq, h₁, h₂⟩ := htr _ hab _ hbc rfl
            change ((a : ℕ), (c : ℕ)) ∈ prs
            rw [← show q = ((a : ℕ), (c : ℕ)) from Prod.ext h₁ h₂]
            exact hq }
  refine ⟨wf, fun j s => entry S j s, fun j s => ⟨entry A j s, (hM _ (List.get_mem μ s)).2 _
    (getμ s ▸ (hsch _ (inJ j) _ (inS s)).1)⟩, ⟨⟨fun j s => getμ s ▸ (hsch _ (inJ j) _ (inS s)).1,
    fun j s hs => (hsch _ (inJ j) _ (inS s)).2.2.1 hs, fun j s j' s' hne he => ?_⟩,
    fun j k hjk s => ?_⟩, ?_⟩
  · have hS := ((hsch _ (inJ j) _ (inS s)).2.2.2 _ (inJ j') _ (inS s')
      (congrArg Fin.val he)).resolve_left fun e => hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hS
  · exact (Finset.sup_le fun t _ => (hsch _ (inJ j) _ (inS t)).2.1).trans (hord _ hjk s (inS s))
  · calc ∑ j, completionTime (fun _ _ => 1) (fun j s => entry S j s) j
        ≤ ∑ j : Fin jobs.length, C.getD j 0 :=
          Finset.sum_le_sum fun j _ => Finset.sup_le fun t _ => (hsch _ (inJ j) _ (inS t)).2.1
      _ = R.getD jobs.length 0 := (running_total hjs hR0 hRs).symm
      _ ≤ K := hRK

private def tab {n r : ℕ} (f : Fin n → Fin r → ℕ) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun s => f j s

-- Reading the table of `f` at numbers `j < n` and `s < r`.
private theorem entry_tab {n r : ℕ} (f : Fin n → Fin r → ℕ) {j s : ℕ} (hj : j < n) (hs : s < r) :
    entry (tab f) j s = f ⟨j, hj⟩ ⟨s, hs⟩ := by
  simp only [entry, tab, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, hs, dite_true,
    Option.getD_some]

-- The completion times of a schedule, and their running sums.
private def totals {n r : ℕ} (σ : Fin n → Fin r → ℕ) : List ℕ :=
  List.ofFn fun j => completionTime (fun _ _ => 1) σ j

private def runs (C : List ℕ) (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun t => ∑ j ∈ Finset.range t, C.getD j 0

private theorem runs_getD (C : List ℕ) {n t : ℕ} (ht : t ≤ n) :
    (runs C n).getD t 0 = ∑ j ∈ Finset.range t, C.getD j 0 := by
  rw [runs, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

private theorem totals_getD {n r : ℕ} (σ : Fin n → Fin r → ℕ) {j : ℕ} (hj : j < n) :
    (totals σ).getD j 0 = completionTime (fun _ _ => 1) σ ⟨j, hj⟩ := by
  simp only [totals, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_true,
    Option.getD_some]

private theorem complete {m : ℕ} {μ jobs : List (List ℕ)} {prs : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (m, μ, jobs, prs, K)) {σ : Fin jobs.length → Fin μ.length → ℕ}
    {a : Fin jobs.length → Fin μ.length → Fin m} (hs : IsPrecedenceSchedule m μ prs σ a)
    (hK : ∑ j, completionTime (fun _ _ => 1) σ j ≤ K) :
    Accepts m μ jobs prs K μ.length jobs.length (List.range jobs.length) (List.range μ.length)
      (tab σ) (tab fun j s => (a j s : ℕ)) (totals σ) (runs (totals σ) jobs.length) := by
  obtain ⟨⟨hne, hk, hnd⟩, hM, hjob, hlt, hso⟩ := hw
  obtain ⟨⟨hmem, hstep, hdis⟩, hprec⟩ := hs
  have enum (n : ℕ) : Enumerates n (List.range n) :=
    ⟨fun h => List.mem_range.2 h, fun s hs => ⟨List.mem_range.1 hs, fun h => List.mem_range.2 h⟩⟩
  have le_sup (j : Fin jobs.length) (s : Fin μ.length) :
      σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  have getμ (s : Fin μ.length) : μ.getD s [] = μ.get s := List.getD_eq_getElem _ _ s.isLt
  refine ⟨rfl, List.length_pos_iff.2 hne, rfl, enum _, enum _,
    fun M hM' => ⟨List.length_pos_iff.2 (hM M hM'), hk M hM'⟩, ?_, hjob, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht h₁ h₂
    have hs' := List.mem_range.1 hs
    have ht' := List.mem_range.1 ht
    rw [List.getD_eq_getElem _ _ hs', List.getD_eq_getElem _ _ ht'] at h₁ h₂
    have he : (μ.map List.toFinset)[s]'(by simpa using hs') =
        (μ.map List.toFinset)[t]'(by simpa using ht') := by
      simp only [List.getElem_map]
      ext k
      simp only [List.mem_toFinset]
      exact ⟨h₁ k, h₂ k⟩
    exact (hnd.getElem_inj_iff).1 he
  · intro q hq
    refine ⟨(hlt q hq).1, (hlt q hq).2, fun e => ?_⟩
    have h := hso.irrefl ⟨q.1, (hlt q hq).1⟩
    refine h (show ((q.1, q.1) : ℕ × ℕ) ∈ prs from ?_)
    rw [show ((q.1, q.1) : ℕ × ℕ) = q from Prod.ext rfl e]
    exact hq
  · intro q hq q' hq' e
    have h := hso.trans ⟨q.1, (hlt q hq).1⟩ ⟨q.2, (hlt q hq).2⟩ ⟨q'.2, (hlt q' hq').2⟩
      (by simpa [Prec] using hq) (by simpa [Prec, e] using hq')
    exact ⟨(q.1, q'.2), by simpa [Prec] using h, rfl, rfl⟩
  · intro j hj s hs
    have hj' := List.mem_range.1 hj
    have hs' := List.mem_range.1 hs
    have ej := entry_tab σ hj' hs'
    have ea := entry_tab (fun j s => (a j s : ℕ)) hj' hs'
    refine ⟨?_, ?_, fun h => ?_, fun j' hj'' s' hs'' he => ?_⟩
    · rw [ea, getμ ⟨s, hs'⟩]
      exact hmem _ _
    · rw [ej, totals_getD σ hj']
      exact le_sup _ _
    · rw [ej, entry_tab σ hj' h]
      exact hstep ⟨j, hj'⟩ ⟨s, hs'⟩ h
    · have hj₂ := List.mem_range.1 hj''
      have hs₂ := List.mem_range.1 hs''
      rw [ea, entry_tab (fun j s => (a j s : ℕ)) hj₂ hs₂] at he
      by_cases hc : j = j' ∧ s = s'
      · exact .inl hc
      · right
        rw [ej, entry_tab σ hj₂ hs₂]
        have hd := hdis ⟨j, hj'⟩ ⟨s, hs'⟩ ⟨j', hj₂⟩ ⟨s', hs₂⟩
          (fun e => hc ⟨congrArg (fun x => (x.1 : ℕ)) e, congrArg (fun x => (x.2 : ℕ)) e⟩)
          (Fin.ext he)
        simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hd
  · intro q hq s hs
    have hs' := List.mem_range.1 hs
    have h := hprec ⟨q.1, (hlt q hq).1⟩ ⟨q.2, (hlt q hq).2⟩ (by simpa [Prec] using hq) ⟨s, hs'⟩
    rw [totals_getD σ (hlt q hq).1, entry_tab σ (hlt q hq).2 hs']
    exact h
  · rw [runs_getD _ (Nat.zero_le _)]
    simp
  · intro j hj
    have hj' := List.mem_range.1 hj
    rw [runs_getD _ hj', runs_getD _ hj'.le, Finset.sum_range_succ]
  · rw [runs_getD _ le_rfl, ← Fin.sum_univ_eq_sum_range (fun j => (totals σ).getD j 0)]
    simpa only [totals_getD, Fin.is_lt, Fin.eta] using hK

/-! ### A cubic bound for the certificate -/

private theorem instance_sizes {x : List Bool} {m : ℕ} {μ jobs : List (List ℕ)}
    {prs : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (m, μ, jobs, prs, K)) :
    m.size ≤ x.length + 1 ∧ μ.length ≤ x.length ∧ jobs.length ≤ x.length ∧
      K.size ≤ x.length + 1 := by
  obtain ⟨p₁, x₁, rfl, h₁, hx₁⟩ := decoded_pair_parts hx
  obtain ⟨p₂, x₂, rfl, h₂, hx₂⟩ := decoded_pair_parts hx₁
  obtain ⟨p₃, x₃, rfl, h₃, hx₃⟩ := decoded_pair_parts hx₂
  obtain ⟨p₄, p₅, rfl, -, h₅⟩ := decoded_pair_parts hx₃
  have hm : m.size ≤ p₁.length + 1 := by
    rw [← (Option.some.inj h₁ : decodeNat p₁ = m)]
    exact MinimumEquivalentDigraph.size_decodeNat_le p₁
  have := decoded_list_length_le h₂
  have := decoded_list_length_le h₃
  have hK : K.size ≤ p₅.length + 1 := by
    rw [← (Option.some.inj h₅ : decodeNat p₅ = K)]
    exact MinimumEquivalentDigraph.size_decodeNat_le p₅
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_bound {x : List Bool} {m : ℕ} {μ jobs : List (List ℕ)}
    {prs : List (ℕ × ℕ)} {K : ℕ} (hx : bitDecode x = some (m, μ, jobs, prs, K))
    {σ : Fin jobs.length → Fin μ.length → ℕ} (a : Fin jobs.length → Fin μ.length → Fin m)
    (hK : ∑ j, completionTime (fun _ _ => 1) σ j ≤ K) :
    (bitEncode ((μ.length, jobs.length, List.range jobs.length, List.range μ.length, tab σ,
      tab (fun j s => (a j s : ℕ)), totals σ, runs (totals σ) jobs.length) : Cert)).length ≤
      80 * (x.length + 1) ^ 3 := by
  obtain ⟨hm, hr, hn, hKs⟩ := instance_sizes hx
  set y := x.length + 1 with hy
  have hy1 : 1 ≤ y := Nat.succ_pos _
  have hsz (k : ℕ) (hk : k ≤ K) : k.size ≤ y := (Nat.size_le_size hk).trans hKs
  have hC (j : Fin jobs.length) : completionTime (fun _ _ => 1) σ j ≤ K :=
    (Finset.single_le_sum (f := fun j => completionTime (fun _ _ => 1) σ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have hσ (j : Fin jobs.length) (s : Fin μ.length) : σ j s ≤ K :=
    ((Nat.le_succ _).trans (Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s))).trans
      (hC j)
  have hlen (k : ℕ) (hk : k ≤ x.length) : (bitEncode k).length ≤ y := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (by omega)
  have hrange (k : ℕ) (hk : k ≤ x.length) : (bitEncode (List.range k)).length ≤ y * (2 * y + 1) :=
    bounded_nat_list_encode_length_le _ y (by simp; omega) fun c hc => by
      simp at hc; omega
  -- A table with one row per job and one entry per stage, each of binary size at most `y`.
  have htab (f : Fin jobs.length → Fin μ.length → ℕ) (hf : ∀ j s, (f j s).size ≤ y) :
      (bitEncode (tab f)).length ≤ y * (2 * (y * (2 * y + 1)) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ (y * (2 * y + 1))
      fun row hrow => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hrow
      refine (list_nat_encode_length_le (List.ofFn fun s => f j s) y fun e he => ?_).trans ?_
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.1 he
        exact hf j s
      · rw [List.length_ofFn]
        exact Nat.mul_le_mul_right _ (by omega)
    · rw [tab, List.length_ofFn]
      exact Nat.mul_le_mul_right _ (by omega)
  have hS := htab σ fun j s => hsz _ (hσ j s)
  have hA := htab (fun j s => (a j s : ℕ)) fun j s => (Nat.size_le_size (a j s).isLt.le).trans hm
  have hT : (bitEncode (totals σ)).length ≤ y * (2 * y + 1) := by
    refine (list_nat_encode_length_le _ y fun e he => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
      exact hsz _ (hC j)
    · rw [totals, List.length_ofFn]
      exact Nat.mul_le_mul_right _ (by omega)
  have hR : (bitEncode (runs (totals σ) jobs.length)).length ≤ (y + 1) * (2 * y + 1) := by
    refine (list_nat_encode_length_le _ y fun e he => ?_).trans ?_
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      refine hsz _ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
        (Nat.le_of_lt_succ (List.mem_range.1 ht))) fun _ _ _ => Nat.zero_le _).trans ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun j => (totals σ).getD j 0)]
      simpa only [totals_getD, Fin.is_lt, Fin.eta] using hK
    · rw [runs, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ (by omega)
  have h₁ := hlen _ hr
  have h₂ := hlen _ hn
  have h₃ := hrange _ hn
  have h₄ := hrange _ hr
  change (delimit (bitEncode μ.length) ++ (delimit (bitEncode jobs.length) ++
    (delimit (bitEncode (List.range jobs.length)) ++ (delimit (bitEncode (List.range μ.length)) ++
    (delimit (bitEncode (tab σ)) ++ (delimit (bitEncode (tab fun j s => (a j s : ℕ))) ++
    (delimit (bitEncode (totals σ)) ++ bitEncode (runs (totals σ) jobs.length)))))))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### The verifier on bit strings -/

-- The verifier accepts a pair of bit strings when the instance and the certificate decode and the
-- check accepts them.
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Data) (delimit q.1 ++ q.2)).isSome && checkAccepts.1 (delimit q.1 ++ q.2)

private theorem verifier_polyTime : IsPolyTime verifier := by
  have nat := polyDecodable_nat
  have row := polyDecodable_list nat
  have tbl := polyDecodable_list row
  have dec : PolyDecodable Data :=
    polyDecodable_prod (polyDecodable_prod nat (polyDecodable_prod tbl (polyDecodable_prod tbl
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat)) nat))))
      (polyDecodable_prod nat (polyDecodable_prod nat (polyDecodable_prod row
        (polyDecodable_prod row (polyDecodable_prod tbl (polyDecodable_prod tbl
          (polyDecodable_prod row row)))))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have pk := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (IsPolyTime.combine Bool.and (dec _ pk) (pk.comp checkAccepts.2.2))
    fun q => ?_
  obtain ⟨u, w⟩ := q
  have pair : bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl
  have e₁ : StreamScan.unframeBits (firstFrame (bitEncode (u, w))) = u := by
    rw [pair, firstFrame_delimit, StreamScan.unframeBits_encode]
  have e₂ : StreamScan.unframeBits (afterFrame (bitEncode (u, w))) = w := by
    rw [pair, afterFrame_delimit, StreamScan.unframeBits_encode]
  simp only [Function.comp_apply]
  rw [e₁, e₂]
  rfl

/-- **`FMPM|prec; p_ij = 1|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopPrecedenceTotalCompletionTime_mem_NP :
    multipurposeFlowShopPrecedenceTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  have et : Recognizes checkAccepts.1 accepts := checkAccepts.2.1
  have join {x y : List Bool} {i : Instance} {c : Cert} (hx : bitDecode x = some i)
      (hy : bitDecode y = some c) : bitDecode (α := Data) (delimit x ++ y) = some (i, c) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq]
    simp [hx, hy]
  have miss {x y : List Bool}
      (h : bitDecode (α := Instance) x = none ∨ bitDecode (α := Cert) y = none) :
      verifier (x, y) = false := by
    simp only [verifier, Bool.and_eq_false_iff]
    left
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq]
    rcases h with h | h <;> simp [h]
  -- the certificate: start times and machines by job and stage, completion times and their
  -- running sums, checked by `verifier`
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 3, verifier, verifier_polyTime, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none =>
    simp only [multipurposeFlowShopPrecedenceTotalCompletionTimeDec, hx, Bool.false_eq_true,
      false_iff, not_exists, not_and]
    intro w _ hv
    simp [miss (y := w) (.inl hx)] at hv
  | some i =>
    obtain ⟨m, μ, jobs, prs, K⟩ := i
    simp only [multipurposeFlowShopPrecedenceTotalCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hK⟩
      refine ⟨bitEncode ((μ.length, jobs.length, List.range jobs.length, List.range μ.length,
        tab σ, tab (fun j s => (a j s : ℕ)), totals σ, runs (totals σ) jobs.length) : Cert), ?_, ?_⟩
      · simpa using certificate_bound hx a hK
      · have hd := join hx (bitDecode_bitEncode ((μ.length, jobs.length,
            List.range jobs.length, List.range μ.length, tab σ, tab (fun j s => (a j s : ℕ)),
            totals σ, runs (totals σ) jobs.length) : Cert))
        simp only [verifier, hd, Option.isSome_some, Bool.true_and]
        exact (et hd).2 (complete hw hs hK)
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [miss (.inr hc)] at hv
      | some c =>
        have hd := join hx hc
        simp only [verifier, hd, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨r, n, js, ss, S, A, C, R⟩ := c
        exact sound ((et hd).1 hv)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime
