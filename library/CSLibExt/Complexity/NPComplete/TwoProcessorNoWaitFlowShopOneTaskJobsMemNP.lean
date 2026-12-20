/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# Two-processor no-wait flow shop with one-task jobs belongs to NP

A certificate lists, by job, the start times of the first tasks and of the second tasks, and the
job indices `0, …, n - 1` in any order, repetitions allowed. The verifier checks that the index
list holds `0` when there are jobs, stays below `n`, and holds `j + 1` with every listed
`j < n - 1`, so that quantifying over the list quantifies over the jobs. For every listed job it
checks that the job is well formed, that its second task ends by the deadline and, if the job has a
first task, that its second task starts when its first ends; for every two listed jobs it checks
the one-processor conditions on the second processor, and on the first processor when both jobs
have a first task. In a schedule meeting the deadline every task starts by the deadline, so a
yes-instance has a certificate of quadratic length, with first-task start time `0` for a job
without a first task.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Computing values and deciding conditions from encodings -/

section Encodings

variable {E α β : Type} [BitstringEncoding E] [BitstringEncoding α] [BitstringEncoding β]

-- `t` computes an encoding of `f e` from any encoding of `e`, in polynomial time.
private def Computes (t : List Bool → List Bool) (f : E → α) : Prop :=
  IsPolyTime t ∧ ∀ {x e}, bitDecode x = some e → bitDecode (t x) = some (f e)

-- `t` decides `P e` from any encoding of `e`, in polynomial time.
private def Decides (t : List Bool → Bool) (P : E → Prop) : Prop :=
  IsPolyTime t ∧ ∀ {x e}, bitDecode x = some e → (t x = true ↔ P e)

-- A self-delimited encoding of `a` followed by an encoding of `b` encodes `(a, b)`.
private theorem decode_joined {x y : List Bool} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (α := α × β) (delimit x ++ y) = some (a, b) := by
  cases hp : bitDecode (α := α × β) (delimit x ++ y) with
  | none =>
    have hs := decode_pair_isSome (α := α) (β := β) (delimit x ++ y)
    simp [hp, undelimit_delimit, hx, hy] at hs
  | some p =>
    obtain ⟨a', b'⟩ := p
    have hf := decode_pair_fields hp
    rw [firstFrame_delimit, hx, afterFrame_delimit, hy] at hf
    rw [Option.some.inj hf.1, Option.some.inj hf.2]

private theorem Computes.num {t : List Bool → List Bool} {f : E → ℕ} (hf : Computes t f)
    {x : List Bool} {e : E} (h : bitDecode x = some e) : decodeNat (t x) = f e :=
  Option.some.inj (hf.2 h)

private theorem computes_self : Computes (E := E) (fun x => x) fun e => e :=
  ⟨Cslib.Complexity.isPolyTime_id, fun h => h⟩

private theorem computes_fst : Computes (E := α × β) firstFrame Prod.fst :=
  ⟨polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private theorem computes_snd : Computes (E := α × β) afterFrame Prod.snd :=
  ⟨polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private theorem computes_const (a : α) : Computes (E := E) (fun _ => bitEncode a) fun _ => a :=
  ⟨polyConst _, fun _ => bitDecode_bitEncode a⟩

private theorem Computes.then {t u : List Bool → List Bool} {f : E → α} {g : α → β}
    (hf : Computes t f) (hg : Computes u g) : Computes (fun x => u (t x)) fun e => g (f e) :=
  ⟨hf.1.comp hg.1, fun h => hg.2 (hf.2 h)⟩

private theorem Computes.getD {s u : List Bool → List Bool} {l : E → List α} {j : E → ℕ}
    (hl : Computes s l) (hj : Computes u j) (d : α) :
    Computes (fun x => if frameLt (u x) (s x) then frameAt (u x) (s x) else bitEncode d)
      fun e => (l e).getD (j e) d := by
  refine ⟨polyIte (polyFrameLt hj.1 hl.1) (polyFrameAt hj.1 hl.1) (polyConst _), fun {x e} h => ?_⟩
  have hs := hl.2 h
  have hu := hj.num h
  dsimp only
  split
  · next hc =>
    rw [frameLt_decode hs, decide_eq_true_iff] at hc
    rw [frameAt_decode hs hc, List.getD_eq_getElem _ _ (hu ▸ hc)]
    simp only [hu]
  · next hc =>
    rw [frameLt_decode hs, decide_eq_true_iff] at hc
    rw [List.getD_eq_default _ _ (by omega)]
    exact bitDecode_bitEncode d

private theorem Computes.add {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Computes t f)
    (hg : Computes u g) :
    Computes (fun x => encodeNat (decodeNat (t x) + decodeNat (u x))) fun e => f e + g e :=
  ⟨polyEncodeAdd hf.1 hg.1, fun h => by
    change some (decodeNat (encodeNat _)) = _
    rw [decode_encodeNat, hf.num h, hg.num h]⟩

private theorem Decides.after {t : List Bool → List Bool} {d : List Bool → Bool} {f : E → α}
    {P : α → Prop} (hf : Computes t f) (hd : Decides d P) :
    Decides (fun x => d (t x)) fun e => P (f e) :=
  ⟨hf.1.comp hd.1, fun h => hd.2 (hf.2 h)⟩

private theorem Decides.congr {t : List Bool → Bool} {P Q : E → Prop} (hP : Decides t P)
    (h : ∀ e, P e ↔ Q e) : Decides t Q :=
  ⟨hP.1, fun hx => (hP.2 hx).trans (h _)⟩

private theorem decides_true : Decides (E := Bool) (fun x => x.headD false) fun b => b = true :=
  ⟨polyHead Cslib.Complexity.isPolyTime_id, fun h => by rw [bool_eq_of_decode h]; rfl⟩

private theorem decides_eq {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Computes t f)
    (hg : Computes u g) :
    Decides (fun x => decide (decodeNat (t x) = decodeNat (u x))) fun e => f e = g e :=
  ⟨polyNatEq hf.1 hg.1, fun h => by rw [decide_eq_true_iff, hf.num h, hg.num h]⟩

private theorem decides_lt {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Computes t f)
    (hg : Computes u g) :
    Decides (fun x => decide (decodeNat (t x) < decodeNat (u x))) fun e => f e < g e :=
  ⟨polyNatLt hf.1 hg.1, fun h => by rw [decide_eq_true_iff, hf.num h, hg.num h]⟩

private theorem decides_lt_length {u s : List Bool → List Bool} {j : E → ℕ} {l : E → List α}
    (hj : Computes u j) (hl : Computes s l) :
    Decides (fun x => frameLt (u x) (s x)) fun e => j e < (l e).length :=
  ⟨polyFrameLt hj.1 hl.1, fun h => by
    dsimp only
    rw [frameLt_decode (hl.2 h), decide_eq_true_iff, hj.num h]⟩

private theorem Decides.conj {s t : List Bool → Bool} {P Q : E → Prop} (hP : Decides s P)
    (hQ : Decides t Q) : Decides (fun x => s x && t x) fun e => P e ∧ Q e :=
  ⟨IsPolyTime.combine Bool.and hP.1 hQ.1, fun h => by rw [Bool.and_eq_true, hP.2 h, hQ.2 h]⟩

private theorem Decides.compl {t : List Bool → Bool} {P : E → Prop} (hP : Decides t P) :
    Decides (fun x => !t x) fun e => ¬ P e :=
  ⟨polyNotB hP.1, fun {x e} h => by
    cases ht : t x
    · simpa [ht] using (hP.2 h).not.mp (by simp [ht])
    · simpa [ht] using (hP.2 h).mp ht⟩

private theorem Decides.arrow {s t : List Bool → Bool} {P Q : E → Prop} (hP : Decides s P)
    (hQ : Decides t Q) : Decides (fun x => !s x || t x) fun e => P e → Q e :=
  ⟨IsPolyTime.combine Bool.or (polyNotB hP.1) hQ.1, fun h => by
    have hn : (!s _) = true ↔ ¬ P _ := hP.compl.2 h
    dsimp only
    rw [Bool.or_eq_true, hn, hQ.2 h, imp_iff_not_or]⟩

private theorem decides_le {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Computes t f)
    (hg : Computes u g) :
    Decides (fun x => !decide (decodeNat (u x) < decodeNat (t x))) fun e => f e ≤ g e :=
  (decides_lt hg hf).compl.congr fun _ => not_lt

-- Checks on every element of a list, the outer data passed along as context.
private theorem Decides.allIn {s : List Bool → List Bool} {r : List Bool → Bool} {l : E → List α}
    {R : E × α → Prop} (hl : Computes s l) (hR : Decides r R) :
    Decides (fun x => allF (fun c y => r (delimit c ++ y)) x (s x))
      fun e => ∀ b ∈ l e, R (e, b) := by
  classical
  refine ⟨polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp hR.1)
    Cslib.Complexity.isPolyTime_id hl.1, fun {x e} h => ?_⟩
  have hb (y : List Bool) (b : α) (hy : bitDecode y = some b) :
      r (delimit x ++ y) = decide (R (e, b)) :=
    Bool.eq_iff_iff.mpr ((hR.2 (decode_joined h hy)).trans decide_eq_true_iff.symm)
  dsimp only
  rw [allF_decode (hl.2 h) hb]
  simp

-- Looks for an element of a list, the outer data passed along as context.
private theorem Decides.anyIn {s : List Bool → List Bool} {r : List Bool → Bool} {l : E → List α}
    {R : E × α → Prop} (hl : Computes s l) (hR : Decides r R) :
    Decides (fun x => anyF (fun c y => r (delimit c ++ y)) x (s x))
      fun e => ∃ b ∈ l e, R (e, b) := by
  classical
  refine ⟨polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp hR.1)
    Cslib.Complexity.isPolyTime_id hl.1, fun {x e} h => ?_⟩
  have hb (y : List Bool) (b : α) (hy : bitDecode y = some b) :
      r (delimit x ++ y) = decide (R (e, b)) :=
    Bool.eq_iff_iff.mpr ((hR.2 (decode_joined h hy)).trans decide_eq_true_iff.symm)
  dsimp only
  rw [anyF_decode (hl.2 h) hb]
  simp

end Encodings

/-! ### The certificate condition -/

private abbrev Inst := TwoProcessorNoWaitFlowShopOneTaskJobsInstance

-- First-task start times, second-task start times and job indices.
private abbrev Cert := List ℕ × (List ℕ × List ℕ)

private abbrev Data := Inst × Cert

-- The job with index `j`; a missing job reads as `(false, 0, 0)`.
private def job (i : Inst) (j : ℕ) : Bool × ℕ × ℕ := i.1.getD j (false, 0, 0)

-- `l` holds exactly the indices below `n`, possibly repeated.
private def Spans (n : ℕ) (l : List ℕ) : Prop :=
  (0 < n → ∃ a ∈ l, a = 0) ∧ ∀ j ∈ l, j < n ∧ (j + 1 < n → ∃ a ∈ l, a = j + 1)

private theorem Spans.mem {n : ℕ} {l : List ℕ} (h : Spans n l) : ∀ j, j < n → j ∈ l
  | 0, hj => by
    obtain ⟨a, ha, rfl⟩ := h.1 hj
    exact ha
  | j + 1, hj => by
    obtain ⟨a, ha, rfl⟩ := (h.2 j (Spans.mem h j (by omega))).2 hj
    exact ha

-- The conditions on the job with index `j` alone.
private def JobOk (z : Data) (j : ℕ) : Prop :=
  (¬ (job z.1 j).1 = true → (job z.1 j).2.1 = 0) ∧
    z.2.2.1.getD j 0 + (job z.1 j).2.2 ≤ z.1.2 ∧
    ((job z.1 j).1 = true → z.2.2.1.getD j 0 = z.2.1.getD j 0 + (job z.1 j).2.1)

-- The one-processor conditions on the jobs with indices `j` and `k`, on both processors.
private def PairOk (z : Data) (j k : ℕ) : Prop :=
  ((job z.1 j).1 = true → (job z.1 k).1 = true →
      (z.2.1.getD j 0 = z.2.1.getD k 0 → j = k) ∧
        (z.2.1.getD k 0 < z.2.1.getD j 0 →
          z.2.1.getD k 0 + (job z.1 k).2.1 ≤ z.2.1.getD j 0)) ∧
    (z.2.2.1.getD j 0 = z.2.2.1.getD k 0 → j = k) ∧
    (z.2.2.1.getD k 0 < z.2.2.1.getD j 0 →
      z.2.2.1.getD k 0 + (job z.1 k).2.2 ≤ z.2.2.1.getD j 0)

private def Accepts (z : Data) : Prop :=
  0 < z.1.2 ∧ Spans z.1.1.length z.2.2.2 ∧
    ∀ j ∈ z.2.2.2, JobOk z j ∧ ∀ k ∈ z.2.2.2, PairOk z j k

private theorem exists_decider : ∃ t : List Bool → Bool, Decides t Accepts := by
  -- The parts of the data.
  have jobs : Computes (fun x => firstFrame (firstFrame x)) fun z : Data => z.1.1 :=
    computes_fst.then computes_fst
  have dl : Computes (fun x => afterFrame (firstFrame x)) fun z : Data => z.1.2 :=
    computes_fst.then computes_snd
  have firsts : Computes (fun x => firstFrame (afterFrame x)) fun z : Data => z.2.1 :=
    computes_snd.then computes_fst
  have seconds : Computes (fun x => firstFrame (afterFrame (afterFrame x)))
      fun z : Data => z.2.2.1 :=
    computes_snd.then (computes_snd.then computes_fst)
  have idx : Computes (fun x => afterFrame (afterFrame (afterFrame x))) fun z : Data => z.2.2.2 :=
    computes_snd.then (computes_snd.then computes_snd)
  -- One job `p = (z, j)`.
  have z1 : Computes firstFrame fun p : Data × ℕ => p.1 := computes_fst
  have j1 : Computes afterFrame fun p : Data × ℕ => p.2 := computes_snd
  have job1 := (z1.then jobs).getD j1 (false, 0, 0)
  have flag1 := Decides.after (job1.then computes_fst) decides_true
  have len₁ := job1.then (computes_snd.then computes_fst)
  have len₂ := job1.then (computes_snd.then computes_snd)
  have first1 := (z1.then firsts).getD j1 0
  have second1 := (z1.then seconds).getD j1 0
  have jobTest := (flag1.compl.arrow (decides_eq len₁ (computes_const 0))).conj
    ((decides_le (second1.add len₂) (z1.then dl)).conj
      (flag1.arrow (decides_eq second1 (first1.add len₁))))
  -- Two jobs `q = ((z, j), k)`.
  have z2 : Computes (fun x => firstFrame (firstFrame x)) fun q : (Data × ℕ) × ℕ => q.1.1 :=
    computes_fst.then computes_fst
  have j2 : Computes (fun x => afterFrame (firstFrame x)) fun q : (Data × ℕ) × ℕ => q.1.2 :=
    computes_fst.then computes_snd
  have k2 : Computes afterFrame fun q : (Data × ℕ) × ℕ => q.2 := computes_snd
  have jobJ := (z2.then jobs).getD j2 (false, 0, 0)
  have jobK := (z2.then jobs).getD k2 (false, 0, 0)
  have flagJ := Decides.after (jobJ.then computes_fst) decides_true
  have flagK := Decides.after (jobK.then computes_fst) decides_true
  have lenK₁ := jobK.then (computes_snd.then computes_fst)
  have lenK₂ := jobK.then (computes_snd.then computes_snd)
  have firstJ := (z2.then firsts).getD j2 0
  have firstK := (z2.then firsts).getD k2 0
  have secondJ := (z2.then seconds).getD j2 0
  have secondK := (z2.then seconds).getD k2 0
  have same := decides_eq j2 k2
  have pairTest := (flagJ.arrow (flagK.arrow (((decides_eq firstJ firstK).arrow same).conj
      ((decides_lt firstK firstJ).arrow (decides_le (firstK.add lenK₁) firstJ))))).conj
    (((decides_eq secondJ secondK).arrow same).conj
      ((decides_lt secondK secondJ).arrow (decides_le (secondK.add lenK₂) secondJ)))
  -- The index list.
  have spansTest := ((decides_lt_length (computes_const 0) jobs).arrow
      (Decides.anyIn idx (decides_eq j1 (computes_const 0)))).conj
    (Decides.allIn idx ((decides_lt_length j1 (z1.then jobs)).conj
      ((decides_lt_length (j1.add (computes_const 1)) (z1.then jobs)).arrow
        (Decides.anyIn (z1.then idx) (decides_eq k2 (j2.add (computes_const 1)))))))
  exact ⟨_, ((decides_lt (computes_const 0) dl).conj (spansTest.conj
    (Decides.allIn idx (jobTest.conj (Decides.allIn (z1.then idx) pairTest))))).congr
      fun _ => Iff.rfl⟩

/-! ### Soundness and completeness of the certificate condition -/

private theorem sound {i : Inst} {c : Cert} (h : Accepts (i, c)) :
    WellFormed i ∧ TwoProcessorNoWaitFlowShopOneTaskJobsFeasible i := by
  obtain ⟨s₁, s₂, l⟩ := c
  obtain ⟨hD, hs, hall⟩ := h
  have mem (j : Fin i.1.length) : (j : ℕ) ∈ l := hs.mem j j.isLt
  have hjob (j : Fin i.1.length) : job i j = i.1.get j := List.getD_eq_getElem _ _ j.isLt
  have one (j : Fin i.1.length) := (hall j (mem j)).1
  have two (j k : Fin i.1.length) := (hall j (mem j)).2 k (mem k)
  simp only [JobOk, PairOk, hjob] at one two
  refine ⟨⟨fun x hx => ?_, hD⟩, fun j => s₁.getD j 0, fun j => s₂.getD j 0,
    fun j k hj hk he => Fin.ext (((two j k).1 hj hk).1 he),
    fun j k hj hk hlt => ((two j k).1 hj hk).2 hlt,
    fun j k he => Fin.ext ((two j k).2.1 he), fun j k hlt => (two j k).2.2 hlt,
    fun j => (one j).2.1, fun j hj => (one j).2.2 hj⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
  intro hf
  exact (one j).1 (by rw [hf]; exact Bool.false_ne_true)

-- The certificate of a schedule; a job without a first task gets first-task start time `0`.
private def certOf (i : Inst) (σ₁ σ₂ : Fin i.1.length → ℕ) : Cert :=
  (List.ofFn fun j => if (i.1.get j).1 then σ₁ j else 0, List.ofFn σ₂, List.range i.1.length)

private theorem accepts_certOf {i : Inst} (hw : WellFormed i) {σ₁ σ₂ : Fin i.1.length → ℕ}
    (h₁ : ∀ j k, HasFirstTask i j → HasFirstTask i k → σ₁ j = σ₁ k → j = k)
    (h₂ : ∀ j k, HasFirstTask i j → HasFirstTask i k → σ₁ k < σ₁ j →
      σ₁ k + length₁ i k ≤ σ₁ j)
    (h₃ : Function.Injective σ₂) (h₄ : ∀ j k, σ₂ k < σ₂ j → σ₂ k + length₂ i k ≤ σ₂ j)
    (h₅ : ∀ j, σ₂ j + length₂ i j ≤ i.2) (h₆ : ∀ j, HasFirstTask i j → σ₂ j = σ₁ j + length₁ i j) :
    Accepts (i, certOf i σ₁ σ₂) := by
  have hjob (j : ℕ) (hj : j < i.1.length) : job i j = i.1.get ⟨j, hj⟩ :=
    List.getD_eq_getElem _ _ hj
  refine ⟨hw.2, ⟨fun h => ⟨0, List.mem_range.mpr h, rfl⟩,
    fun j hj => ⟨List.mem_range.mp hj, fun h => ⟨j + 1, List.mem_range.mpr h, rfl⟩⟩⟩,
    fun j hj => ?_⟩
  have hj' := List.mem_range.mp hj
  have hgj (f : Fin i.1.length → ℕ) : (List.ofFn f).getD j 0 = f ⟨j, hj'⟩ := by
    simp [List.getD_eq_getElem?_getD, hj']
  simp only [certOf, JobOk, PairOk, hgj, hjob j hj']
  refine ⟨⟨fun hf => ?_, h₅ _, fun hf => by rw [ite_eq_left hf]; exact h₆ _ hf⟩, fun k hk => ?_⟩
  · exact hw.1 _ (List.get_mem _ _) (by simpa using hf)
  have hk' := List.mem_range.mp hk
  have hgk (f : Fin i.1.length → ℕ) : (List.ofFn f).getD k 0 = f ⟨k, hk'⟩ := by
    simp [List.getD_eq_getElem?_getD, hk']
  simp only [hgk, hjob k hk']
  refine ⟨fun hj₁ hk₁ => ?_, fun he => congrArg Fin.val (h₃ he), fun hlt => h₄ _ _ hlt⟩
  rw [ite_eq_left hj₁, ite_eq_left hk₁]
  exact ⟨fun he => congrArg Fin.val (h₁ _ _ hj₁ hk₁ he), fun hlt => h₂ _ _ hj₁ hk₁ hlt⟩

/-! ### The length of the certificate -/

private theorem certOf_length_le {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    {σ₁ σ₂ : Fin i.1.length → ℕ} (hle₁ : ∀ j, HasFirstTask i j → σ₁ j ≤ i.2)
    (hle₂ : ∀ j, σ₂ j ≤ i.2) : (bitEncode (certOf i σ₁ σ₂)).length ≤ 20 * (x.length + 1) ^ 2 := by
  set y := x.length + 1
  obtain ⟨js, D⟩ := i
  have hn : js.length ≤ y := (decoded_fst_list_length_le hx).trans (Nat.le_succ _)
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  have hD : D.size ≤ y := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le r
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, show decodeNat r = D from Option.some.inj hr] at h
    simp only [y, List.length_append, length_delimit]
    omega
  have e₁ := list_nat_encode_length_le (List.ofFn fun j => if (js.get j).1 then σ₁ j else 0) y
    fun v hv => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      split
      · next hf => exact (Nat.size_le_size (hle₁ j hf)).trans hD
      · simp
  have e₂ := list_nat_encode_length_le (List.ofFn σ₂) y fun v hv => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact (Nat.size_le_size (hle₂ j)).trans hD
  have e₃ := bounded_nat_list_encode_length_le (List.range js.length) y (by simpa using hn)
    fun v hv => (List.mem_range.mp hv).trans_le hn
  rw [List.length_ofFn] at e₁ e₂
  change (delimit (bitEncode (List.ofFn fun j => if (js.get j).1 then σ₁ j else 0)) ++
    (delimit (bitEncode (List.ofFn σ₂)) ++ bitEncode (List.range js.length))).length ≤ 20 * y ^ 2
  simp only [List.length_append, length_delimit]
  have h₁ := Nat.mul_le_mul_right (2 * y + 1) hn
  have hy : 1 ≤ y := Nat.succ_pos _
  nlinarith

/-! ### The verifier -/

-- Joining a pair of bit strings into one is polynomial-time.
private theorem isPolyTime_join :
    IsPolyTime fun q : List Bool × List Bool => delimit q.1 ++ q.2 := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine polyFromRaw (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
  obtain ⟨u, w⟩ := q
  change delimit (StreamScan.unframeBits (firstFrame (delimit (bitEncode u) ++ bitEncode w))) ++
    StreamScan.unframeBits (afterFrame (delimit (bitEncode u) ++ bitEncode w)) = _
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

/-- **TWO-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING with one-task jobs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitFlowShopOneTaskJobs_mem_NP :
    twoProcessorNoWaitFlowShopOneTaskJobsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨t, ht⟩ := exists_decider
  have hn := polyDecodable_nat
  have hData : PolyDecodable Data := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod hn hn))) hn)
    (polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list hn)))
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2,
    fun q => (bitDecode (α := Data) (delimit q.1 ++ q.2)).isSome && t (delimit q.1 ++ q.2),
    isPolyTime_join.comp
      (IsPolyTime.combine Bool.and (hData _ Cslib.Complexity.isPolyTime_id) ht.1),
    fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoProcessorNoWaitFlowShopOneTaskJobsDec, hx, decode_pair_isSome]
  | some i =>
    simp only [twoProcessorNoWaitFlowShopOneTaskJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ₁, σ₂, h₁, h₂, h₃, h₄, h₅, h₆⟩
      have hd := decode_joined hx (bitDecode_bitEncode (certOf i σ₁ σ₂))
      refine ⟨bitEncode (certOf i σ₁ σ₂), ?_, ?_⟩
      · have hb := certOf_length_le hx
          (fun j hj => (Nat.le_add_right _ _).trans ((h₆ j hj).symm.le.trans
            ((Nat.le_add_right _ _).trans (h₅ j))))
          fun j => (Nat.le_add_right _ _).trans (h₅ j)
        simpa using hb
      · simp only [hd, Option.isSome_some, Bool.true_and]
        exact (ht.2 hd).mpr (accepts_certOf hw h₁ h₂ h₃ h₄ h₅ h₆)
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [decode_pair_isSome, hc] at hv
      | some c =>
        have hd := decode_joined hx hc
        simp only [hd, Option.isSome_some, Bool.true_and] at hv
        exact sound ((ht.2 hd).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
