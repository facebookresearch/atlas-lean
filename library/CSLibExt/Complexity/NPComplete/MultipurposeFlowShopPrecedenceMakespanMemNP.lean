/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# `FMPM|prec; p_ij = 1|C_max` belongs to NP

The certificate gives every operation a start time and a machine; the verifier checks that the
instance is well formed and that the schedule meets the machine, stage, precedence and makespan
conditions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open KAnonymity (bitDecode_pair)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

/-! ### Values and conditions read off encodings -/

section Encodings

variable {E α β : Type} [BitstringEncoding E] [BitstringEncoding α] [BitstringEncoding β]

-- `t` turns every encoding of `e` into an encoding of `f e`, in polynomial time.
private def Yields (t : List Bool → List Bool) (f : E → α) : Prop :=
  IsPolyTime t ∧ ∀ {x e}, bitDecode x = some e → bitDecode (t x) = some (f e)

-- `t` answers, on every encoding of `e`, whether `P e` holds, in polynomial time.
private def Verifies (t : List Bool → Bool) (P : E → Prop) : Prop :=
  IsPolyTime t ∧ ∀ {x e}, bitDecode x = some e → (t x = true ↔ P e)

private theorem Yields.val {t : List Bool → List Bool} {f : E → ℕ} (h : Yields t f)
    {x : List Bool} {e : E} (hx : bitDecode x = some e) : decodeNat (t x) = f e :=
  Option.some.inj (h.2 hx)

private theorem yields_fst : Yields (E := α × β) firstFrame Prod.fst :=
  ⟨polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private theorem yields_snd : Yields (E := α × β) afterFrame Prod.snd :=
  ⟨polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private theorem yields_const (a : α) : Yields (E := E) (fun _ => bitEncode a) fun _ => a :=
  ⟨polyConst _, fun _ => bitDecode_bitEncode a⟩

private theorem Yields.comp {t u : List Bool → List Bool} {f : E → α} {g : α → β}
    (hf : Yields t f) (hg : Yields u g) : Yields (fun x => u (t x)) fun e => g (f e) :=
  ⟨hf.1.comp hg.1, fun h => hg.2 (hf.2 h)⟩

-- Looking up a list entry, with a default past the end.
private theorem Yields.getD {s u : List Bool → List Bool} {l : E → List α} {j : E → ℕ}
    (hl : Yields s l) (hj : Yields u j) (d : α) :
    Yields (fun x => if frameLt (u x) (s x) then frameAt (u x) (s x) else bitEncode d)
      fun e => (l e).getD (j e) d := by
  refine ⟨polyIte (polyFrameLt hj.1 hl.1) (polyFrameAt hj.1 hl.1) (polyConst _), ?_⟩
  intro x e hx
  have hs := hl.2 hx
  have hlt := frameLt_decode hs (u x)
  rw [hj.val hx] at hlt
  dsimp only
  by_cases hin : j e < (l e).length
  · rw [ite_eq_left (by rw [hlt]; exact decide_eq_true hin),
      frameAt_decode hs (by rw [hj.val hx]; exact hin), List.getD_eq_getElem _ _ hin]
    simp only [hj.val hx]
  · rw [ite_eq_right (by rw [hlt]; simpa using hin), List.getD_eq_default _ _ (by omega)]
    exact bitDecode_bitEncode d

private theorem Yields.add {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Yields t f)
    (hg : Yields u g) :
    Yields (fun x => encodeNat (decodeNat (t x) + decodeNat (u x))) fun e => f e + g e := by
  refine ⟨polyEncodeAdd hf.1 hg.1, fun hx => ?_⟩
  change some (decodeNat (encodeNat _)) = _
  rw [decode_encodeNat, hf.val hx, hg.val hx]

private theorem Verifies.iff {t : List Bool → Bool} {P Q : E → Prop} (h : Verifies t P)
    (hPQ : ∀ e, P e ↔ Q e) : Verifies t Q :=
  ⟨h.1, fun hx => (h.2 hx).trans (hPQ _)⟩

private theorem verifies_eq {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Yields t f)
    (hg : Yields u g) :
    Verifies (fun x => decide (decodeNat (t x) = decodeNat (u x))) fun e => f e = g e :=
  ⟨polyNatEq hf.1 hg.1, fun hx => by simp only [decide_eq_true_iff, hf.val hx, hg.val hx]⟩

private theorem verifies_lt {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Yields t f)
    (hg : Yields u g) :
    Verifies (fun x => decide (decodeNat (t x) < decodeNat (u x))) fun e => f e < g e :=
  ⟨polyNatLt hf.1 hg.1, fun hx => by simp only [decide_eq_true_iff, hf.val hx, hg.val hx]⟩

private theorem verifies_lt_length {u s : List Bool → List Bool} {j : E → ℕ} {l : E → List α}
    (hj : Yields u j) (hl : Yields s l) :
    Verifies (fun x => frameLt (u x) (s x)) fun e => j e < (l e).length :=
  ⟨polyFrameLt hj.1 hl.1, fun hx => by
    simp only [frameLt_decode (hl.2 hx), decide_eq_true_iff, hj.val hx]⟩

private theorem verifies_length_eq {u s : List Bool → List Bool} {n : E → ℕ} {l : E → List α}
    (hn : Yields u n) (hl : Yields s l) :
    Verifies (fun x => frameCountEq (u x) (s x)) fun e => (l e).length = n e :=
  ⟨polyFrameCountEq hn.1 hl.1, fun hx => by
    simp only [frameCountEq_decode (hl.2 hx), decide_eq_true_iff, hn.val hx]⟩

private theorem Verifies.and {s t : List Bool → Bool} {P Q : E → Prop} (hP : Verifies s P)
    (hQ : Verifies t Q) : Verifies (fun x => s x && t x) fun e => P e ∧ Q e :=
  ⟨IsPolyTime.combine Bool.and hP.1 hQ.1, fun hx => by
    simp only [Bool.and_eq_true, hP.2 hx, hQ.2 hx]⟩

private theorem Verifies.not {t : List Bool → Bool} {P : E → Prop} (h : Verifies t P) :
    Verifies (fun x => !t x) fun e => ¬ P e := by
  refine ⟨polyNotB h.1, fun {x e} hx => ?_⟩
  change (!t x) = true ↔ ¬ P e
  rw [← h.2 hx]
  cases t x <;> decide

private theorem Verifies.imp {s t : List Bool → Bool} {P Q : E → Prop} (hP : Verifies s P)
    (hQ : Verifies t Q) : Verifies (fun x => !s x || t x) fun e => P e → Q e :=
  ⟨IsPolyTime.combine Bool.or (polyNotB hP.1) hQ.1, fun hx => by
    simp only [Bool.or_eq_true, hP.not.2 hx, hQ.2 hx, imp_iff_not_or]⟩

private theorem verifies_le {t u : List Bool → List Bool} {f g : E → ℕ} (hf : Yields t f)
    (hg : Yields u g) :
    Verifies (fun x => !decide (decodeNat (u x) < decodeNat (t x))) fun e => f e ≤ g e :=
  (verifies_lt hg hf).not.iff fun _ => not_lt

-- A condition on every entry of a list, with the outer data as context.
private theorem Verifies.all {s : List Bool → List Bool} {r : List Bool → Bool} {l : E → List α}
    {R : E × α → Prop} (hl : Yields s l) (hR : Verifies r R) :
    Verifies (fun x => allF (fun c y => r (delimit c ++ y)) x (s x))
      fun e => ∀ b ∈ l e, R (e, b) := by
  classical
  refine ⟨polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp hR.1)
    Cslib.Complexity.isPolyTime_id hl.1, fun {x e} hx => ?_⟩
  have hb (y : List Bool) (b : α) (hy : bitDecode y = some b) :
      r (delimit x ++ y) = decide (R (e, b)) :=
    Bool.eq_iff_iff.mpr ((hR.2 (by simp [bitDecode_pair, hx, hy])).trans decide_eq_true_iff.symm)
  dsimp only
  rw [allF_decode (hl.2 hx) hb]
  simp

-- A condition on some entry of a list, with the outer data as context.
private theorem Verifies.any {s : List Bool → List Bool} {r : List Bool → Bool} {l : E → List α}
    {R : E × α → Prop} (hl : Yields s l) (hR : Verifies r R) :
    Verifies (fun x => anyF (fun c y => r (delimit c ++ y)) x (s x))
      fun e => ∃ b ∈ l e, R (e, b) := by
  classical
  refine ⟨polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp hR.1)
    Cslib.Complexity.isPolyTime_id hl.1, fun {x e} hx => ?_⟩
  have hb (y : List Bool) (b : α) (hy : bitDecode y = some b) :
      r (delimit x ++ y) = decide (R (e, b)) :=
    Bool.eq_iff_iff.mpr ((hR.2 (by simp [bitDecode_pair, hx, hy])).trans decide_eq_true_iff.symm)
  dsimp only
  rw [anyF_decode (hl.2 hx) hb]
  simp

end Encodings

/-! ### The certificate condition -/

private abbrev Inst := MultipurposeFlowShopPrecedenceMakespanInstance

-- The start times and machines of the operations, one row per job and one entry per stage; the
-- number of stages; stage indices; job indices.
private abbrev Cert := List (List (ℕ × ℕ)) × ℕ × List ℕ × List ℕ

private abbrev Data := Inst × Cert

-- The `(start time, machine)` entry of operation `(j, s)`; a missing entry reads as `(0, 0)`.
private def entry (z : Data) (j s : ℕ) : ℕ × ℕ := (z.2.1.getD j []).getD s (0, 0)

-- The machine set of stage `s`; a missing stage reads as empty.
private def machines (z : Data) (s : ℕ) : List ℕ := z.1.2.1.getD s []

-- `l` lists the indices below `n`: `0` if `n > 0`, nothing at or above `n`, and with every listed
-- `j` such that `j + 1 < n` also `j + 1`.
private def Lists (n : ℕ) (l : List ℕ) : Prop :=
  (0 < n → ∃ a ∈ l, a = 0) ∧ ∀ j ∈ l, j < n ∧ (j + 1 < n → ∃ a ∈ l, a = j + 1)

private theorem Lists.mem {n : ℕ} {l : List ℕ} (h : Lists n l) {j : ℕ} (hj : j < n) : j ∈ l := by
  induction j with
  | zero =>
    obtain ⟨a, ha, rfl⟩ := h.1 hj
    exact ha
  | succ j ih =>
    obtain ⟨a, ha, rfl⟩ := (h.2 j (ih (by omega))).2 hj
    exact ha

-- Well-formedness in the form the verifier checks, with the number of stages taken from the
-- certificate.
private def InstOk (z : Data) : Prop :=
  0 < z.1.2.1.length ∧ z.1.2.1.length = z.2.2.1 ∧
    (∀ M ∈ z.1.2.1, 0 < M.length ∧ ∀ k ∈ M, k < z.1.1) ∧
    (∀ s ∈ z.2.2.2.1, ∀ s' ∈ z.2.2.2.1, (∀ k ∈ machines z s, ∃ k' ∈ machines z s', k' = k) →
      (∀ k ∈ machines z s', ∃ k' ∈ machines z s, k' = k) → s = s') ∧
    (∀ job ∈ z.1.2.2.1, job.length = z.2.2.1 ∧ ∀ p ∈ job, p = 1) ∧
    ∀ q ∈ z.1.2.2.2.1, q.1 < z.1.2.2.1.length ∧ q.2 < z.1.2.2.1.length ∧ ¬ q.1 = q.2 ∧
      ∀ q' ∈ z.1.2.2.2.1, q.2 = q'.1 → ∃ q'' ∈ z.1.2.2.2.1, q''.1 = q.1 ∧ q''.2 = q'.2

-- The conditions on operation `(j, s)`.
private def OpOk (z : Data) (j s : ℕ) : Prop :=
  (entry z j s).2 < z.1.1 ∧ (∃ k ∈ machines z s, k = (entry z j s).2) ∧
    (entry z j s).1 + 1 ≤ z.1.2.2.2.2 ∧
    (s + 1 < z.1.2.1.length → (entry z j s).1 + 1 ≤ (entry z j (s + 1)).1) ∧
    ∀ j' ∈ z.2.2.2.2, ∀ s' ∈ z.2.2.2.1, (entry z j s).2 = (entry z j' s').2 →
      (entry z j s).1 = (entry z j' s').1 → j = j' ∧ s = s'

-- The precedence conditions.
private def PrecOk (z : Data) : Prop :=
  ∀ q ∈ z.1.2.2.2.1, ∀ s ∈ z.2.2.2.1, ∀ s' ∈ z.2.2.2.1,
    (entry z q.1 s').1 + 1 ≤ (entry z q.2 s).1

private def Accepts (z : Data) : Prop :=
  Lists z.1.2.2.1.length z.2.2.2.2 ∧ Lists z.1.2.1.length z.2.2.2.1 ∧ InstOk z ∧
    (∀ j ∈ z.2.2.2.2, ∀ s ∈ z.2.2.2.1, OpOk z j s) ∧ PrecOk z

private theorem exists_verifier : ∃ t : List Bool → Bool, Verifies t Accepts := by
  -- The fields of the data.
  have fm : Yields _ fun z : Data => z.1.1 := yields_fst.comp yields_fst
  have fμ : Yields _ fun z : Data => z.1.2.1 := yields_fst.comp (yields_snd.comp yields_fst)
  have fP : Yields _ fun z : Data => z.1.2.2.1 :=
    yields_fst.comp (yields_snd.comp (yields_snd.comp yields_fst))
  have fA : Yields _ fun z : Data => z.1.2.2.2.1 :=
    yields_fst.comp (yields_snd.comp (yields_snd.comp (yields_snd.comp yields_fst)))
  have fK : Yields _ fun z : Data => z.1.2.2.2.2 :=
    yields_fst.comp (yields_snd.comp (yields_snd.comp (yields_snd.comp yields_snd)))
  have fT : Yields _ fun z : Data => z.2.1 := yields_snd.comp yields_fst
  have fR : Yields _ fun z : Data => z.2.2.1 := yields_snd.comp (yields_snd.comp yields_fst)
  have fS : Yields _ fun z : Data => z.2.2.2.1 :=
    yields_snd.comp (yields_snd.comp (yields_snd.comp yields_fst))
  have fJ : Yields _ fun z : Data => z.2.2.2.2 :=
    yields_snd.comp (yields_snd.comp (yields_snd.comp yields_snd))
  -- The two index lists.
  have indexes {l : Data → List ℕ} {u : List Bool → List Bool} {L : Data → List (List ℕ)}
      {v : List Bool → List Bool} (hl : Yields u l) (hL : Yields v L) :
      ∃ t, Verifies t fun z => Lists (L z).length (l z) :=
    ⟨_, ((verifies_lt_length (yields_const 0) hL).imp
      (Verifies.any hl (verifies_eq yields_snd (yields_const 0)))).and
      (Verifies.all hl ((verifies_lt_length yields_snd (yields_fst.comp hL)).and
        ((verifies_lt_length (yields_snd.add (yields_const 1)) (yields_fst.comp hL)).imp
          (Verifies.any (yields_fst.comp hl)
            (verifies_eq yields_snd ((yields_fst.comp yields_snd).add (yields_const 1)))))))⟩
  obtain ⟨_, listsJ⟩ := indexes fJ fP
  obtain ⟨_, listsS⟩ := indexes fS fμ
  -- The machine set of stage `s`, read in a context `c` holding the data and `s`.
  have stageSet {γ : Type} [BitstringEncoding γ] {zc sc : List Bool → List Bool} {Z : γ → Data}
      {s : γ → ℕ} (hz : Yields zc Z) (hs : Yields sc s) :
      ∃ t, Yields t fun c => machines (Z c) (s c) :=
    ⟨_, (hz.comp fμ).getD hs []⟩
  -- Well-formedness.
  have nodup : ∃ t, Verifies t fun z : Data => ∀ s ∈ z.2.2.2.1, ∀ s' ∈ z.2.2.2.1,
      (∀ k ∈ machines z s, ∃ k' ∈ machines z s', k' = k) →
        (∀ k ∈ machines z s', ∃ k' ∈ machines z s, k' = k) → s = s' := by
    -- The context `((z, s), s')`.
    have z2 : Yields _ fun c : (Data × ℕ) × ℕ => c.1.1 := yields_fst.comp yields_fst
    have s2 : Yields _ fun c : (Data × ℕ) × ℕ => c.1.2 := yields_fst.comp yields_snd
    have t2 : Yields _ fun c : (Data × ℕ) × ℕ => c.2 := yields_snd
    obtain ⟨_, ms⟩ := stageSet z2 s2
    obtain ⟨_, mt⟩ := stageSet z2 t2
    -- Inclusion of one machine set in another, read in the context `c` (then `(c, k)`, then
    -- `((c, k), k')`).
    have incl {A B : (Data × ℕ) × ℕ → List ℕ} {a b : List Bool → List Bool} (ha : Yields a A)
        (hb : Yields b B) : ∃ t, Verifies t fun c => ∀ k ∈ A c, ∃ k' ∈ B c, k' = k :=
      ⟨_, Verifies.all ha (Verifies.any (yields_fst.comp hb)
        (verifies_eq yields_snd (yields_fst.comp yields_snd)))⟩
    obtain ⟨_, i₁⟩ := incl ms mt
    obtain ⟨_, i₂⟩ := incl mt ms
    exact ⟨_, Verifies.all fS (Verifies.all (yields_fst.comp fS)
      (i₁.imp (i₂.imp (verifies_eq s2 t2))))⟩
  obtain ⟨_, nodup⟩ := nodup
  have sets := Verifies.all fμ ((verifies_lt_length (yields_const 0) yields_snd).and
    (Verifies.all yields_snd (verifies_lt yields_snd ((yields_fst.comp yields_fst).comp fm))))
  have jobs := Verifies.all fP ((verifies_length_eq (yields_fst.comp fR) yields_snd).and
    (Verifies.all yields_snd (verifies_eq yields_snd (yields_const 1))))
  have pairs : ∃ t, Verifies t fun z : Data => ∀ q ∈ z.1.2.2.2.1, q.1 < z.1.2.2.1.length ∧
      q.2 < z.1.2.2.1.length ∧ ¬ q.1 = q.2 ∧
        ∀ q' ∈ z.1.2.2.2.1, q.2 = q'.1 → ∃ q'' ∈ z.1.2.2.2.1, q''.1 = q.1 ∧ q''.2 = q'.2 := by
    -- The contexts `(z, q)`, `((z, q), q')` and `(((z, q), q'), q'')`.
    have zq : Yields _ fun c : Data × (ℕ × ℕ) => c.1 := yields_fst
    have q1 : Yields _ fun c : Data × (ℕ × ℕ) => c.2.1 := yields_snd.comp yields_fst
    have q2 : Yields _ fun c : Data × (ℕ × ℕ) => c.2.2 := yields_snd.comp yields_snd
    have close := Verifies.all (zq.comp fA) ((verifies_eq (yields_fst.comp q2)
      (yields_snd.comp yields_fst)).imp (Verifies.any ((yields_fst.comp zq).comp fA)
        ((verifies_eq (yields_snd.comp yields_fst) ((yields_fst.comp yields_fst).comp q1)).and
          (verifies_eq (yields_snd.comp yields_snd)
            ((yields_fst.comp yields_snd).comp yields_snd)))))
    exact ⟨_, Verifies.all fA ((verifies_lt_length q1 (zq.comp fP)).and
      ((verifies_lt_length q2 (zq.comp fP)).and ((verifies_eq q1 q2).not.and close)))⟩
  obtain ⟨_, pairs⟩ := pairs
  have instOk := (verifies_lt_length (yields_const 0) fμ).and ((verifies_length_eq fR fμ).and
    (sets.and (nodup.and (jobs.and pairs))))
  -- The operations: the context `((z, j), s)`, then `((((z, j), s), j'), s')`.
  have z2 : Yields _ fun c : (Data × ℕ) × ℕ => c.1.1 := yields_fst.comp yields_fst
  have j2 : Yields _ fun c : (Data × ℕ) × ℕ => c.1.2 := yields_fst.comp yields_snd
  have s2 : Yields _ fun c : (Data × ℕ) × ℕ => c.2 := yields_snd
  have e2 := ((z2.comp fT).getD j2 []).getD s2 (0, 0)
  have e2' := ((z2.comp fT).getD j2 []).getD (s2.add (yields_const 1)) (0, 0)
  obtain ⟨_, ms⟩ := stageSet z2 s2
  have up2 {γ : Type} [BitstringEncoding γ] {t : List Bool → List Bool}
      {f : (Data × ℕ) × ℕ → γ} (h : Yields t f) :
      ∃ t', Yields t' fun c : (((Data × ℕ) × ℕ) × ℕ) × ℕ => f c.1.1 :=
    ⟨_, (yields_fst.comp yields_fst).comp h⟩
  obtain ⟨_, z4⟩ := up2 z2
  obtain ⟨_, j4⟩ := up2 j2
  obtain ⟨_, s4⟩ := up2 s2
  obtain ⟨_, e4⟩ := up2 e2
  have j4' : Yields _ fun c : (((Data × ℕ) × ℕ) × ℕ) × ℕ => c.1.2 := yields_fst.comp yields_snd
  have s4' : Yields _ fun c : (((Data × ℕ) × ℕ) × ℕ) × ℕ => c.2 := yields_snd
  have e4' := ((z4.comp fT).getD j4' []).getD s4' (0, 0)
  have alone := Verifies.all (z2.comp fJ) (Verifies.all ((yields_fst.comp z2).comp fS)
    ((verifies_eq (e4.comp yields_snd) (e4'.comp yields_snd)).imp
      ((verifies_eq (e4.comp yields_fst) (e4'.comp yields_fst)).imp
        ((verifies_eq j4 j4').and (verifies_eq s4 s4')))))
  have opTest := (verifies_lt (e2.comp yields_snd) (z2.comp fm)).and
    ((Verifies.any ms (verifies_eq yields_snd (yields_fst.comp (e2.comp yields_snd)))).and
      ((verifies_le ((e2.comp yields_fst).add (yields_const 1)) (z2.comp fK)).and
        (((verifies_lt_length (s2.add (yields_const 1)) (z2.comp fμ)).imp
          (verifies_le ((e2.comp yields_fst).add (yields_const 1)) (e2'.comp yields_fst))).and
          alone)))
  have ops := Verifies.all fJ (Verifies.all (yields_fst.comp fS) opTest)
  -- The precedence conditions: the context `(((z, q), s), s')`.
  have zp : Yields _ fun c : ((Data × (ℕ × ℕ)) × ℕ) × ℕ => c.1.1.1 :=
    yields_fst.comp (yields_fst.comp yields_fst)
  have qp : Yields _ fun c : ((Data × (ℕ × ℕ)) × ℕ) × ℕ => c.1.1.2 :=
    yields_fst.comp (yields_fst.comp yields_snd)
  have sp : Yields _ fun c : ((Data × (ℕ × ℕ)) × ℕ) × ℕ => c.1.2 := yields_fst.comp yields_snd
  have sp' : Yields _ fun c : ((Data × (ℕ × ℕ)) × ℕ) × ℕ => c.2 := yields_snd
  have before := ((zp.comp fT).getD (qp.comp yields_fst) []).getD sp' (0, 0)
  have after := ((zp.comp fT).getD (qp.comp yields_snd) []).getD sp (0, 0)
  have prec := Verifies.all fA (Verifies.all (yields_fst.comp fS)
    (Verifies.all ((yields_fst.comp yields_fst).comp fS)
      (verifies_le ((before.comp yields_fst).add (yields_const 1)) (after.comp yields_fst))))
  exact ⟨_, (listsJ.and (listsS.and (instOk.and (ops.and prec)))).iff fun _ => Iff.rfl⟩

/-! ### Soundness and completeness of the certificate condition -/

private theorem sound {i : Inst} {c : Cert} (h : Accepts (i, c)) :
    WellFormed i ∧ MultipurposeFlowShopPrecedenceMakespanFeasible i := by
  obtain ⟨hJ, hS, ⟨hr, hR, hM, hD, hP, hA⟩, hop, hpr⟩ := h
  have memJ (j : Job i) : (j : ℕ) ∈ c.2.2.2 := hJ.mem j.isLt
  have memS (s : Stage i) : (s : ℕ) ∈ c.2.2.1 := hS.mem s.isLt
  have ok (j : Job i) (s : Stage i) := hop j (memJ j) s (memS s)
  refine ⟨⟨⟨List.ne_nil_of_length_pos hr, fun M hm => (hM M hm).2, ?_⟩,
    fun M hm => List.ne_nil_of_length_pos (hM M hm).1,
    fun job hj => ⟨(hP job hj).1.trans hR.symm, (hP job hj).2⟩,
    fun q hq => ⟨(hA q hq).1, (hA q hq).2.1⟩, ?_⟩, ?_⟩
  · -- The stage machine sets are different as sets.
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro s s' hs hs' hlt he
    rw [List.length_map] at hs hs'
    rw [List.getElem_map, List.getElem_map] at he
    have hmem (k : ℕ) : k ∈ machines (i, c) s ↔ k ∈ machines (i, c) s' := by
      rw [machines, machines, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hs',
        ← List.mem_toFinset, he, List.mem_toFinset]
    exact Nat.ne_of_lt hlt (hD s (memS ⟨s, hs⟩) s' (memS ⟨s', hs'⟩)
      (fun k hk => ⟨k, (hmem k).mp hk, rfl⟩) (fun k hk => ⟨k, (hmem k).mpr hk, rfl⟩))
  · -- The listed pairs form a strict order.
    refine { irrefl := fun a ha => (hA _ ha).2.2.1 rfl, trans := fun a b d hab hbd => ?_ }
    obtain ⟨q, hq, h₁, h₂⟩ := (hA _ hab).2.2.2 _ hbd rfl
    obtain ⟨u, v⟩ := q
    dsimp only at h₁ h₂
    subst h₁ h₂
    exact hq
  · -- The schedule.
    refine ⟨fun j s => (entry (i, c) j s).1, fun j s => ⟨(entry (i, c) j s).2, (ok j s).1⟩,
      ⟨⟨fun j s => ?_, fun j s hs => (ok j s).2.2.2.1 hs, fun j s j' s' hne he => ?_⟩,
        fun j k hjk s => Finset.sup_le fun s' _ => hpr _ hjk s (memS s) s' (memS s')⟩,
      fun j => Finset.sup_le fun s _ => (ok j s).2.2.1⟩
    · obtain ⟨k, hk, hke⟩ := (ok j s).2.1
      rw [machines, List.getD_eq_getElem _ _ s.isLt] at hk
      rw [List.get_eq_getElem]
      change (entry (i, c) j s).2 ∈ i.2.1[(s : ℕ)]
      exact hke ▸ hk
    · have hm : (entry (i, c) j s).2 = (entry (i, c) j' s').2 := congrArg Fin.val he
      simp only [Finset.disjoint_left, Finset.mem_Ico]
      intro t ht ht'
      obtain ⟨h₁, h₂⟩ := (ok j s).2.2.2.2 j' (memJ j') s' (memS s') hm (by omega)
      exact hne (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

-- The certificate of a schedule.
private def certOf (i : Inst) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) : Cert :=
  (List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s : ℕ)), i.2.1.length,
    List.range i.2.1.length, List.range i.2.2.1.length)

private theorem accepts_certOf {i : Inst} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1} (hs : IsPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 σ a)
    (hK : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    Accepts (i, certOf i σ a) := by
  obtain ⟨⟨hne, hk, hnd⟩, hM, hP, hb, hso⟩ := hw
  have := hso
  obtain ⟨⟨hin, hch, hdj⟩, hpr⟩ := hs
  have hop (j s : ℕ) (hj : j < i.2.2.1.length) (hs : s < i.2.1.length) :
      entry (i, certOf i σ a) j s = (σ ⟨j, hj⟩ ⟨s, hs⟩, (a ⟨j, hj⟩ ⟨s, hs⟩ : ℕ)) := by
    simp [entry, certOf, List.getD_eq_getElem?_getD, hj, hs]
  have hidx (n : ℕ) : Lists n (List.range n) := ⟨fun h => ⟨0, List.mem_range.mpr h, rfl⟩,
    fun j hj => ⟨List.mem_range.mp hj, fun h => ⟨j + 1, List.mem_range.mpr h, rfl⟩⟩⟩
  have hle (j : Job i) (s : Stage i) : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  have hset (s : ℕ) (hs : s < i.2.1.length) : machines (i, certOf i σ a) s = i.2.1[s] :=
    List.getD_eq_getElem _ _ hs
  refine ⟨hidx _, hidx _, ⟨List.length_pos_iff.mpr hne, rfl,
    fun M hm => ⟨List.length_pos_iff.mpr (hM M hm), hk M hm⟩, ?_, hP, ?_⟩, ?_, ?_⟩
  · -- Different stages have different machine sets.
    intro s hs s' hs' h₁ h₂
    have hs := List.mem_range.mp hs
    have hs' := List.mem_range.mp hs'
    rw [hset s hs, hset s' hs'] at h₁ h₂
    have he : (i.2.1.map List.toFinset)[s]'(by simpa using hs) =
        (i.2.1.map List.toFinset)[s']'(by simpa using hs') := by
      rw [List.getElem_map, List.getElem_map]
      ext k
      simp only [List.mem_toFinset]
      exact ⟨fun hk => by obtain ⟨k', hk', rfl⟩ := h₁ k hk; exact hk',
        fun hk => by obtain ⟨k', hk', rfl⟩ := h₂ k hk; exact hk'⟩
    have hp := List.pairwise_iff_getElem.mp hnd
    rcases Nat.lt_trichotomy s s' with hlt | heq | hgt
    · exact absurd he (hp s s' _ _ hlt)
    · exact heq
    · exact absurd he.symm (hp s' s _ _ hgt)
  · -- The listed pairs.
    rintro ⟨u, v⟩ hq
    obtain ⟨hu, hv⟩ := hb _ hq
    refine ⟨hu, hv, fun he => ?_, fun q' hq' he => ?_⟩
    · dsimp only at he
      subst he
      exact irrefl_of (Prec i.2.2.2.1) ⟨u, hu⟩ hq
    · obtain ⟨u', v'⟩ := q'
      dsimp only at he
      subst he
      obtain ⟨-, hv'⟩ := hb _ hq'
      exact ⟨(u, v'), trans_of (Prec i.2.2.2.1) (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) (c := ⟨v', hv'⟩)
        hq hq', rfl, rfl⟩
  · -- The operations.
    intro j hj s hs
    have hj := List.mem_range.mp hj
    have hs := List.mem_range.mp hs
    rw [OpOk, hop j s hj hs]
    refine ⟨(a _ _).isLt, ⟨_, ?_, rfl⟩, (hle _ _).trans (hK _), fun hs' => ?_,
      fun j' hj' s' hs' hm he => ?_⟩
    · rw [hset s hs]
      exact hin _ _
    · rw [hop j (s + 1) hj hs']
      exact hch _ _ hs'
    · have hj' := List.mem_range.mp hj'
      have hs' := List.mem_range.mp hs'
      rw [hop j' s' hj' hs'] at hm he
      by_contra hn
      have hd := hdj ⟨j, hj⟩ ⟨s, hs⟩ ⟨j', hj'⟩ ⟨s', hs'⟩ (fun h => hn ⟨congrArg (·.1.1) h,
        congrArg (·.2.1) h⟩) (Fin.ext hm)
      simp only [Finset.disjoint_left, Finset.mem_Ico] at hd
      exact hd ⟨le_rfl, Nat.lt_succ_self _⟩ ⟨by omega, by omega⟩
  · -- The precedence conditions.
    rintro ⟨u, v⟩ hq s hs s' hs'
    obtain ⟨hu, hv⟩ := hb _ hq
    have hs := List.mem_range.mp hs
    have hs' := List.mem_range.mp hs'
    dsimp only
    rw [hop u s' hu hs', hop v s hv hs]
    exact (hle _ _).trans (hpr ⟨u, hu⟩ ⟨v, hv⟩ hq ⟨s, hs⟩)

/-! ### The length of the certificate -/

private theorem certOf_length_le {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin i.1} (hσ : ∀ j s, σ j s ≤ i.2.2.2.2) :
    (bitEncode (certOf i σ a)).length ≤ 60 * (x.length + 1) ^ 3 := by
  set y := x.length + 1 with hy
  obtain ⟨m, μ, P, A, K⟩ := i
  obtain ⟨x₁, y₁, rfl, hm, h₁⟩ := decoded_pair_parts hx
  have hμ := decoded_fst_list_length_le h₁
  obtain ⟨x₂, y₂, rfl, -, h₂⟩ := decoded_pair_parts h₁
  have hP := decoded_fst_list_length_le h₂
  obtain ⟨x₃, y₃, rfl, -, h₃⟩ := decoded_pair_parts h₂
  obtain ⟨x₄, y₄, rfl, -, h₄⟩ := decoded_pair_parts h₃
  have sm := size_decodeNat_le x₁
  have sK := size_decodeNat_le y₄
  rw [show decodeNat x₁ = m from Option.some.inj hm] at sm
  rw [show decodeNat y₄ = K from Option.some.inj h₄] at sK
  simp only [List.length_append, length_delimit] at hy hμ hP
  have hr : μ.length ≤ y := by omega
  have hn : P.length ≤ y := by omega
  have hsm : m.size ≤ y := by omega
  have hsK : K.size ≤ y := by omega
  -- One operation, one row, the rows.
  have hrow (j : Fin P.length) :
      (bitEncode (List.ofFn fun s => (σ j s, (a j s : ℕ)))).length ≤ y * (6 * y + 3) := by
    refine (length_encode_list_le _ (3 * y + 1) fun e he => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp he
      change (delimit (bitEncode (σ j s)) ++ bitEncode (a j s : ℕ)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.length_bitEncode]
      have h₁ := (Nat.size_le_size (hσ j s)).trans hsK
      have h₂ := (Nat.size_le_size (a j s).isLt.le).trans hsm
      omega
    · rw [List.length_ofFn]
      exact (Nat.mul_le_mul_right _ hr).trans_eq (by ring)
  have eT := length_encode_list_le (List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s : ℕ)))
    (y * (6 * y + 3)) fun row hrow' => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow'
      exact hrow j
  rw [List.length_ofFn] at eT
  have eR : (bitEncode μ.length).length ≤ y := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hr
  have eS := bounded_nat_list_encode_length_le (List.range μ.length) y (by simpa using hr)
    fun v hv => (List.mem_range.mp hv).trans_le hr
  have eJ := bounded_nat_list_encode_length_le (List.range P.length) y (by simpa using hn)
    fun v hv => (List.mem_range.mp hv).trans_le hn
  change (delimit (bitEncode (List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s : ℕ)))) ++
    (delimit (bitEncode μ.length) ++ (delimit (bitEncode (List.range μ.length)) ++
      bitEncode (List.range P.length)))).length ≤ 60 * y ^ 3
  simp only [List.length_append, length_delimit]
  have h₁ := Nat.mul_le_mul_right (2 * (y * (6 * y + 3)) + 1) hn
  have hy1 : 1 ≤ y := by omega
  nlinarith

/-! ### The verifier -/

/-- **`FMPM|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopPrecedenceMakespan_mem_NP :
    multipurposeFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨t, ht⟩ := exists_verifier
  have hn := polyDecodable_nat
  have hData : PolyDecodable Data := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn))
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn)))
      (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list hn))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hjoin := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 3,
    fun q => (bitDecode (α := Data) (delimit q.1 ++ q.2)).isSome && t (delimit q.1 ++ q.2),
    polyFromRaw (hjoin.comp (IsPolyTime.combine Bool.and
      (hData _ Cslib.Complexity.isPolyTime_id) ht.1)) fun q => ?_, fun x => ?_⟩
  · obtain ⟨u, w⟩ := q
    have he : bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, id_eq]
  cases hx : bitDecode (α := Inst) x with
  | none => simp [multipurposeFlowShopPrecedenceMakespanDec, hx, bitDecode_pair]
  | some i =>
    simp only [multipurposeFlowShopPrecedenceMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hK⟩
      have hd : bitDecode (α := Data) (delimit x ++ bitEncode (certOf i σ a)) =
          some (i, certOf i σ a) := by
        simp [bitDecode_pair, hx, bitDecode_bitEncode]
      refine ⟨bitEncode (certOf i σ a), ?_, ?_⟩
      · have hb := certOf_length_le (a := a) hx fun j s => (Nat.le_succ _).trans
          ((Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)).trans (hK j))
        simpa using hb
      · simp only [hd, Option.isSome_some, Bool.true_and]
        exact (ht.2 hd).mpr (accepts_certOf hw hs hK)
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [bitDecode_pair, hx, hc] at hv
      | some c =>
        have hd : bitDecode (α := Data) (delimit x ++ w) = some (i, c) := by
          simp [bitDecode_pair, hx, hc]
        simp only [hd, Option.isSome_some, Bool.true_and] at hv
        exact sound ((ht.2 hd).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan
