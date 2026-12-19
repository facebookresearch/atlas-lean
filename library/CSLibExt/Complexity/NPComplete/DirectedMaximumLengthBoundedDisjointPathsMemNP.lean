/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2

/-!
# DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP

The certificate lists just the internal vertices of each path, in order. An empty row
stands for the direct arc and may occur at most once. The first internal vertices are
distinct heads of input arcs, so the number of rows is bounded even for a sparse graph
whose binary vertex count is large. Each row itself is a list of distinct arc heads.

To check a symmetric irreflexive relation on the elements of a list, `pairCheck` first
rejects repeated raw frames. It then compares every two different payloads by decoded
value. This also catches duplicates written with different binary representations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths

open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := DirectedMaximumLengthBoundedDisjointPathsInstance
private abbrev Bits := List Bool

/-! ### Certificates and their size -/

private def route (s t : ℕ) (p : List ℕ) := s :: (p ++ [t])

private def Good (E : List (ℕ × ℕ)) (s t k : ℕ) (p : List ℕ) : Prop :=
  IsDirectedPath E s t (route s t p) ∧ (route s t p).length ≤ k + 1

private def Separate (p q : List ℕ) : Prop :=
  p.Disjoint q ∧ ¬(p = [] ∧ q = [])

private theorem separate_symm {p q : List ℕ} (h : Separate p q) : Separate q p :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

private theorem separate_heads {p q : List ℕ} (h : Separate p q) : p.head? ≠ q.head? := by
  cases p <;> cases q <;> simp_all [Separate, List.disjoint_left]

private def Valid (i : Input) (ps : List (List ℕ)) : Prop :=
  ps.length = i.2.2.2.2.1 ∧ ps.Pairwise Separate ∧
    ∀ p ∈ ps, Good i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.2 p

private theorem feasible_iff {i : Input} (hw : WellFormed i) :
    DirectedMaximumLengthBoundedDisjointPathsFeasible i ↔ ∃ ps, Valid i ps := by
  obtain ⟨n, E, s, t, j, k⟩ := i
  have hst : s ≠ t := hw.2.2.2.1
  unfold DirectedMaximumLengthBoundedDisjointPathsFeasible Valid
  dsimp only
  constructor
  · rintro ⟨f, hi, hg, hd⟩
    have split (a : Fin j) : ∃ p, f a = route s t p := by
      obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (hg a).1.1
      have he := (hg a).1.2.1
      rw [hl] at he ⊢
      cases l with
      | nil => exact (hst (Option.some.inj he)).elim
      | cons u l =>
        obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_cons_cons ▸ he :
          (u :: l).getLast? = some t)
        exact ⟨p, congrArg (s :: ·) hp⟩
    choose g h using split
    refine ⟨List.ofFn g, List.length_ofFn, List.pairwise_ofFn.mpr ?_, ?_⟩
    · intro a b hab
      refine ⟨List.disjoint_left.mpr ?_, ?_⟩
      · intro v ha hb
        have hn := (hg a).1.2.2.1
        rw [h, route, List.nodup_cons, List.nodup_append] at hn
        have hv := hd a b hab.ne v (by simp [h, route, ha]) (by simp [h, route, hb])
        rcases hv with rfl | rfl
        · exact hn.1 (List.mem_append_left _ ha)
        · exact hn.2.2.2 _ ha _ (by simp) rfl
      · rintro ⟨ha, hb⟩
        exact hab.ne (hi (by rw [h a, h b, ha, hb]))
    · intro p hp
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      simpa only [Good, ← h a] using hg a
  · rintro ⟨ps, rfl, hsep, hgood⟩
    have hs {a b : Fin ps.length} (hne : a ≠ b) : Separate (ps.get a) (ps.get b) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hsep.rel_get_of_lt h
      · exact separate_symm (hsep.rel_get_of_lt h)
    refine ⟨fun a => route s t (ps.get a), ?_, fun a => hgood _ (ps.get_mem a), ?_⟩
    · intro a b he
      by_contra hne
      have heq := List.append_cancel_right (List.cons.inj he).2
      exact separate_heads (hs hne) (congrArg List.head? heq)
    · intro a b hne v ha hb
      simp [route] at ha hb
      exact ha.elim Or.inl fun h₁ => hb.elim Or.inl fun h₂ =>
        h₁.elim (fun h₃ => h₂.elim (fun h₄ => ((hs hne).1 h₃ h₄).elim) Or.inr) Or.inr

private theorem internal_subset {E : List (ℕ × ℕ)} {s t k : ℕ} {p : List ℕ}
    (h : Good E s t k p) : p ⊆ E.map Prod.snd := by
  have hc := h.1.2.2.2
  unfold route at hc
  clear h
  induction p generalizing s with
  | nil => simp
  | cons v p ih =>
    obtain ⟨ha, hb⟩ := List.isChain_cons_cons.mp hc
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_map.mpr ⟨(s, w), ha, rfl⟩
    · exact ih hb hw

private theorem cert_bound {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) {ps : List (List ℕ)} (h : Valid i ps) :
    (bitEncode ps).length ≤ 8 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, s, t, j, k⟩ := i
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨u, r, rfl, hu, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hu : decodeNat u = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le u).trans
    simp only [List.length_append, length_delimit]
    omega
  obtain ⟨-, hs, hg⟩ := h
  dsimp only at hg
  have hrows : ps.length ≤ x.length + 1 := by
    have hd : (ps.map List.head?).Nodup := List.pairwise_map.mpr (hs.imp separate_heads)
    have hsub : ps.map List.head? ⊆ none :: (E.map Prod.snd).map some := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      cases p with
      | nil => exact List.mem_cons_self
      | cons u p =>
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨u, internal_subset (hg _ hp) List.mem_cons_self, rfl⟩)
    simpa using (hd.subperm hsub).length_le.trans (by simpa using Nat.succ_le_succ hE :
      (none :: (E.map Prod.snd).map some).length ≤ x.length + 1)
  have hlen : (bitEncode ps).length ≤
      ps.length * (2 * (x.length * (2 * (x.length + 1) + 1)) + 1) := by
    clear hs hrows
    induction ps with
    | nil => simp; rfl
    | cons p ps ih =>
      have hp := hg p List.mem_cons_self
      have ht := ih fun q hq => hg q (List.mem_cons_of_mem _ hq)
      have hsub := internal_subset hp
      have hd : p.Nodup := (List.nodup_cons.mp hp.1.2.2.1).2.of_append_left
      have hl : p.length ≤ x.length := (hd.subperm hsub).length_le.trans (by simpa using hE)
      have hb : (bitEncode p).length ≤ x.length * (2 * (x.length + 1) + 1) := by
        refine (list_nat_encode_length_le p (x.length + 1) ?_).trans (Nat.mul_le_mul_right _ hl)
        intro v hv
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hsub hv)
        exact (Nat.size_le_size (hw.1.2 e he).2.1.le).trans hn
      change (delimit (bitEncode p) ++ bitEncode ps).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul ps.length]
      omega
  apply hlen.trans
  apply (Nat.mul_le_mul_right _ hrows).trans
  ring_nf
  omega

/-! ### Pairwise tests on framed lists -/

private def uniqueFrames (x : Bits) := FrameCount.countCheck false x [true, true]

private theorem uniqueFrames_iff {x : Bits} {bs : List Bits} (hb : undelimitBlocks x = some bs) :
    uniqueFrames x = true ↔ bs.Nodup := by
  simp only [uniqueFrames, FrameCount.countCheck, hb, List.all_eq_true, List.length_cons,
    List.length_nil, beq_iff_eq, decide_eq_false_iff_not, List.nodup_iff_count_eq_one]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hm
  have := List.count_pos_iff.mpr hm
  omega

private def pairCheck (P : Bits → Bits → Bool) (x : Bits) :=
  uniqueFrames x && allF (fun u p => allF (fun a b => decide (a = b) || P a b) p u) x x

private theorem pairCheck_iff {α : Type} [BitstringEncoding α] {R : α → α → Prop}
    (hirr : ∀ a, ¬ R a a) (hsym : ∀ {a b}, R a b → R b a) {P : Bits → Bits → Bool}
    (hP : ∀ {p q a b}, bitDecode p = some a → bitDecode q = some b → (P p q = true ↔ R a b))
    {x : Bits} {l : List α} (hx : bitDecode x = some l) : pairCheck P x = true ↔ l.Pairwise R := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hl := hf.length_eq
  simp only [pairCheck, Bool.and_eq_true, uniqueFrames_iff hb, allF, hb, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.pairwise_iff_getElem]
  constructor
  · rintro ⟨hd, hall⟩ i j hi hj hij
    have hi' : i < bs.length := hl.symm ▸ hi
    have hj' : j < bs.length := hl.symm ▸ hj
    have hne := List.pairwise_iff_getElem.mp hd i j hi' hj' hij
    exact (hP (hf.get hi' hi) (hf.get hj' hj)).mp
      ((hall _ (List.getElem_mem hi') _ (List.getElem_mem hj')).resolve_left hne)
  · intro h
    have hp : bs.Pairwise (fun p q => p ≠ q ∧ P p q = true ∧ P q p = true) := by
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      have hi' : i < l.length := hl ▸ hi
      have hj' : j < l.length := hl ▸ hj
      have ha : bitDecode bs[i] = some l[i] := hf.get hi hi'
      have hc : bitDecode bs[j] = some l[j] := hf.get hj hj'
      have hr := h i j hi' hj' hij
      refine ⟨?_, (hP ha hc).mpr hr, (hP hc ha).mpr (hsym hr)⟩
      intro he
      rw [he, hc] at ha
      exact hirr _ (Option.some.inj ha ▸ hr)
    refine ⟨hp.imp fun h => h.1, fun p h₁ q h₂ => ?_⟩
    exact List.Pairwise.forall_of_forall_of_flip (R := fun a b => a = b ∨ P a b = true)
      (fun _ _ => .inl rfl) (hp.imp fun h => .inr h.2.1) (hp.imp fun h => .inr h.2.2) h₁ h₂

private theorem polyPairCheck {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) {x : Bits → Bits}
    (hx : IsPolyTime x) : IsPolyTime fun s => pairCheck P (x s) := by
  have hu {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime fun s => uniqueFrames (f s) :=
    (polyPair hf (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have he : IsPolyTime fun s => decide (firstFrame s = afterFrame s) := by
    have ht := polyNotB (hu (polyPack polyFirstFrame (polyAfterFrame.comp polyDelimit)))
    convert ht using 1
    funext s
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true]
    have hb := undelimitBlocks_flatten_delimit [firstFrame s, afterFrame s]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hb
    simp [uniqueFrames_iff hb]
  have hp : IsPolyTime fun s => allF (fun a b => decide (a = b) || P a b)
      (afterFrame s) (firstFrame s) :=
    polyAllF (combine Bool.or he hP) polyAfterFrame polyFirstFrame
  exact combine Bool.and (hu hx) (polyAllF hp hx hx)

/-! ### Tests on raw rows and arcs -/

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    (hx : bitDecode x = some l) {P : Bits → Bits → Bool} {R : α → Prop}
    (h : ∀ {p a}, bitDecode p = some a → (P c p = true ↔ R a)) :
    allF P c x = true ↔ ∀ a ∈ l, R a := by
  classical
  rw [allF_decode (Q := fun a => decide (R a)) hx (fun p a hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h hp]), List.all_eq_true]
  simp only [decide_eq_true_eq]

private def diff (p q : Bits) := !decide (decodeNat p = decodeNat q)

private def apart (p q : Bits) :=
  allF (fun r a => allF diff a r) q p && !(p.isEmpty && q.isEmpty)

private theorem empty_iff {p : Bits} {a : List ℕ} (hp : bitDecode p = some a) :
    p.isEmpty = true ↔ a = [] := by
  rw [decode_list_nat] at hp
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hp
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => simp
  | cons b bs => simp [List.isEmpty_iff, ← List.length_eq_zero_iff, length_delimit]

private theorem apart_iff {p q : Bits} {a b : List ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : apart p q = true ↔ Separate a b := by
  rw [apart, Bool.and_eq_true, Separate, List.disjoint_iff_ne]
  apply and_congr
  · apply all_iff hp
    intro x v hx
    apply all_iff hq
    intro y w hy
    simp [diff, Option.some.inj hx, Option.some.inj hy]
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, empty_iff hp, empty_iff hq]

private def sameArc (p q : Bits) :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private theorem sameArc_iff {p q : Bits} {a b : ℕ × ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : sameArc p q = true ↔ a = b := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  simp [sameArc, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    Option.some.inj hd, Prod.ext_iff]

private def step (e u v : Bits) := anyF sameArc (delimit u ++ v) e

private theorem step_eq {e : Bits} {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    (u v : Bits) : step e u v = decide ((decodeNat u, decodeNat v) ∈ E) := by
  have hd : bitDecode (delimit u ++ v) = some (decodeNat u, decodeNat v) := by
    change (match undelimit (delimit u ++ v) with
      | none => none
      | some (a, b) => some (decodeNat a, decodeNat b)) = _
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr rfl]
  rw [step, anyF_decode (Q := fun a => decide ((decodeNat u, decodeNat v) = a)) he
    (fun q a hq => by rw [Bool.eq_iff_iff, sameArc_iff hd hq, decide_eq_true_eq])]
  rw [Bool.eq_iff_iff]
  simp

private def row (e s t k p : Bits) :=
  pairCheck diff (delimit s ++ (p ++ delimit t)) &&
    all2 step e (delimit s ++ p) (p ++ delimit t) &&
    !frameLt k (delimit s ++ p)

private theorem chain_iff (E : List (ℕ × ℕ)) (s t : ℕ) (p : List ℕ) :
    (((s :: p).zip (p ++ [t])).all fun a => decide (a ∈ E)) = true ↔
      (route s t p).IsChain (fun a b => (a, b) ∈ E) := by
  induction p generalizing s with
  | nil => simp [route, List.isChain_cons_cons]
  | cons u p ih =>
    simp only [route, List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, List.isChain_cons_cons]
    exact and_congr_right fun _ => ih u

private theorem row_iff {e p : Bits} {E : List (ℕ × ℕ)} {a : List ℕ} (he : bitDecode e = some E)
    (hp : bitDecode p = some a) (s t k : Bits) :
    row e s t k p = true ↔ Good E (decodeNat s) (decodeNat t) (decodeNat k) a := by
  have hcons {r : Bits} {b : List ℕ} (hr : bitDecode r = some b) :
      bitDecode (delimit s ++ r) = some (decodeNat s :: b) := by
    rw [decode_list_nat] at hr ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [blocks_decode_sound hb, ← List.flatten_cons, ← List.map_cons,
      undelimitBlocks_flatten_delimit]
    rfl
  have ht : bitDecode (p ++ delimit t) = some (a ++ [decodeNat t]) := by
    rw [decode_list_nat] at hp ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [blocks_decode_sound hb]
    have h := undelimitBlocks_flatten_delimit (bs ++ [t])
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil] at h
    simp [h]
  have hd : pairCheck diff (delimit s ++ (p ++ delimit t)) = true ↔
      (route (decodeNat s) (decodeNat t) a).Nodup := by
    apply pairCheck_iff (R := (· ≠ ·)) (fun _ h => h rfl) (fun h => Ne.symm h) _ (hcons ht)
    intro u v b c hb hc
    simp [diff, Option.some.inj hb, Option.some.inj hc]
  rw [row, Bool.and_eq_true, Bool.and_eq_true, hd, frameLt_decode (hcons hp),
    all2_decode (Q := fun b c => decide ((b, c) ∈ E)) (hcons hp) ht (fun u v b c hb hc => by
      rw [step_eq he, Option.some.inj hb, Option.some.inj hc]), Bool.and_eq_true, chain_iff]
  have hl : (decodeNat s :: (a ++ [decodeNat t])).getLast? = some (decodeNat t) :=
    List.getLast?_eq_some_iff.mpr ⟨decodeNat s :: a, rfl⟩
  simp [Good, IsDirectedPath, route, hl, and_assoc]

/-! ### The verifier -/

private def arcsOK (n e : Bits) :=
  pairCheck (fun a b => !sameArc a b) e && allF (fun u a =>
    decide (decodeNat (firstFrame a) < decodeNat u) &&
    decide (decodeNat (afterFrame a) < decodeNat u) && diff (firstFrame a) (afterFrame a)) n e

private def fieldsOK (n s t j k : Bits) :=
  decide (decodeNat s < decodeNat n) && decide (decodeNat t < decodeNat n) && diff s t &&
    decide (decodeNat [] < decodeNat j) && !decide (decodeNat n < decodeNat j) &&
    decide (decodeNat [] < decodeNat k) && !decide (decodeNat n < decodeNat k)

private def rowsOK (x p : Bits) :=
  row (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (afterFrame (afterFrame (afterFrame (afterFrame x)))) p

private def check (x w : Bits) :=
  let n := firstFrame x
  let r := afterFrame x
  let e := firstFrame r
  let s := firstFrame (afterFrame r)
  let t := firstFrame (afterFrame (afterFrame r))
  let jk := afterFrame (afterFrame (afterFrame r))
  let j := firstFrame jk
  let k := afterFrame jk
  (arcsOK n e && fieldsOK n s t j k) &&
    (frameCountEq j w && pairCheck apart w && allF rowsOK r w)

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List (List ℕ)) q.2).isSome &&
    check q.1 q.2

private theorem arcsOK_iff {e : Bits} {E : List (ℕ × ℕ)} (he : bitDecode e = some E) (n : Bits) :
    arcsOK n e = true ↔ E.Nodup ∧ ∀ a ∈ E,
      a.1 < decodeNat n ∧ a.2 < decodeNat n ∧ a.1 ≠ a.2 := by
  rw [arcsOK, Bool.and_eq_true]
  apply and_congr
  · apply pairCheck_iff (R := (· ≠ ·)) (fun _ h => h rfl) (fun h => Ne.symm h) _ he
    intro p q a b ha hb
    rw [Bool.not_eq_true', ← Bool.not_eq_true, sameArc_iff ha hb]
  · apply all_iff he
    intro p a ha
    obtain ⟨hl, hr⟩ := decode_pair_fields ha
    simp [diff, Option.some.inj hl, Option.some.inj hr, and_assoc]

private theorem check_iff {x w : Bits} {i : Input} {ps : List (List ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ps) :
    check x w = true ↔ WellFormed i ∧ Valid i ps := by
  obtain ⟨n, E, s, t, j, k⟩ := i
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, h₃⟩ := decode_pair_fields h₂
  obtain ⟨ht, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hj, hk⟩ := decode_pair_fields h₄
  have ha : pairCheck apart w = true ↔ ps.Pairwise Separate := by
    refine pairCheck_iff ?_ separate_symm (fun hp hq => apart_iff hp hq) hw
    exact fun _ h => separate_heads h rfl
  have hr : allF rowsOK (afterFrame x) w = true ↔ ∀ p ∈ ps, Good E s t k p := by
    apply all_iff hw
    intro p a hp
    rw [rowsOK, row_iff he hp, Option.some.inj hs, Option.some.inj ht, Option.some.inj hk]
  simp only [check, Bool.and_eq_true, arcsOK_iff he, fieldsOK, diff, frameCountEq_decode hw,
    hr, ha, Option.some.inj hn, Option.some.inj hs, Option.some.inj ht, Option.some.inj hj,
    Option.some.inj hk, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt,
    WellFormed, Valid, and_assoc]
  rfl

private theorem polySameArc : IsPolyTime fun z => sameArc (firstFrame z) (afterFrame z) :=
  combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyRow : IsPolyTime fun z => rowsOK (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hdiff : IsPolyTime fun z => diff (firstFrame z) (afterFrame z) := polyNotB (polyNatEq f a)
  have heq := polySameArc
  have hstep : IsPolyTime fun z => step (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := polyAnyF heq (polyPack (a.comp f) (a.comp a)) f
  have he := f.comp f
  have hs := (f.comp a).comp f
  have ht := ((f.comp a).comp a).comp f
  have hk := (((f.comp a).comp a).comp a).comp a
  have hpt := polyAppend a (ht.comp polyDelimit)
  exact combine Bool.and (combine Bool.and (polyPairCheck hdiff (polyPack hs hpt))
    (polyAll2 hstep he (polyPack hs a) hpt)) (polyNotB (polyFrameLt hk (polyPack hs a)))

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun z => check (X z) (W z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := hx.comp f
  have hr := hx.comp a
  have he := hr.comp f
  have hs := (hr.comp a).comp f
  have ht := ((hr.comp a).comp a).comp f
  have hjk := ((hr.comp a).comp a).comp a
  have hj := hjk.comp f
  have hk := hjk.comp a
  have heq := polySameArc
  have harcs : IsPolyTime fun z => arcsOK (firstFrame (X z)) (firstFrame (afterFrame (X z))) :=
    combine Bool.and (polyPairCheck (P := fun p q => !sameArc p q) (polyNotB heq) he)
      (polyAllF (P := fun u p => decide (decodeNat (firstFrame p) < decodeNat u) &&
          decide (decodeNat (afterFrame p) < decodeNat u) && diff (firstFrame p) (afterFrame p))
        (combine Bool.and (combine Bool.and (polyNatLt (a.comp f) f) (polyNatLt (a.comp a) f))
          (polyNotB (polyNatEq (a.comp f) (a.comp a)))) hn he)
  have hz := polyConst []
  have hfields := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatLt hs hn) (polyNatLt ht hn))
      (polyNotB (polyNatEq hs ht))) (polyNatLt hz hj)) (polyNotB (polyNatLt hn hj)))
        (polyNatLt hz hk)) (polyNotB (polyNatLt hn hk))
  have hd : IsPolyTime fun z => diff (firstFrame z) (afterFrame z) := polyNotB (polyNatEq f a)
  have hap : IsPolyTime fun z => apart (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyAllF (P := fun r p => allF diff p r) (polyAllF hd a f) a f)
      (polyNotB (combine Bool.and (f.comp polyIsEmpty) (a.comp polyIsEmpty)))
  exact combine Bool.and (combine Bool.and harcs hfields) (combine Bool.and
    (combine Bool.and (polyFrameCountEq hj hw) (polyPairCheck hap hw)) (polyAllF polyRow hr hw))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hi : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn hn)) (polyDecodable_prod hn
      (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  have hc := polyDecodable_list (polyDecodable_list hn)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-- **DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem directedMaximumLengthBoundedDisjointPaths_mem_NP :
    directedMaximumLengthBoundedDisjointPathsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [directedMaximumLengthBoundedDisjointPathsDec, hx, verify]
  | some i =>
    simp only [directedMaximumLengthBoundedDisjointPathsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ps, hp⟩ := (feasible_iff hw).mp hf
      refine ⟨bitEncode ps, by simpa using cert_bound hx hw hp, ?_⟩
      simpa [verify, hx, bitDecode_bitEncode] using
        (check_iff hx (bitDecode_bitEncode ps)).mpr ⟨hw, hp⟩
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := List (List ℕ)) w with
      | none => simp [verify, hc] at hv
      | some ps =>
        simp only [verify, Bool.and_eq_true] at hv
        obtain ⟨hw, hp⟩ := (check_iff hx hc).mp hv.2
        exact ⟨hw, (feasible_iff hw).mpr ⟨ps, hp⟩⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths
