/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Side-adjacent OREDANGO belongs to NP

Source:
T. Takahata, N. Minamikawa and T. Okuno, "Computational Complexity and Integer Programming
Formulation of the Oredango Puzzle", arXiv:2503.10393v1 (2025) (Section 1, rules (a)-(d), p. 1;
Theorem 1.1, p. 3). In the source a skewer may also join diagonally adjacent circles (Section 1,
Figure 1, p. 2); `oredangoDec` (`OredangoDefs.SideAdjacent`) restricts skewers to orthogonally
side-adjacent cells, and NP membership of this orthogonal-only variant is derived here.
-/
module

public import CSLibExt.Complexity.NPComplete.OredangoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Sort

/-!
# Side-adjacent OREDANGO belongs to NP

This module proves NP membership for `oredangoDec`, the orthogonal-only (side-adjacent) variant of
OREDANGO defined in `CSLibExt.Complexity.NPComplete.OredangoDefs` via `SideAdjacent`. In Takahata,
Minamikawa and Okuno (arXiv:2503.10393v1, Section 1, Figure 1, p. 2), skewers may also join
diagonally adjacent circles; `oredangoDec` keeps the existing `SideAdjacent` restriction and rejects
diagonal skewers as malformed.

A certificate for a side-adjacent Oredango instance `(m, n, S)` is a pair `(W, B)`:
* `W : List ((ℕ × ℕ) × Bool)` lists every circle of the instance paired with its color, sorted
  strictly in lexicographic order of `(row, column)`. Strict sorting witnesses that `W` has no
  duplicate cells; checking equal length and mutual inclusion against the flattened list of circles
  then witnesses `(circles i).Nodup`.
* `B : List (List Bool)` lists the circle colors along each skewer in lockstep with `S`, checked
  against `W` so that skewer rules (a) and (b) are tested directly on each skewer's bit list.

`check` runs in polynomial time on canonically encoded instance-certificate pairs. A passing
pair witnesses well-formedness and feasibility. For every well-formed instance and every coloring
satisfying rules (a)-(d), `certOf` produces a passing certificate whose canonical encoding is at
most four times as long as the canonical encoding of the instance. The shared `mem_NP_of_polyRaw`
theorem handles decoding and canonicalization for arbitrary input bitstrings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Oredango

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
  (length_bitEncode_prod length_bitEncode_cons length_bitEncode_bool)

/-! ### Decoded verifier -/

private abbrev Certificate := List ((ℕ × ℕ) × Bool) × List (List Bool)

private def lexLt (p q : (ℕ × ℕ) × Bool) : Bool :=
  decide (p.1.1 < q.1.1) || (decide (p.1.1 = q.1.1) && decide (p.1.2 < q.1.2))

private def sideAdjBool (a b : ℕ × ℕ) : Bool :=
  (decide (a.1 = b.1) && (decide (a.2 + 1 = b.2) || decide (b.2 + 1 = a.2))) ||
    (decide (a.2 = b.2) && (decide (a.1 + 1 = b.1) || decide (b.1 + 1 = a.1)))

private def noThreeBool (bs : List Bool) : Bool :=
  (bs.zip (bs.tail.zip bs.tail.tail)).all fun p => !decide (p.1 = p.2.1 ∧ p.2.1 = p.2.2)

private def cellEqBool (a b : ℕ × ℕ) : Bool :=
  decide (a.1 = b.1) && decide (a.2 = b.2)

private def skewerOk (W : List ((ℕ × ℕ) × Bool)) (s : List (ℕ × ℕ) × Bool × ℕ)
    (bs : List Bool) : Bool :=
  !s.1.isEmpty &&
    (s.1.zip s.1.tail).all (fun p => sideAdjBool p.1 p.2) &&
    decide (s.1.length = bs.length) &&
    (s.1.zip bs).all (fun p => W.any fun q => cellEqBool q.1 p.1 && decide (q.2 = p.2)) &&
    (!s.2.1 || decide ((bs.filter id).length = s.2.2)) &&
    noThreeBool bs

/-- Coordinate selector for row (`false`) or column (`true`) rules: returns `(line, pos)`. -/
private def lineCoord (byCol : Bool) (c : ℕ × ℕ) : ℕ × ℕ :=
  if byCol then (c.2, c.1) else c

private def lineOk (byCol : Bool) (W : List ((ℕ × ℕ) × Bool)) : Bool :=
  W.all fun a => W.all fun b => W.all fun c =>
    let la := lineCoord byCol a.1
    let lb := lineCoord byCol b.1
    let lc := lineCoord byCol c.1
    !(decide (la.1 = lb.1) && decide (lb.1 = lc.1) &&
        decide (la.2 < lb.2) && decide (lb.2 < lc.2) &&
        decide (a.2 = b.2) && decide (b.2 = c.2)) ||
      W.any fun d =>
        let ld := lineCoord byCol d.1
        decide (ld.1 = la.1) &&
          ((decide (la.2 < ld.2) && decide (ld.2 < lb.2)) ||
            (decide (lb.2 < ld.2) && decide (ld.2 < lc.2)))

private def check (i : OredangoInstance) (cert : Certificate) : Bool :=
  let cs := circles i
  let W := cert.1
  let B := cert.2
  decide (0 < i.1) && decide (0 < i.2.1) &&
    (W.zip W.tail).all (fun p => lexLt p.1 p.2) &&
    decide (cs.length = W.length) &&
    cs.all (fun c => decide (c.1 < i.1) && decide (c.2 < i.2.1)) &&
    cs.all (fun c => W.any fun p => cellEqBool p.1 c) &&
    W.all (fun p => cs.any fun c => cellEqBool c p.1) &&
    decide (i.2.2.length = B.length) &&
    (i.2.2.zip B).all (fun p => skewerOk W p.1 p.2) &&
    lineOk false W && lineOk true W

/-! ### Soundness and completeness of the decoded verifier -/

private theorem isChain_iff_zip_tail {α : Type} (r : α → α → Bool) :
    ∀ l : List α,
      l.IsChain (fun a b => r a b = true) ↔ (l.zip l.tail).all (fun p => r p.1 p.2) = true
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    simp only [List.isChain_cons_cons, List.tail_cons, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, isChain_iff_zip_tail r (b :: t)]

private theorem sideAdjBool_eq_true (a b : ℕ × ℕ) :
    sideAdjBool a b = true ↔ SideAdjacent a b := by
  simp [sideAdjBool, SideAdjacent]

private theorem cellEqBool_eq_true (a b : ℕ × ℕ) :
    cellEqBool a b = true ↔ a = b := by
  cases a; cases b
  simp [cellEqBool]

private theorem noThreeBool_iff (bs : List Bool) :
    noThreeBool bs = true ↔
      ∀ k, (h : k + 2 < bs.length) → ¬ (bs[k] = bs[k + 1] ∧ bs[k + 1] = bs[k + 2]) := by
  simp only [noThreeBool, List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip,
    List.getElem_tail, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h k hk
    exact h k (by simp only [List.length_zip, List.length_tail]; omega)
  · intro h k hk
    simp only [List.length_zip, List.length_tail] at hk
    exact h k (by omega)

private theorem lexLt_trans {a b c : (ℕ × ℕ) × Bool}
    (h1 : lexLt a b = true) (h2 : lexLt b c = true) : lexLt a c = true := by
  simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  omega

private theorem pairwise_of_isChain_lexLt :
    ∀ {W : List ((ℕ × ℕ) × Bool)},
      W.IsChain (fun a b => lexLt a b = true) → W.Pairwise (fun a b => lexLt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    have hpw := pairwise_of_isChain_lexLt h.2
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.2 hpw⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lexLt_trans h.1 (hpw.1 x hx)

private theorem nodup_fst_of_pairwise_lexLt :
    ∀ {W : List ((ℕ × ℕ) × Bool)},
      W.Pairwise (fun a b => lexLt a b = true) → (W.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | a :: W, hp => by
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_fst_of_pairwise_lexLt hp.2⟩
    obtain ⟨b, hb, hfst⟩ := List.mem_map.1 hmem
    have hlt := hp.1 b hb
    simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hfst] at hlt
    omega

private theorem nodup_fst_of_lexLt_chain {W : List ((ℕ × ℕ) × Bool)}
    (h : (W.zip W.tail).all (fun p => lexLt p.1 p.2) = true) : (W.map Prod.fst).Nodup :=
  nodup_fst_of_pairwise_lexLt (pairwise_of_isChain_lexLt ((isChain_iff_zip_tail lexLt W).2 h))

private theorem nodup_of_same_elems_nodup {α : Type} {xs ys : List α}
    (hnd : ys.Nodup) (hlen : xs.length = ys.length)
    (hsub₁ : ∀ a ∈ xs, a ∈ ys) (hsub₂ : ∀ a ∈ ys, a ∈ xs) : xs.Nodup := by
  classical
  have hcard : xs.toFinset.card = xs.length := by
    have heq : xs.toFinset = ys.toFinset := by
      ext a
      simp only [List.mem_toFinset]
      exact ⟨hsub₁ a, hsub₂ a⟩
    rw [heq, List.toFinset_card_of_nodup hnd, hlen]
  exact Multiset.toFinset_card_eq_card_iff_nodup.1 hcard

private theorem map_eq_of_zip_mem {cs : List (ℕ × ℕ)} {bs : List Bool} {black : ℕ × ℕ → Bool}
    (hlen : cs.length = bs.length) (h : ∀ p ∈ cs.zip bs, black p.1 = p.2) :
    cs.map black = bs := by
  induction cs generalizing bs with
  | nil => cases bs with | nil => rfl | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
      simp [h.1, ih hlen h.2]

private theorem filter_length_eq_map_filter_id {α : Type} (f : α → Bool) (l : List α) :
    (l.filter f).length = ((l.map f).filter id).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hf : f a <;> simp [hf, ih]

/-- **Soundness.** A passing certificate witnesses a well-formed, feasible Oredango instance. -/
private theorem check_sound {i : OredangoInstance} {cert : Certificate}
    (h : check i cert = true) : WellFormed i ∧ OredangoFeasible i := by
  obtain ⟨m, n, S⟩ := i
  obtain ⟨W, B⟩ := cert
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, hWchain⟩, hlenCW⟩, hbounds⟩, hCW⟩, hWC⟩, hlenSB⟩, hsk⟩, hrow⟩, hcol⟩ :=
    h
  have hWnd : (W.map Prod.fst).Nodup := nodup_fst_of_lexLt_chain hWchain
  have hCW' := List.all_eq_true.1 hCW
  have hWC' := List.all_eq_true.1 hWC
  have hsub₁ : ∀ c ∈ circles (m, n, S), c ∈ W.map Prod.fst := fun c hc => by
    obtain ⟨p, hp, heq⟩ := List.any_eq_true.1 (hCW' c hc)
    exact List.mem_map.2 ⟨p, hp, (cellEqBool_eq_true _ _).1 heq⟩
  have hsub₂ : ∀ c ∈ W.map Prod.fst, c ∈ circles (m, n, S) := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨c', hc', heq⟩ := List.any_eq_true.1 (hWC' p hp)
    rwa [← (cellEqBool_eq_true _ _).1 heq]
  have hCnd : (circles (m, n, S)).Nodup :=
    nodup_of_same_elems_nodup hWnd (by simpa using hlenCW) hsub₁ hsub₂
  let black : ℕ × ℕ → Bool := fun c =>
    ((W.find? fun p => decide (p.1 = c)).map Prod.snd).getD false
  have hblack : ∀ p ∈ W, black p.1 = p.2 := by
    intro p hp
    have huniq : ∀ q ∈ W, q.1 = p.1 → q = p := fun q hq hfst =>
      ((List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hWnd)).1 hWnd) q hq p hp hfst
    cases hf : W.find? (fun q => decide (q.1 = p.1)) with
    | none =>
      have := List.find?_eq_none.1 hf p hp
      simp at this
    | some q =>
      have hqW := List.mem_of_find?_eq_some hf
      have hqf : q.1 = p.1 := by simpa using List.find?_some hf
      have hqp := huniq q hqW hqf
      subst hqp
      simp [black, hf]
  have hsk_all : ∀ s ∈ S, ∃ bs, (s, bs) ∈ S.zip B ∧ skewerOk W s bs = true := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have hkB : k < B.length := hlenSB ▸ hk
    have hmem : (S[k], B[k]) ∈ S.zip B := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp [hk, hkB], by simp⟩
    exact ⟨B[k], hmem, List.all_eq_true.1 hsk _ hmem⟩
  have hline : ∀ byCol, lineOk byCol W = true → ∀ a b c,
      a ∈ circles (m, n, S) → b ∈ circles (m, n, S) → c ∈ circles (m, n, S) →
      (lineCoord byCol a).1 = (lineCoord byCol b).1 →
      (lineCoord byCol b).1 = (lineCoord byCol c).1 →
      (lineCoord byCol a).2 < (lineCoord byCol b).2 →
      (lineCoord byCol b).2 < (lineCoord byCol c).2 →
      (∀ d ∈ circles (m, n, S), (lineCoord byCol d).1 = (lineCoord byCol a).1 →
        ¬ ((lineCoord byCol a).2 < (lineCoord byCol d).2 ∧
            (lineCoord byCol d).2 < (lineCoord byCol b).2) ∧
        ¬ ((lineCoord byCol b).2 < (lineCoord byCol d).2 ∧
            (lineCoord byCol d).2 < (lineCoord byCol c).2)) →
      ¬ (black a = black b ∧ black b = black c) := by
    intro byCol hok a b c ha hb hc hab1 hbc1 hab2 hbc2 hmid hsame
    obtain ⟨pa, hpa, hpa1⟩ := List.mem_map.1 (hsub₁ a ha)
    obtain ⟨pb, hpb, hpb1⟩ := List.mem_map.1 (hsub₁ b hb)
    obtain ⟨pc, hpc, hpc1⟩ := List.mem_map.1 (hsub₁ c hc)
    have hba : pa.2 = black a := by rw [← hpa1, hblack pa hpa]
    have hbb : pb.2 = black b := by rw [← hpb1, hblack pb hpb]
    have hbc : pc.2 = black c := by rw [← hpc1, hblack pc hpc]
    simp only [lineOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hstep := hok pa hpa pb hpb pc hpc
    rw [hpa1, hpb1, hpc1, hba, hbb, hbc] at hstep
    rcases hstep with hfail | ⟨pd, hpd, hd1, hdbet⟩
    · simp [hab1, hbc1, hab2, hbc2, hsame.1, hsame.2] at hfail
    · have hdC : pd.1 ∈ circles (m, n, S) := hsub₂ pd.1 (List.mem_map.2 ⟨pd, hpd, rfl⟩)
      have hno := hmid pd.1 hdC hd1
      rcases hdbet with h1 | h2
      · exact hno.1 h1
      · exact hno.2 h2
  refine ⟨⟨hm, hn, ?_, ?_, hCnd⟩, ⟨black, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    obtain ⟨bs, -, hok⟩ := hsk_all s hs
    simp only [skewerOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
    exact ⟨hok.1.1.1.1.1, ((isChain_iff_zip_tail sideAdjBool s.1).2 hok.1.1.1.1.2).imp
      fun _ _ h => (sideAdjBool_eq_true _ _).1 h⟩
  · intro c hc
    simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.1 hbounds c hc
  · intro s hs hflag
    obtain ⟨bs, -, hok⟩ := hsk_all s hs
    simp only [skewerOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hok
    have hmap : s.1.map black = bs := map_eq_of_zip_mem hok.1.1.1.2 fun p hp => by
      obtain ⟨q, hqW, hqeq⟩ := hok.1.1.2 p hp
      have hq1 : q.1 = p.1 := (cellEqBool_eq_true _ _).1 hqeq.1
      rw [← hq1, hblack q hqW, hqeq.2]
    rw [filter_length_eq_map_filter_id, hmap]
    rcases hok.1.2 with hfl | hcnt
    · simp [hflag] at hfl
    · exact hcnt
  · intro s hs k hk
    obtain ⟨bs, -, hok⟩ := hsk_all s hs
    simp only [skewerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at hok
    have hmap : s.1.map black = bs := map_eq_of_zip_mem hok.1.1.1.2 fun p hp => by
      obtain ⟨q, hqW, hqeq⟩ := hok.1.1.2 p hp
      have hq1 : q.1 = p.1 := (cellEqBool_eq_true _ _).1 hqeq.1
      rw [← hq1, hblack q hqW, hqeq.2]
    have hno := (noThreeBool_iff (s.1.map black)).1 (hmap ▸ hok.2) k (by simpa using hk)
    simpa using hno
  · intro a b c hrc
    obtain ⟨ha, hb, hc, h1, h2, h3, h4, h5⟩ := hrc
    exact hline false hrow a b c ha hb hc h1 h2 h3 h4 h5
  · intro a b c hcc
    obtain ⟨ha, hb, hc, h1, h2, h3, h4, h5⟩ := hcc
    exact hline true hcol a b c ha hb hc h1 h2 h3 h4 h5

private def lexLe (p q : (ℕ × ℕ) × Bool) : Bool :=
  decide (p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≤ q.1.2))

private def certOf (i : OredangoInstance) (black : ℕ × ℕ → Bool) : Certificate :=
  (((circles i).map fun c => (c, black c)).mergeSort lexLe,
    i.2.2.map fun s => s.1.map black)

private theorem certOf_W_perm (i : OredangoInstance) (black : ℕ × ℕ → Bool) :
    (certOf i black).1.Perm ((circles i).map fun c => (c, black c)) :=
  List.mergeSort_perm _ _

private theorem certOf_W_sorted (i : OredangoInstance) (black : ℕ × ℕ → Bool)
    (hnd : (circles i).Nodup) :
    ((certOf i black).1.zip (certOf i black).1.tail).all (fun p => lexLt p.1 p.2) = true := by
  have hpw : (certOf i black).1.Pairwise (fun a b => lexLe a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2
      simp only [lexLe, decide_eq_true_eq] at h1 h2 ⊢
      omega
    · intro a b
      simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq]
      omega
  have hfst_nd : ((certOf i black).1.map Prod.fst).Nodup := by
    have hp := (certOf_W_perm i black).map Prod.fst
    rw [hp.nodup_iff]
    simpa [List.map_map, Function.comp_def] using hnd
  have hstrict : (certOf i black).1.Pairwise (fun a b => lexLt a b = true) := by
    clear hnd
    generalize (certOf i black).1 = W at hpw hfst_nd ⊢
    induction W with
    | nil => exact List.Pairwise.nil
    | cons a W ih =>
      rw [List.pairwise_cons] at hpw ⊢
      rw [List.map_cons, List.nodup_cons] at hfst_nd
      refine ⟨fun b hb => ?_, ih hpw.2 hfst_nd.2⟩
      have hle := hpw.1 b hb
      have hne : a.1 ≠ b.1 := fun heq => hfst_nd.1 (List.mem_map.2 ⟨b, hb, heq.symm⟩)
      simp only [lexLe, decide_eq_true_eq] at hle
      simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have : a.1.1 ≠ b.1.1 ∨ a.1.2 ≠ b.1.2 := by
        by_contra hc
        push Not at hc
        exact hne (Prod.ext hc.1 hc.2)
      omega
  exact (isChain_iff_zip_tail lexLt _).1 hstrict.isChain

/-- **Completeness.** Every well-formed feasible instance passes `check` on `certOf`. -/
private theorem check_complete {i : OredangoInstance} (hw : WellFormed i)
    {black : ℕ × ℕ → Bool}
    (ha : ∀ s ∈ i.2.2, s.2.1 = true → (s.1.filter black).length = s.2.2)
    (hb : ∀ s ∈ i.2.2, ∀ k, (h : k + 2 < s.1.length) →
      ¬ (black s.1[k] = black s.1[k + 1] ∧ black s.1[k + 1] = black s.1[k + 2]))
    (hc : ∀ a b c, RowConsecutive i a b c → ¬ (black a = black b ∧ black b = black c))
    (hd : ∀ a b c, ColumnConsecutive i a b c → ¬ (black a = black b ∧ black b = black c)) :
    check i (certOf i black) = true := by
  obtain ⟨hm, hn, hsk, hbounds, hnd⟩ := hw
  set W := (certOf i black).1
  have hperm : W.Perm ((circles i).map fun c => (c, black c)) := certOf_W_perm i black
  have hmemW : ∀ p, p ∈ W ↔ p.1 ∈ circles i ∧ p.2 = black p.1 := fun p => by
    rw [hperm.mem_iff, List.mem_map]
    constructor
    · rintro ⟨c, hcC, rfl⟩; exact ⟨hcC, rfl⟩
    · rintro ⟨hp1, hp2⟩; exact ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩
  have hlineOk : ∀ byCol,
      (∀ a b c, a ∈ circles i → b ∈ circles i → c ∈ circles i →
        (lineCoord byCol a).1 = (lineCoord byCol b).1 →
        (lineCoord byCol b).1 = (lineCoord byCol c).1 →
        (lineCoord byCol a).2 < (lineCoord byCol b).2 →
        (lineCoord byCol b).2 < (lineCoord byCol c).2 →
        (∀ d ∈ circles i, (lineCoord byCol d).1 = (lineCoord byCol a).1 →
          ¬ ((lineCoord byCol a).2 < (lineCoord byCol d).2 ∧
              (lineCoord byCol d).2 < (lineCoord byCol b).2) ∧
          ¬ ((lineCoord byCol b).2 < (lineCoord byCol d).2 ∧
              (lineCoord byCol d).2 < (lineCoord byCol c).2)) →
        ¬ (black a = black b ∧ black b = black c)) →
      lineOk byCol W = true := by
    intro byCol hrule
    simp only [lineOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    intro pa hpa pb hpb pc hpc
    by_cases hcond : (lineCoord byCol pa.1).1 = (lineCoord byCol pb.1).1 ∧
        (lineCoord byCol pb.1).1 = (lineCoord byCol pc.1).1 ∧
        (lineCoord byCol pa.1).2 < (lineCoord byCol pb.1).2 ∧
        (lineCoord byCol pb.1).2 < (lineCoord byCol pc.1).2 ∧
        pa.2 = pb.2 ∧ pb.2 = pc.2
    · right
      obtain ⟨hpaC, hpaB⟩ := (hmemW pa).1 hpa
      obtain ⟨hpbC, hpbB⟩ := (hmemW pb).1 hpb
      obtain ⟨hpcC, hpcB⟩ := (hmemW pc).1 hpc
      by_contra hnone
      push Not at hnone
      refine hrule pa.1 pb.1 pc.1 hpaC hpbC hpcC hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        (fun d hdC hd1 => ?_) ⟨by rw [← hpaB, ← hpbB]; exact hcond.2.2.2.2.1,
          by rw [← hpbB, ← hpcB]; exact hcond.2.2.2.2.2⟩
      have hpd := hnone (d, black d) ((hmemW _).2 ⟨hdC, rfl⟩) hd1
      dsimp only at hpd
      exact ⟨fun h => Nat.not_le_of_lt h.2 (hpd.1 h.1), fun h => Nat.not_le_of_lt h.2 (hpd.2 h.1)⟩
    · left
      tauto
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, certOf_W_sorted i black hnd⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa using hperm.length_eq.symm
  · rw [List.all_eq_true]
    intro c hcC
    simp [hbounds c hcC]
  · rw [List.all_eq_true]
    intro c hcC
    exact List.any_eq_true.2 ⟨(c, black c), (hmemW _).2 ⟨hcC, rfl⟩, (cellEqBool_eq_true _ _).2 rfl⟩
  · rw [List.all_eq_true]
    intro p hpW
    exact List.any_eq_true.2 ⟨p.1, ((hmemW p).1 hpW).1, (cellEqBool_eq_true _ _).2 rfl⟩
  · simp [certOf]
  · rw [List.all_eq_true]
    intro sb hsb
    obtain ⟨s, bs⟩ := sb
    have hmem : s ∈ i.2.2 ∧ bs = s.1.map black := by
      have : (s, bs) ∈ i.2.2.zip (i.2.2.map fun s => s.1.map black) := hsb
      rw [List.mem_iff_getElem] at this
      obtain ⟨k, hk, heq⟩ := this
      simp only [List.length_zip, List.length_map, min_self] at hk
      simp only [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at heq
      exact ⟨heq.1 ▸ List.getElem_mem hk,
        heq.2.symm.trans (congrArg (fun t => t.1.map black) heq.1)⟩
    obtain ⟨hsS, rfl⟩ := hmem
    obtain ⟨hne, hchain⟩ := hsk s hsS
    simp only [skewerOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hne, ?_⟩, by simp⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (isChain_iff_zip_tail sideAdjBool s.1).1
        (hchain.imp fun _ _ h => (sideAdjBool_eq_true _ _).2 h)
    · rw [List.all_eq_true]
      intro p hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      simp only [List.length_zip, List.length_map, min_self] at hk
      simp only [List.getElem_zip, List.getElem_map]
      have hcC : s.1[k] ∈ circles i := List.mem_flatMap.2 ⟨s, hsS, List.getElem_mem hk⟩
      exact List.any_eq_true.2
        ⟨(s.1[k], black s.1[k]), (hmemW _).2 ⟨hcC, rfl⟩, by simp [cellEqBool_eq_true]⟩
    · by_cases hf : s.2.1 = true
      · right
        rw [← filter_length_eq_map_filter_id]
        exact ha s hsS hf
      · left
        have hsf : s.2.1 = false := Bool.eq_false_iff.2 hf
        simp [hsf]
    · rw [noThreeBool_iff]
      intro k hk
      simp only [List.length_map] at hk
      simpa using hb s hsS k hk
  · exact hlineOk false fun a b c ha' hb' hc' h1 h2 h3 h4 h5 =>
      hc a b c ⟨ha', hb', hc', h1, h2, h3, h4, h5⟩
  · exact hlineOk true fun a b c ha' hb' hc' h1 h2 h3 h4 h5 =>
      hd a b c ⟨ha', hb', hc', h1, h2, h3, h4, h5⟩

/-! ### Polynomial time and the size of the constructed witness -/

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : OredangoInstance × Certificate => check z.1 z.2) := by
  simp only [check, circles, lexLt, cellEqBool, skewerOk, sideAdjBool, noThreeBool, lineOk,
    lineCoord, Bool.false_eq_true, ↓reduceIte, ← List.drop_one]
  fun_prop

private theorem length_certOf_le (i : OredangoInstance) (black : ℕ × ℕ → Bool) :
    (bitEncode (certOf i black)).length ≤ 4 * (bitEncode i).length := by
  let color := fun c => (c, black c)
  have hcolor (cs : List (ℕ × ℕ)) :
      (bitEncode (cs.map color)).length ≤ 5 * (bitEncode cs).length := by
    induction cs with
    | nil => exact le_rfl
    | cons c cs ih =>
      rw [List.map_cons, length_bitEncode_cons, length_bitEncode_prod, length_bitEncode_cons]
      simp only [color, length_bitEncode_bool] at ih ⊢
      omega
  -- Count the colored circles twice for the outer pair's delimiter, and each skewer once.
  have hskewers (S : List (List (ℕ × ℕ) × Bool × ℕ)) :
      2 * (bitEncode ((S.flatMap (·.1)).map color)).length +
        (bitEncode (S.map fun s => s.1.map black)).length ≤ 4 * (bitEncode S).length := by
    induction S with
    | nil => exact le_rfl
    | cons s S ih =>
      rw [List.flatMap_cons, List.map_append, PolyRaw.encode_append, List.length_append,
        List.map_cons, length_bitEncode_cons, length_bitEncode_bits, List.length_map,
        length_bitEncode_cons, length_bitEncode_prod]
      have := hcolor s.1
      have := PolyRaw.length_le_encode_list s.1
      omega
  have hsorted : (bitEncode (certOf i black).1).length =
      (bitEncode ((circles i).map color)).length :=
    (((certOf_W_perm i black).map bitEncode).map delimit).flatten.length_eq
  rw [length_bitEncode_prod, hsorted, length_bitEncode_prod i, length_bitEncode_prod i.2]
  change 2 * (bitEncode ((i.2.2.flatMap (·.1)).map color)).length + 1 +
    (bitEncode (i.2.2.map fun s => s.1.map black)).length ≤ _
  have := hskewers i.2.2
  omega

/-- **Side-adjacent OREDANGO belongs to NP.** The orthogonal-only variant of OREDANGO encoded by
`oredangoDec`, in which consecutive circles on a skewer must share a side (`SideAdjacent`),
belongs to `MetaMathlibExt.ComplexityTheory.NP`: a yes-instance has a polynomially bounded
coloring certificate verified in polynomial time.

Source: [T. Takahata, N. Minamikawa and T. Okuno, *Computational Complexity and Integer Programming
Formulation of the Oredango Puzzle*
(Section 1, rules (a)-(d), p. 1; Theorem 1.1, p. 3)][takahata2025oredango]. In the source a skewer
may also join diagonally adjacent circles (Section 1, Figure 1, p. 2); NP membership of the
orthogonal-only variant encoded by `oredangoDec` (`SideAdjacent`) is derived here. -/
public theorem oredangoDec_mem_NP :
    oredangoDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  have hcell := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dcell := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyCanonical OredangoInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod (polyCanonical_list hcell)
        (polyCanonical_prod polyCanonical_bool polyCanonical_nat))))
  have di : PolyDecodable OredangoInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list dcell)
        (polyDecodable_prod polyDecodable_bool polyDecodable_nat))))
  have hw : PolyCanonical Certificate :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod hcell polyCanonical_bool))
      (polyCanonical_list (polyCanonical_list polyCanonical_bool))
  have dw : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod dcell polyDecodable_bool))
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
  refine mem_NP_of_polyRaw hi di hw dw (P := fun i => WellFormed i ∧ OredangoFeasible i)
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 4 * Polynomial.X) ?_
  · intro x
    cases hx : bitDecode (α := OredangoInstance) x <;> simp [oredangoDec, hx]
  · rintro i ⟨h, black, ha, hb, hc, hd⟩
    refine ⟨certOf i black, check_complete h ha hb hc hd, ?_⟩
    simpa using length_certOf_le i black

end MetaMathlibExt.Complexity.NPComplete.Oredango
