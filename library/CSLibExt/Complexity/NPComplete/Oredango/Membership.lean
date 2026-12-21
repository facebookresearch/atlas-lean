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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Sort
import MathlibExt.Computability.TuringMachine.Composition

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

The verifier runs on the raw bitstring encoding using finite-state scans
(`Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan`) and framed loops
(`Cslib.Complexity.PolynomialEncoding.FrameLoop`).

* `check_sound`, `check_complete`: soundness and completeness of the decoded verifier.
* `length_certOf_le`: every well-formed feasible instance has a certificate of length at most
  `42 * (|x| + 1)`.
* `oredangoDec_mem_NP`: `oredangoDec ∈ MetaMathlibExt.ComplexityTheory.NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Oredango

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Decoded verifier -/

private abbrev Certificate := List ((ℕ × ℕ) × Bool) × List (List Bool)

private def lexLt (p q : (ℕ × ℕ) × Bool) : Bool :=
  decide (p.1.1 < q.1.1) || (decide (p.1.1 = q.1.1) && decide (p.1.2 < q.1.2))

private def sideAdjBool (a b : ℕ × ℕ) : Bool :=
  (decide (a.1 = b.1) && (decide (a.2 + 1 = b.2) || decide (b.2 + 1 = a.2))) ||
    (decide (a.2 = b.2) && (decide (a.1 + 1 = b.1) || decide (b.1 + 1 = a.1)))

private def noThreeBool : List Bool → Bool
  | a :: b :: c :: rest =>
    (!(decide (a = b) && decide (b = c))) && noThreeBool (b :: c :: rest)
  | _ => true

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

private theorem noThreeBool_cons_ne {a b : Bool} (h : a ≠ b) (t : List Bool) :
    noThreeBool (a :: b :: t) = noThreeBool (b :: t) := by
  cases t with
  | nil => rfl
  | cons c t' => simp [noThreeBool, h]

private theorem noThreeBool_iff (bs : List Bool) :
    noThreeBool bs = true ↔
      ∀ k, (h : k + 2 < bs.length) → ¬ (bs[k] = bs[k + 1] ∧ bs[k + 1] = bs[k + 2]) := by
  induction bs with
  | nil => simp [noThreeBool]
  | cons a rest ih =>
    cases rest with
    | nil => simp [noThreeBool]
    | cons b rest' =>
      cases rest' with
      | nil => simp [noThreeBool]
      | cons c tail =>
        simp only [noThreeBool, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, ih]
        constructor
        · rintro ⟨habc, hrest⟩ k hk
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rintro ⟨h1, h2⟩
            rcases habc with h | h
            · exact h h1
            · exact h h2
          | succ k => exact hrest k (by simp at hk ⊢; omega)
        · intro h
          refine ⟨?_, fun k hk => h (k + 1) (by simp at hk ⊢; omega)⟩
          by_cases hab : a = b
          · right
            intro hbc
            exact h 0 (by simp) ⟨hab, hbc⟩
          · exact Or.inl hab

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

/-! ### Finite-state helpers for the raw verifier -/

private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFinish : Bool → List Bool
  | true => [true]
  | false => []

private def incBits : List Bool → List Bool := scan incStep incFinish true

private theorem scan_inc_false (l : List Bool) : scan incStep incFinish false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, incStep, ih]

private theorem incBits_encodePosNum (p : PosNum) :
    incBits (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p => simp [incBits, encodePosNum, PosNum.succ, scan, incStep, scan_inc_false]
  | bit1 p ih => simpa [incBits, encodePosNum, PosNum.succ, scan, incStep] using ih

private theorem incBits_encodeNat (n : ℕ) :
    incBits (encodeNat n) = encodeNat (n + 1) := by
  have h : encodeNat (n + 1) = encodeNum (n : Num).succ := by
    have hs : ((n : Num).succ : ℕ) = n + 1 := by
      have h0 : ((n : Num) : ℕ) = n := Num.to_of_nat n
      cases hm : (n : Num) with
      | zero =>
        rw [hm] at h0
        change 0 = n at h0
        change 1 = n + 1
        omega
      | pos p =>
        rw [hm] at h0
        change (p : ℕ) = n at h0
        change (p.succ : ℕ) = n + 1
        rw [PosNum.cast_succ, h0]
    rw [← hs]
    change encodeNum ((((n : Num).succ : ℕ) : Num)) = _
    rw [Num.of_to_nat]
  rw [h]
  change incBits (encodeNum (n : Num)) = _
  cases (n : Num) with
  | zero => rfl
  | pos p => exact incBits_encodePosNum p

private def succBits (p : List Bool) : List Bool :=
  incBits (Cslib.Complexity.FramedCNF.normalizeNat p)

private theorem decodeNat_succBits (p : List Bool) : decodeNat (succBits p) = decodeNat p + 1 := by
  rw [succBits, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, incBits_encodeNat,
    decode_encodeNat]

private theorem polySuccBits : IsPolyTime succBits :=
  Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp (polyScan _ _ _)

/-- Finite-state scan flattening the circle lists of an encoded skewer list `S`. -/
private def flatStep : Bool × Fin 3 → Bool → (Bool × Fin 3) × List Bool
  | (false, m), true => ((true, m), [])
  | (false, _), false => ((false, 0), [])
  | (true, 0), true => ((false, 1), [])
  | (true, 0), false => ((false, 2), [])
  | (true, 1), b => ((false, 0), [b])
  | (true, 2), _ => ((false, 2), [])

private def flatCirclesRaw : List Bool → List Bool :=
  scan flatStep (fun _ => []) (false, 0)

private theorem polyFlatCirclesRaw : IsPolyTime flatCirclesRaw := polyScan _ _ _

private theorem flatStep_skip (r tail : List Bool) :
    scan flatStep (fun _ => []) (false, 2) (delimit r ++ tail) = flatCirclesRaw tail := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [delimit, scan, flatStep] using ih

private theorem flatCirclesRaw_frame (p r tail : List Bool) :
    flatCirclesRaw (delimit (delimit p ++ r) ++ tail) = p ++ flatCirclesRaw tail := by
  induction p with
  | nil => simpa [flatCirclesRaw, delimit, scan, flatStep] using flatStep_skip r tail
  | cons b p ih =>
    simpa [flatCirclesRaw, delimit, scan, flatStep, List.cons_append] using congrArg (b :: ·) ih

private theorem flatCirclesRaw_decode {x : List Bool} {S : List (List (ℕ × ℕ) × Bool × ℕ)}
    (hx : bitDecode x = some S) :
    bitDecode (α := List (ℕ × ℕ)) (flatCirclesRaw x) = some (S.flatMap (·.1)) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some S at hx
  obtain ⟨ss, hss, hmap⟩ := Option.bind_eq_some_iff.mp hx
  have hxEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hss
  rw [hxEq]
  have hfa := List.mapM_eq_some_iff_forall₂.mp hmap
  clear hx hss hxEq hmap
  suffices ∃ bs : List (List Bool),
      flatCirclesRaw (ss.map delimit).flatten = (bs.map delimit).flatten ∧
      bs.mapM bitDecode = some (S.flatMap (·.1)) by
    obtain ⟨bs, heq, hm⟩ := this
    change (undelimitBlocks (flatCirclesRaw _)).bind (List.mapM bitDecode) = _
    rw [heq, undelimitBlocks_flatten_delimit, Option.bind_some, hm]
  induction hfa with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons sRaw s ss' S' hhead _ ih =>
    obtain ⟨csRaw, restRaw, rfl, hcs, -⟩ :=
      Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hhead
    change (undelimitBlocks csRaw).bind (List.mapM bitDecode) = some s.1 at hcs
    obtain ⟨cbs, hcbs, hcmap⟩ := Option.bind_eq_some_iff.mp hcs
    have hcsEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hcbs
    obtain ⟨bs', hflat', hm'⟩ := ih
    refine ⟨cbs ++ bs', ?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, flatCirclesRaw_frame, hcsEq, hflat',
        List.map_append, List.flatten_append]
    · simp [List.mapM_append, hcmap, hm']

/-- Finite-state scan turning each `true` bit into an empty frame `[false]`. -/
private def trueFramesRaw : List Bool → List Bool :=
  scan (fun (_ : Unit) (b : Bool) => ((), if b then [false] else [])) (fun _ => []) ()

private theorem polyTrueFramesRaw : IsPolyTime trueFramesRaw := polyScan _ _ _

private theorem trueFramesRaw_eq (bs : List Bool) :
    trueFramesRaw bs = ((List.replicate (bs.filter id).length []).map delimit).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change trueFramesRaw bs = _
      simpa using ih
    | true =>
      change false :: trueFramesRaw bs = _
      rw [ih]
      simp [delimit, List.replicate_succ]

/-- Finite-state scan checking `noThreeBool` on a raw list of bits. -/
private def noThreeStep : Option (Option (Bool × Bool)) → Bool →
    Option (Option (Bool × Bool)) × List Bool
  | none, _ => (none, [])
  | some none, b => (some (some (b, false)), [])
  | some (some (prev, same)), b =>
    if b == prev then
      if same then (none, []) else (some (some (b, true)), [])
    else (some (some (b, false)), [])

private def noThreeFinish : Option (Option (Bool × Bool)) → List Bool
  | none => [false]
  | some _ => [true]

private def noThreeScan : List Bool → List Bool :=
  scan noThreeStep noThreeFinish (some none)

private theorem noThreeScan_none (bs : List Bool) :
    scan noThreeStep noThreeFinish none bs = [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [scan, noThreeStep] using ih

private theorem noThreeScan_prev (a : Bool) (bs : List Bool) :
    scan noThreeStep noThreeFinish (some (some (a, false))) bs = [noThreeBool (a :: bs)] ∧
    ∀ b, scan noThreeStep noThreeFinish (some (some (b, true))) bs =
      [noThreeBool (b :: b :: bs)] := by
  induction bs generalizing a with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons c tail ih =>
    constructor
    · cases a <;> cases c
      · simpa [scan, noThreeStep] using (ih false).2 false
      · simpa [scan, noThreeStep, noThreeBool_cons_ne (by decide : false ≠ true)] using (ih true).1
      · simpa [scan, noThreeStep, noThreeBool_cons_ne (by decide : true ≠ false)] using (ih false).1
      · simpa [scan, noThreeStep] using (ih true).2 true
    · intro b
      cases b <;> cases c
      · simp [scan, noThreeStep, noThreeBool, noThreeScan_none]
      · simpa [scan, noThreeStep, noThreeBool, noThreeBool_cons_ne (by decide : false ≠ true)] using
          (ih true).1
      · simpa [scan, noThreeStep, noThreeBool, noThreeBool_cons_ne (by decide : true ≠ false)] using
          (ih false).1
      · simp [scan, noThreeStep, noThreeBool, noThreeScan_none]

private theorem noThreeScan_eq (bs : List Bool) : noThreeScan bs = [noThreeBool bs] := by
  cases bs with
  | nil => rfl
  | cons a bs => simpa [noThreeScan, scan, noThreeStep] using (noThreeScan_prev a bs).1

private theorem unframeBits_of_decode {x : List Bool} {bs : List Bool}
    (hx : bitDecode (α := List Bool) x = some bs) : unframeBits x = bs := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some bs at hx
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hxEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  have hpsEq : ps = bs.map fun b => [b] := by
    clear hx hps hxEq hm
    induction hfa with
    | nil => rfl
    | cons hb _ ih => simp [bool_eq_of_decode hb, ih]
  rw [hxEq, hpsEq]
  exact unframeBits_encode bs

/-- Adjacent-pair check on a framed list of nonempty payloads, via `all2`. -/
private def allAdjRaw (P : List Bool → List Bool → Bool) (xs : List Bool) : Bool :=
  xs.isEmpty || all2 (fun _ a b => b.isEmpty || P a b) [] xs (afterFrame xs ++ [false])

private theorem allAdjRaw_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → α → Bool} {xs : List Bool} {as : List α}
    (hx : bitDecode (α := List α) xs = some as)
    (hne : ∀ b a, bitDecode (α := α) b = some a → b ≠ [])
    (hPQ : ∀ x y a b, bitDecode (α := α) x = some a → bitDecode (α := α) y = some b →
      P x y = Q a b) :
    allAdjRaw P xs = (as.zip as.tail).all (fun p => Q p.1 p.2) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hxEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  clear hx hbs hm
  cases hfa with
  | nil => simp [allAdjRaw, hxEq]
  | cons hb0 hfa' =>
    rename_i b0 a0 bs' as'
    have hxsNe : xs.isEmpty = false := by
      rw [hxEq]
      cases b0 <;> rfl
    have hafter : afterFrame xs ++ [false] = ((bs' ++ [[]]).map delimit).flatten := by
      rw [hxEq]
      simp [afterFrame_delimit, List.map_append, List.flatten_append, delimit]
    have hlen : (b0 :: bs').length = (bs' ++ [[]]).length := by simp
    rw [allAdjRaw, hxsNe, Bool.false_or, hafter, hxEq]
    rw [all2_frames, decide_eq_true hlen, Bool.true_and]
    clear hxEq hxsNe hafter hlen
    induction hfa' generalizing b0 a0 with
    | nil => simp
    | cons hb1 hfa'' ih =>
      rename_i b1 a1 bs'' as''
      have hb1ne : b1.isEmpty = false := List.isEmpty_eq_false_iff.2 (hne b1 a1 hb1)
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, hb1ne, Bool.false_or,
        hPQ b0 b1 a0 a1 hb0 hb1, List.tail_cons]
      congr 1
      exact ih hb1

/-! ### Raw verifier -/

private def cellEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def lexLtRaw (p q : List Bool) : Bool :=
  let a := firstFrame p
  let b := firstFrame q
  decide (decodeNat (firstFrame a) < decodeNat (firstFrame b)) ||
    (decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
      decide (decodeNat (afterFrame a) < decodeNat (afterFrame b)))

private def sideAdjRaw (a b : List Bool) : Bool :=
  (decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
      (decide (decodeNat (succBits (afterFrame a)) = decodeNat (afterFrame b)) ||
        decide (decodeNat (succBits (afterFrame b)) = decodeNat (afterFrame a)))) ||
    (decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) &&
      (decide (decodeNat (succBits (firstFrame a)) = decodeNat (firstFrame b)) ||
        decide (decodeNat (succBits (firstFrame b)) = decodeNat (firstFrame a))))

private def pairColorMatchRaw (cb p : List Bool) : Bool :=
  cellEqRaw (firstFrame p) (firstFrame cb) &&
    decide ((afterFrame p).headD false = (afterFrame cb).headD false)

private def skewerOkRaw (W s bs : List Bool) : Bool :=
  let cs := firstFrame s
  let rest := afterFrame s
  let flag := (firstFrame rest).headD false
  let clue := afterFrame rest
  !cs.isEmpty &&
    allAdjRaw sideAdjRaw cs &&
    all2 (fun W' c b => anyF pairColorMatchRaw (delimit c ++ b) W') W cs bs &&
    (!flag || frameCountEq clue (trueFramesRaw (unframeBits bs))) &&
    (noThreeScan (unframeBits bs)).headD false

private def lineAxis (byCol : Bool) (c : List Bool) : List Bool :=
  if byCol then afterFrame c else firstFrame c

private def linePos (byCol : Bool) (c : List Bool) : List Bool :=
  if byCol then firstFrame c else afterFrame c

private def lineBetweenRaw (byCol : Bool) (abc d : List Bool) : Bool :=
  let ac := firstFrame (firstFrame abc)
  let bc := firstFrame (firstFrame (afterFrame abc))
  let cc := firstFrame (afterFrame (afterFrame abc))
  let dc := firstFrame d
  decide (decodeNat (lineAxis byCol dc) = decodeNat (lineAxis byCol ac)) &&
    ((decide (decodeNat (linePos byCol ac) < decodeNat (linePos byCol dc)) &&
        decide (decodeNat (linePos byCol dc) < decodeNat (linePos byCol bc))) ||
      (decide (decodeNat (linePos byCol bc) < decodeNat (linePos byCol dc)) &&
        decide (decodeNat (linePos byCol dc) < decodeNat (linePos byCol cc))))

private def lineTripleRaw (byCol : Bool) (W_ab c : List Bool) : Bool :=
  let W := firstFrame W_ab
  let a := firstFrame (afterFrame W_ab)
  let b := afterFrame (afterFrame W_ab)
  let ac := firstFrame a
  let bc := firstFrame b
  let cc := firstFrame c
  !(decide (decodeNat (lineAxis byCol ac) = decodeNat (lineAxis byCol bc)) &&
      decide (decodeNat (lineAxis byCol bc) = decodeNat (lineAxis byCol cc)) &&
      decide (decodeNat (linePos byCol ac) < decodeNat (linePos byCol bc)) &&
      decide (decodeNat (linePos byCol bc) < decodeNat (linePos byCol cc)) &&
      decide ((afterFrame a).headD false = (afterFrame b).headD false) &&
      decide ((afterFrame b).headD false = (afterFrame c).headD false)) ||
    anyF (lineBetweenRaw byCol) (delimit a ++ (delimit b ++ c)) W

private def lineOkRaw (byCol : Bool) (W : List Bool) : Bool :=
  allF (fun W₁ a => allF (fun Wa b => allF (lineTripleRaw byCol)
    (delimit (firstFrame Wa) ++ (delimit (afterFrame Wa) ++ b)) (firstFrame Wa))
    (delimit W₁ ++ a) W₁) W W

private def checkRaw (x w : List Bool) : Bool :=
  let m := firstFrame x
  let n := firstFrame (afterFrame x)
  let S := afterFrame (afterFrame x)
  let cs := flatCirclesRaw S
  let W := firstFrame w
  let B := afterFrame w
  !m.isEmpty && !n.isEmpty &&
    allAdjRaw lexLtRaw W &&
    all2 (fun _ _ _ => true) [] cs W &&
    allF (fun mn c =>
      decide (decodeNat (firstFrame c) < decodeNat (firstFrame mn)) &&
        decide (decodeNat (afterFrame c) < decodeNat (afterFrame mn))) (delimit m ++ n) cs &&
    allF (fun W' c => anyF (fun c' p => cellEqRaw (firstFrame p) c') c W') W cs &&
    allF (fun cs' p => anyF (fun p' c => cellEqRaw c (firstFrame p')) p cs') cs W &&
    all2 skewerOkRaw W S B &&
    lineOkRaw false W && lineOkRaw true W

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := OredangoInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### Equivalence of raw and decoded checks -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem prod_raw_ne_nil {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p : List Bool} {x : α × β} (h : bitDecode (α := α × β) p = some x) : p ≠ [] := by
  rintro rfl
  simp [bitDecode, toEncoding, undelimit] at h

private theorem cellEqRaw_eq {a b : List Bool} {ca cb : ℕ × ℕ}
    (ha : bitDecode a = some ca) (hb : bitDecode b = some cb) :
    cellEqRaw a b = cellEqBool ca cb := by
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  simp [cellEqRaw, cellEqBool, decodeNat_eq_of_decode ha1, decodeNat_eq_of_decode ha2,
    decodeNat_eq_of_decode hb1, decodeNat_eq_of_decode hb2]

private theorem lexLtRaw_eq {p q : List Bool} {a b : (ℕ × ℕ) × Bool}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    lexLtRaw p q = lexLt a b := by
  obtain ⟨hp1, -⟩ := decode_pair_fields hp
  obtain ⟨hq1, -⟩ := decode_pair_fields hq
  obtain ⟨ha1, ha2⟩ := decode_pair_fields hp1
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hq1
  simp [lexLtRaw, lexLt, decodeNat_eq_of_decode ha1, decodeNat_eq_of_decode ha2,
    decodeNat_eq_of_decode hb1, decodeNat_eq_of_decode hb2]

private theorem sideAdjRaw_eq {a b : List Bool} {ca cb : ℕ × ℕ}
    (ha : bitDecode a = some ca) (hb : bitDecode b = some cb) :
    sideAdjRaw a b = sideAdjBool ca cb := by
  obtain ⟨ha1, ha2⟩ := decode_pair_fields ha
  obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
  simp [sideAdjRaw, sideAdjBool, decodeNat_succBits, decodeNat_eq_of_decode ha1,
    decodeNat_eq_of_decode ha2, decodeNat_eq_of_decode hb1, decodeNat_eq_of_decode hb2]

private theorem lineAxis_decode (byCol : Bool) {cr : List Bool} {c : ℕ × ℕ}
    (hc : bitDecode cr = some c) :
    decodeNat (lineAxis byCol cr) = (lineCoord byCol c).1 := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hc
  cases byCol <;> simp [lineAxis, lineCoord, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2]

private theorem linePos_decode (byCol : Bool) {cr : List Bool} {c : ℕ × ℕ}
    (hc : bitDecode cr = some c) :
    decodeNat (linePos byCol cr) = (lineCoord byCol c).2 := by
  obtain ⟨h1, h2⟩ := decode_pair_fields hc
  cases byCol <;> simp [linePos, lineCoord, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2]

private theorem skewerOkRaw_eq {Wr sr bsr : List Bool} {W : List ((ℕ × ℕ) × Bool)}
    {s : List (ℕ × ℕ) × Bool × ℕ} {bs : List Bool}
    (hW : bitDecode Wr = some W) (hs : bitDecode sr = some s) (hbs : bitDecode bsr = some bs) :
    skewerOkRaw Wr sr bsr = skewerOk W s bs := by
  obtain ⟨hcs, hrest⟩ := decode_pair_fields hs
  obtain ⟨hfl, hcl⟩ := decode_pair_fields hrest
  have hflEq := bool_eq_of_decode hfl
  have hclEq := decodeNat_eq_of_decode hcl
  have hunf := unframeBits_of_decode hbs
  have hcsEmpty : (firstFrame sr).isEmpty = s.1.isEmpty := by
    cases hcsList : s.1 with
    | nil =>
      rw [hcsList] at hcs
      change (undelimitBlocks (firstFrame sr)).bind (List.mapM (bitDecode (α := ℕ × ℕ))) =
        some [] at hcs
      obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hcs
      have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
      have hpsNil : ps = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      have hEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
      simp [hEq, hpsNil]
    | cons _ _ =>
      rw [hcsList] at hcs
      change (undelimitBlocks (firstFrame sr)).bind (List.mapM (bitDecode (α := ℕ × ℕ))) =
        some _ at hcs
      obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hcs
      have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
      have hEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
      cases ps with
      | nil => simp at hlen
      | cons p ps' => cases p <;> simp [hEq, delimit]
  have hcnt : frameCountEq (afterFrame (afterFrame sr)) (trueFramesRaw bs) =
      decide ((bs.filter id).length = s.2.2) := by
    rw [trueFramesRaw_eq]
    have hdec : bitDecode (α := List ℕ)
        ((List.replicate (bs.filter id).length []).map delimit).flatten =
        some (List.replicate (bs.filter id).length 0) := by
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      induction (bs.filter id).length with
      | zero => rfl
      | succ k ih =>
        have h0 : bitDecode (α := ℕ) [] = some 0 := rfl
        rw [List.replicate_succ, List.replicate_succ, List.mapM_cons, h0, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, ih]
        rfl
    rw [frameCountEq_decode hdec, List.length_replicate, hclEq]
  have hall2 : all2 (fun W' c b => anyF pairColorMatchRaw (delimit c ++ b) W') Wr
      (firstFrame sr) bsr =
      (decide (s.1.length = bs.length) &&
        (s.1.zip bs).all fun p => W.any fun q => cellEqBool q.1 p.1 && decide (q.2 = p.2)) :=
    all2_decode (P := fun W' c b => anyF pairColorMatchRaw (delimit c ++ b) W')
      (Q := fun c b => W.any fun q => cellEqBool q.1 c && decide (q.2 = b)) hcs hbs
      fun cr br c b hcr hbr => by
        rw [anyF_decode (P := pairColorMatchRaw)
          (Q := fun q => cellEqBool q.1 c && decide (q.2 = b)) hW]
        intro pr p hpr
        obtain ⟨hp1, hp2⟩ := decode_pair_fields hpr
        simp [pairColorMatchRaw, cellEqRaw_eq hp1 hcr, bool_eq_of_decode hp2, bool_eq_of_decode hbr]
  simp only [skewerOkRaw, skewerOk, hcsEmpty,
    allAdjRaw_decode hcs (fun _ _ h => prod_raw_ne_nil h)
      (fun _ _ _ _ ha hb => sideAdjRaw_eq ha hb),
    hall2, hflEq, List.headD_cons, hunf, hcnt, noThreeScan_eq, Bool.and_assoc]

private theorem lineOkRaw_eq (byCol : Bool) {Wr : List Bool} {W : List ((ℕ × ℕ) × Bool)}
    (hW : bitDecode Wr = some W) : lineOkRaw byCol Wr = lineOk byCol W := by
  unfold lineOkRaw lineOk
  rw [allF_decode (Q := fun a => W.all fun b => W.all fun c => _) hW]
  intro ar a har
  rw [allF_decode (Q := fun b => W.all fun c => _) hW]
  intro br b hbr
  rw [firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode (Q := fun c => _) hW]
  intro cr c hcr
  obtain ⟨haC, haB⟩ := decode_pair_fields har
  obtain ⟨hbC, hbB⟩ := decode_pair_fields hbr
  obtain ⟨hcC, hcB⟩ := decode_pair_fields hcr
  simp only [lineTripleRaw, firstFrame_delimit, afterFrame_delimit,
    lineAxis_decode byCol haC, lineAxis_decode byCol hbC, lineAxis_decode byCol hcC,
    linePos_decode byCol haC, linePos_decode byCol hbC, linePos_decode byCol hcC,
    bool_eq_of_decode haB, bool_eq_of_decode hbB, bool_eq_of_decode hcB, List.headD_cons]
  congr 1
  rw [anyF_decode (Q := fun d => decide ((lineCoord byCol d.1).1 = (lineCoord byCol a.1).1) &&
    ((decide ((lineCoord byCol a.1).2 < (lineCoord byCol d.1).2) &&
        decide ((lineCoord byCol d.1).2 < (lineCoord byCol b.1).2)) ||
      (decide ((lineCoord byCol b.1).2 < (lineCoord byCol d.1).2) &&
        decide ((lineCoord byCol d.1).2 < (lineCoord byCol c.1).2)))) hW]
  intro dr d hdr
  obtain ⟨hdC, -⟩ := decode_pair_fields hdr
  simp only [lineBetweenRaw, firstFrame_delimit, afterFrame_delimit,
    lineAxis_decode byCol haC, lineAxis_decode byCol hdC,
    linePos_decode byCol haC, linePos_decode byCol hbC, linePos_decode byCol hcC,
    linePos_decode byCol hdC]

private theorem isEmpty_eq_zero_nat {p : List Bool} {n : ℕ}
    (hp : bitDecode (α := ℕ) p = some n) : (!p.isEmpty) = decide (0 < n) := by
  have en := decodeNat_eq_of_decode hp
  cases p with
  | nil =>
    have : n = 0 := en.symm
    subst this
    rfl
  | cons b ps =>
    have hne : decodeNat (b :: ps) ≠ 0 := by
      rw [ne_eq, decodeNat_eq_zero_iff]
      simp
    have hpos : 0 < n := by omega
    simp [hpos]

private theorem checkRaw_eq {x w : List Bool} {i : OredangoInstance} {cert : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    checkRaw x w = check i cert := by
  obtain ⟨m, n, S⟩ := i
  obtain ⟨W, B⟩ := cert
  obtain ⟨hm, hx1⟩ := decode_pair_fields hx
  obtain ⟨hn, hS⟩ := decode_pair_fields hx1
  obtain ⟨hW, hB⟩ := decode_pair_fields hw
  have hcs := flatCirclesRaw_decode hS
  have hm0 := isEmpty_eq_zero_nat hm
  have hn0 := isEmpty_eq_zero_nat hn
  have hbounds : allF (fun mn c =>
      decide (decodeNat (firstFrame c) < decodeNat (firstFrame mn)) &&
        decide (decodeNat (afterFrame c) < decodeNat (afterFrame mn)))
      (delimit (firstFrame x) ++ firstFrame (afterFrame x))
      (flatCirclesRaw (afterFrame (afterFrame x))) =
      (circles (m, n, S)).all fun c => decide (c.1 < m) && decide (c.2 < n) :=
    allF_decode (Q := fun c : ℕ × ℕ => decide (c.1 < m) && decide (c.2 < n)) hcs fun cr c hcr => by
      obtain ⟨hc1, hc2⟩ := decode_pair_fields hcr
      simp [firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hc1,
        decodeNat_eq_of_decode hc2, decodeNat_eq_of_decode hm, decodeNat_eq_of_decode hn]
  have hCW : allF (fun W' c => anyF (fun c' p => cellEqRaw (firstFrame p) c') c W')
      (firstFrame w) (flatCirclesRaw (afterFrame (afterFrame x))) =
      (circles (m, n, S)).all fun c => W.any fun p => cellEqBool p.1 c :=
    allF_decode (Q := fun c : ℕ × ℕ => W.any fun p => cellEqBool p.1 c) hcs fun cr c hcr =>
      anyF_decode (Q := fun p : (ℕ × ℕ) × Bool => cellEqBool p.1 c) hW fun pr p hpr => by
        obtain ⟨hp1, -⟩ := decode_pair_fields hpr
        exact cellEqRaw_eq hp1 hcr
  have hWC : allF (fun cs' p => anyF (fun p' c => cellEqRaw c (firstFrame p')) p cs')
      (flatCirclesRaw (afterFrame (afterFrame x))) (firstFrame w) =
      W.all fun p => (circles (m, n, S)).any fun c => cellEqBool c p.1 :=
    allF_decode (Q := fun p : (ℕ × ℕ) × Bool => (circles (m, n, S)).any fun c => cellEqBool c p.1)
      hW fun pr p hpr =>
        anyF_decode (Q := fun c : ℕ × ℕ => cellEqBool c p.1) hcs fun cr c hcr => by
          obtain ⟨hp1, -⟩ := decode_pair_fields hpr
          exact cellEqRaw_eq hcr hp1
  simp only [checkRaw, check, hm0, hn0,
    allAdjRaw_decode hW (fun _ _ h => prod_raw_ne_nil h)
      (fun _ _ _ _ ha hb => lexLtRaw_eq ha hb),
    all2_decode (P := fun _ _ _ => true)
      (Q := fun (_ : ℕ × ℕ) (_ : (ℕ × ℕ) × Bool) => true) hcs hW (fun _ _ _ _ _ _ => rfl),
    hbounds, hCW, hWC,
    all2_decode (Q := skewerOk W) hS hB (fun _ _ _ _ hsr hbsr => skewerOkRaw_eq hW hsr hbsr),
    lineOkRaw_eq false hW, lineOkRaw_eq true hW]
  have hallT : (((circles (m, n, S)).zip W).all fun _ => true) = true :=
    List.all_eq_true.2 fun _ _ => rfl
  simp only [circles] at hallT
  simp [circles, hallT, Bool.and_assoc]

/-! ### Polynomial-time computability of the verifier -/

private theorem polyAllAdj {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {xs : List Bool → List Bool} (hxs : IsPolyTime xs) :
    IsPolyTime fun s => allAdjRaw P (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP' : IsPolyTime fun s => P (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have h := (polyPack (hA.comp hF) (hA.comp hA)).comp hP
    simpa [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
  have hstep : IsPolyTime fun s =>
      (fun _ a b => b.isEmpty || P a b) (firstFrame s) (firstFrame (afterFrame s))
        (afterFrame (afterFrame s)) :=
    combine Bool.or ((hA.comp hA).comp polyIsEmpty) hP'
  exact combine Bool.or (hxs.comp polyIsEmpty)
    (polyAll2 hstep (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hxs
      (polyAppend (hxs.comp hA)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false])))

private theorem polyCellEqRaw {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => cellEqRaw (a s) (b s) :=
  combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyLineAxis (byCol : Bool) {c : List Bool → List Bool} (hc : IsPolyTime c) :
    IsPolyTime fun s => lineAxis byCol (c s) := by
  cases byCol
  · exact hc.comp polyFirstFrame
  · exact hc.comp polyAfterFrame

private theorem polyLinePos (byCol : Bool) {c : List Bool → List Bool} (hc : IsPolyTime c) :
    IsPolyTime fun s => linePos byCol (c s) := by
  cases byCol
  · exact hc.comp polyAfterFrame
  · exact hc.comp polyFirstFrame

private theorem polyLineOkRaw (byCol : Bool) {W : List Bool → List Bool} (hW : IsPolyTime W) :
    IsPolyTime fun s => lineOkRaw byCol (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hBet : IsPolyTime fun s => lineBetweenRaw byCol (firstFrame s) (afterFrame s) := by
    have ha := (hF.comp hF).comp hF
    have hb := ((hF.comp hA).comp hF).comp hF
    have hc := ((hF.comp hA).comp hA).comp hF
    have hd := hA.comp hF
    exact combine Bool.and
      (polyNatEq (polyLineAxis byCol hd) (polyLineAxis byCol ha))
      (combine Bool.or
        (combine Bool.and (polyNatLt (polyLinePos byCol ha) (polyLinePos byCol hd))
          (polyNatLt (polyLinePos byCol hd) (polyLinePos byCol hb)))
        (combine Bool.and (polyNatLt (polyLinePos byCol hb) (polyLinePos byCol hd))
          (polyNatLt (polyLinePos byCol hd) (polyLinePos byCol hc))))
  have hTrip : IsPolyTime fun s => lineTripleRaw byCol (firstFrame s) (afterFrame s) := by
    have hWr := hF.comp hF
    have ha := (hF.comp hA).comp hF
    have hb := (hF.comp hA).comp hA
    have hc := hA
    have hac := ha.comp hF
    have hbc := hb.comp hF
    have hcc := hc.comp hF
    exact combine Bool.or
      (polyNotB (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (polyNatEq (polyLineAxis byCol hac) (polyLineAxis byCol hbc))
                (polyNatEq (polyLineAxis byCol hbc) (polyLineAxis byCol hcc)))
              (polyNatLt (polyLinePos byCol hac) (polyLinePos byCol hbc)))
            (polyNatLt (polyLinePos byCol hbc) (polyLinePos byCol hcc)))
          (combine (fun u v => decide (u = v)) (polyHead (ha.comp hA)) (polyHead (hb.comp hA))))
        (combine (fun u v => decide (u = v)) (polyHead (hb.comp hA)) (polyHead (hc.comp hA)))))
      (polyAnyF hBet (polyPack ha (polyPack hb hc)) hWr)
  have hMid : IsPolyTime fun s =>
      allF (lineTripleRaw byCol)
        (delimit (firstFrame (firstFrame s)) ++
          (delimit (afterFrame (firstFrame s)) ++ afterFrame s))
        (firstFrame (firstFrame s)) :=
    polyAllF (P := lineTripleRaw byCol) hTrip
      (polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)) (hF.comp hF)
  have hOut : IsPolyTime fun s =>
      allF (fun Wa b => allF (lineTripleRaw byCol)
          (delimit (firstFrame Wa) ++ (delimit (afterFrame Wa) ++ b)) (firstFrame Wa))
        (delimit (firstFrame s) ++ afterFrame s) (firstFrame s) :=
    polyAllF (P := fun Wa b => allF (lineTripleRaw byCol)
        (delimit (firstFrame Wa) ++ (delimit (afterFrame Wa) ++ b)) (firstFrame Wa))
      hMid (polyPack hF hA) hF
  exact polyAllF
    (P := fun W₁ a => allF (fun Wa b => allF (lineTripleRaw byCol)
        (delimit (firstFrame Wa) ++ (delimit (afterFrame Wa) ++ b)) (firstFrame Wa))
      (delimit W₁ ++ a) W₁)
    hOut hW hW

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hConst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hNoThree : IsPolyTime noThreeScan := polyScan _ _ _
  have hLex : IsPolyTime fun s => lexLtRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (polyNatLt ((hF.comp hF).comp hF) ((hA.comp hF).comp hF))
      (combine Bool.and
        (polyNatEq ((hF.comp hF).comp hF) ((hA.comp hF).comp hF))
        (polyNatLt ((hF.comp hF).comp hA) ((hA.comp hF).comp hA)))
  have hAdj : IsPolyTime fun s => sideAdjRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and
        (polyNatEq (hF.comp hF) (hA.comp hF))
        (combine Bool.or
          (polyNatEq ((hF.comp hA).comp polySuccBits) (hA.comp hA))
          (polyNatEq ((hA.comp hA).comp polySuccBits) (hF.comp hA))))
      (combine Bool.and
        (polyNatEq (hF.comp hA) (hA.comp hA))
        (combine Bool.or
          (polyNatEq ((hF.comp hF).comp polySuccBits) (hA.comp hF))
          (polyNatEq ((hA.comp hF).comp polySuccBits) (hF.comp hF))))
  have hPCM : IsPolyTime fun s => pairColorMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyCellEqRaw (hA.comp hF) (hF.comp hF))
      (combine (fun a b => decide (a = b)) (polyHead (hA.comp hA)) (polyHead (hF.comp hA)))
  have hSkCell : IsPolyTime fun s =>
      anyF pairColorMatchRaw (delimit (firstFrame (afterFrame s)) ++ afterFrame (afterFrame s))
        (firstFrame s) :=
    polyAnyF hPCM (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hSk : IsPolyTime fun s =>
      skewerOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hcs := (hA.comp hF).comp hF
    have hrest := (hA.comp hF).comp hA
    have hfl := polyHead (hrest.comp hF)
    have hcl := hrest.comp hA
    have hbs := hA.comp hA
    exact combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and (polyNotB (hcs.comp polyIsEmpty)) (polyAllAdj hAdj hcs))
          (polyAll2 hSkCell hF hcs hbs))
        (combine Bool.or (polyNotB hfl)
          (polyFrameCountEq hcl ((hbs.comp hu).comp polyTrueFramesRaw))))
      (polyHead ((hbs.comp hu).comp hNoThree))
  have hm := hX.comp hF
  have hn := (hX.comp hA).comp hF
  have hS := (hX.comp hA).comp hA
  have hcs := hS.comp polyFlatCirclesRaw
  have hW' := hW.comp hF
  have hB' := hW.comp hA
  have hBounds := polyAllF
    (P := fun mn c =>
      decide (decodeNat (firstFrame c) < decodeNat (firstFrame mn)) &&
        decide (decodeNat (afterFrame c) < decodeNat (afterFrame mn)))
    (combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hA)))
    (polyPack hm hn) hcs
  have hCW := polyAllF
    (P := fun W₁ c => anyF (fun c' p => cellEqRaw (firstFrame p) c') c W₁)
    (polyAnyF (P := fun c' p => cellEqRaw (firstFrame p) c')
      (polyCellEqRaw (hA.comp hF) hF) hA hF) hW' hcs
  have hWC := polyAllF
    (P := fun cs₁ p => anyF (fun p' c => cellEqRaw c (firstFrame p')) p cs₁)
    (polyAnyF (P := fun p' c => cellEqRaw c (firstFrame p'))
      (polyCellEqRaw hA (hF.comp hF)) hA hF) hcs hW'
  have hLenEq := polyAll2 (P := fun _ _ _ => true) (polyHead (hConst [true])) (hConst []) hcs hW'
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and
                  (combine Bool.and (polyNotB (hm.comp polyIsEmpty))
                    (polyNotB (hn.comp polyIsEmpty)))
                  (polyAllAdj hLex hW'))
                hLenEq)
              hBounds)
            hCW)
          hWC)
        (polyAll2 hSk hW' hS hB'))
      (polyLineOkRaw false hW'))
    (polyLineOkRaw true hW')

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable OredangoInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list
          (polyDecodable_prod
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
            (polyDecodable_prod polyDecodable_bool polyDecodable_nat))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod
      (polyDecodable_list
        (polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
          polyDecodable_bool))
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Linear certificate length bound -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_bitEncode_cell_le_of_decode {p : List Bool} {c : ℕ × ℕ}
    (h : bitDecode (α := ℕ × ℕ) p = some c) :
    (bitEncode c).length ≤ p.length + 3 := by
  obtain ⟨p₁, p₂, rfl, h1, h2⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have e1 : decodeNat p₁ = c.1 := Option.some.inj h1
  have e2 : decodeNat p₂ = c.2 := Option.some.inj h2
  have s1 := size_decodeNat_le p₁
  have s2 := size_decodeNat_le p₂
  rw [e1] at s1
  rw [e2] at s2
  rw [BinaryNatEncoding.bitEncode_pair_nat_length, List.length_append, length_delimit]
  omega

private theorem length_bitEncode_list_sum {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length = _
    simp [List.length_append, length_delimit, ih]

private theorem length_certOf_le {x : List Bool} {i : OredangoInstance}
    (hx : bitDecode x = some i) (black : ℕ × ℕ → Bool) :
    (bitEncode (certOf i black)).length ≤ 42 * (x.length + 1) := by
  obtain ⟨m, n, S⟩ := i
  obtain ⟨mp, r1, rfl, -, hr1⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨np, Sp, rfl, -, hS⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr1
  have hWlen : (bitEncode (certOf (m, n, S) black).1).length =
      ((circles (m, n, S)).map fun c => 4 * (bitEncode c).length + 5).sum := by
    rw [length_bitEncode_list_sum]
    have hp := (certOf_W_perm (m, n, S) black).map (fun a => 2 * (bitEncode a).length + 1)
    rw [hp.sum_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    change 2 * (delimit (bitEncode c) ++ [black c]).length + 1 = _
    simp [length_delimit]
    omega
  have hcsSum : ∀ (csR : List Bool) (cs : List (ℕ × ℕ)), bitDecode csR = some cs →
      (cs.map fun c => 4 * (bitEncode c).length + 5).sum ≤ 17 * csR.length := by
    intro csR cs hcs
    change (undelimitBlocks csR).bind (List.mapM bitDecode) = some cs at hcs
    obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hcs
    have hEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
    have hfa := List.mapM_eq_some_iff_forall₂.mp hm
    rw [hEq]
    clear hcs hps hEq hm
    induction hfa with
    | nil => simp
    | cons h1 _ ih =>
      rename_i p c ps' cs'
      have hle := length_bitEncode_cell_le_of_decode h1
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
        length_delimit] at ih ⊢
      omega
  have hS1 : ((circles (m, n, S)).map fun c => 4 * (bitEncode c).length + 5).sum ≤
      17 * Sp.length := by
    change (undelimitBlocks Sp).bind (List.mapM bitDecode) = some S at hS
    obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hS
    have hEq := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
    have hfa := List.mapM_eq_some_iff_forall₂.mp hm
    rw [hEq]
    clear hx hr1 hWlen hS hps hEq hm
    induction hfa with
    | nil => simp [circles]
    | @cons p s ps' S' h1 _ ih =>
      obtain ⟨csR, rR, rfl, hcs, -⟩ :=
        Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h1
      have hb := hcsSum csR s.1 hcs
      simp only [circles, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.flatten_cons, List.length_append, length_delimit,
        Nat.mul_add] at ih ⊢
      omega
  have hS2 : (circles (m, n, S)).length ≤ Sp.length := by
    have h := sum_le_of_decode (α := List (ℕ × ℕ) × Bool × ℕ) (fun s => s.1.length)
      (fun p s hp => Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hp) hS
    simpa [circles, List.length_flatMap] using h
  have hS3 : S.length ≤ Sp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hS
  have hBsum : ∀ T : List (List (ℕ × ℕ) × Bool × ℕ),
      (T.map (fun s => 2 * (bitEncode (s.1.map black)).length + 1)).sum =
        6 * (T.flatMap (·.1)).length + T.length := by
    intro T
    induction T with
    | nil => simp
    | cons s T' ih =>
      simp only [List.map_cons, List.sum_cons, length_bitEncode_bits, List.length_map,
        List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have hBlen : (bitEncode (certOf (m, n, S) black).2).length ≤ 7 * Sp.length := by
    rw [length_bitEncode_list_sum]
    simp only [certOf, List.map_map, Function.comp_def, hBsum S]
    change 6 * (circles (m, n, S)).length + S.length ≤ 7 * Sp.length
    omega
  change (delimit (bitEncode (certOf (m, n, S) black).1) ++
    bitEncode (certOf (m, n, S) black).2).length ≤ _
  simp only [List.length_append, length_delimit, hWlen]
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
  classical
  refine ⟨Polynomial.C 42 * (Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OredangoInstance) x with
  | none =>
    simp [oredangoDec, hx, verify]
  | some i =>
    simp only [oredangoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, black, ha, hb, hc, hd⟩
      refine ⟨bitEncode (certOf i black), ?_, ?_⟩
      · simpa using length_certOf_le hx black
      · simp only [verify, hx, Option.isSome_some, bitDecode_bitEncode, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw ha hb hc hd
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.Oredango
