/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebrasDefs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card

-- Internal certificate representation, decoded verifier, soundness and completeness
-- for MATCHING FOR FINITELY PRESENTED ALGEBRAS membership in NP.

namespace MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras.Internal

open FirstOrder FirstOrder.Language
open MetaMathlibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebras
  (UnificationForFinitelyPresentedAlgebrasInstance UnificationForFinitelyPresentedAlgebrasFeasible
    lang tokens Congruent DefiningRelations symbolArities)
open MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras
  (HasVariable WellFormed)

public abbrev Tok := ℕ × ℕ
public abbrev Inst := UnificationForFinitelyPresentedAlgebrasInstance

-- A ground DAG node: `(idx, sym, opIdx, children)`.
public abbrev DagNode := ℕ × ℕ × ℕ × List ℕ

-- A prefix parse entry: `(pos, endPos, children, dagNode)`.
public abbrev ParseEntry := ℕ × ℕ × List ℕ × ℕ

-- One merge step of congruence closure: `(classTable, (a, b))`.
public abbrev MergeStep := List ℕ × (ℕ × ℕ)

-- Certificate layout: `((dagSize, D), PΓ, Ptgt, Qpat, steps, cFinal)`.
public abbrev Cert :=
  (ℕ × List DagNode) × List (List ParseEntry × List ParseEntry) ×
    List ParseEntry × List ParseEntry × List MergeStep × List ℕ

-- Terms, tokens, groundness and `Congruent`

private def mkFunc {ar : List ℕ} {l : ℕ} (s : Fin ar.length) (h : ar[s] = l) :
    (lang ar).Functions l := ⟨s, h⟩

private theorem tokens_var {ar : List ℕ} {α : Type} (f : α → ℕ) (a : α) :
    tokens f (Term.var a : (lang ar).Term α) = [(0, f a)] := rfl

private theorem tokens_func {ar : List ℕ} {α : Type} (f : α → ℕ) {l : ℕ}
    (s : (lang ar).Functions l) (ts : Fin l → (lang ar).Term α) :
    tokens f (Term.func s ts) =
      (1, s.1.val) :: (List.finRange l).flatMap (fun r => tokens f (ts r)) := by
  simp only [tokens, Term.listEncode, List.map_cons, Sum.elim_inr, List.map_flatMap]

private theorem tokens_pos {ar : List ℕ} {α : Type} (f : α → ℕ) (t : (lang ar).Term α) :
    0 < (tokens f t).length := by
  cases t <;> simp [tokens, Term.listEncode]

private theorem relabel_tokens {ar : List ℕ} {v : ℕ} (t : (lang ar).Term Empty) :
    tokens Fin.val (t.relabel Empty.elim : (lang ar).Term (Fin v)) = tokens Empty.elim t := by
  induction t with
  | var e => exact Empty.elim e
  | func s ts ih =>
    simp only [Term.relabel, tokens_func]
    congr 1
    exact List.flatMap_congr fun r _ => ih r

private theorem relabel_subst {ar : List ℕ} {v : ℕ} (t : (lang ar).Term Empty)
    (I : Fin v → (lang ar).Term Empty) :
    (t.relabel Empty.elim : (lang ar).Term (Fin v)).subst I = t := by
  induction t with
  | var e => exact Empty.elim e
  | func s ts ih =>
    simp only [Term.relabel, Term.subst]
    congr 1
    funext r
    exact ih r

private theorem ground_of_not_hasVariable {ar : List ℕ} {v : ℕ}
    (t : (lang ar).Term (Fin v)) (h : ¬ HasVariable (tokens Fin.val t)) :
    ∃ t₀ : (lang ar).Term Empty, t = t₀.relabel Empty.elim := by
  induction t with
  | var a =>
    exfalso
    exact h ⟨(0, a.val), by simp [tokens_var], rfl⟩
  | func s ts ih =>
    have hsub : ∀ r, ¬ HasVariable (tokens Fin.val (ts r)) := by
      intro r ⟨tok, htok, h0⟩
      apply h
      refine ⟨tok, ?_, h0⟩
      rw [tokens_func]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, htok⟩)
    choose u hu using fun r => ih r (hsub r)
    refine ⟨Term.func s u, ?_⟩
    simp only [Term.relabel]
    congr 1
    funext r
    exact hu r

private theorem congruent_refl {ar : List ℕ}
    (Γ : List ((lang ar).Term Empty × (lang ar).Term Empty)) (s : (lang ar).Term Empty) :
    Congruent Γ s s :=
  fun _ hR _ _ => hR.refl s

private theorem congruent_symm {ar : List ℕ}
    {Γ : List ((lang ar).Term Empty × (lang ar).Term Empty)} {s t : (lang ar).Term Empty}
    (h : Congruent Γ s t) : Congruent Γ t s :=
  fun R hR hΓ hC => hR.symm (h R hR hΓ hC)

private theorem congruent_trans {ar : List ℕ}
    {Γ : List ((lang ar).Term Empty × (lang ar).Term Empty)} {s t u : (lang ar).Term Empty}
    (h₁ : Congruent Γ s t) (h₂ : Congruent Γ t u) : Congruent Γ s u :=
  fun R hR hΓ hC => hR.trans (h₁ R hR hΓ hC) (h₂ R hR hΓ hC)

private theorem congruent_mem {ar : List ℕ}
    {Γ : List ((lang ar).Term Empty × (lang ar).Term Empty)} {s t : (lang ar).Term Empty}
    (h : (s, t) ∈ Γ) : Congruent Γ s t :=
  fun _ _ hΓ _ => hΓ (s, t) h

private theorem congruent_func {ar : List ℕ}
    {Γ : List ((lang ar).Term Empty × (lang ar).Term Empty)} {l : ℕ}
    (f : (lang ar).Functions l) {u v : Fin l → (lang ar).Term Empty}
    (h : ∀ r, Congruent Γ (u r) (v r)) :
    Congruent Γ (Term.func f u) (Term.func f v) :=
  fun R hR hΓ hC => hC f u v (fun r => h r R hR hΓ hC)

private theorem symbolArities_length (i : Inst) :
    (symbolArities i).length = i.1 + i.2.1.length := by
  simp [symbolArities]

private theorem symbolArities_lt {i : Inst} {s : ℕ} (hs : s < i.1) :
    ∃ h : s < (symbolArities i).length, (symbolArities i)[s]'h = 0 := by
  have hl : s < (symbolArities i).length := by rw [symbolArities_length]; omega
  refine ⟨hl, ?_⟩
  simp [symbolArities, List.getElem_append_left, hs]

private theorem symbolArities_ge {i : Inst} {s j : ℕ} (hj : j < i.2.1.length)
    (heq : i.1 + j = s) :
    ∃ h : s < (symbolArities i).length, (symbolArities i)[s]'h = i.2.1[j] := by
  have hl : s < (symbolArities i).length := by rw [symbolArities_length]; omega
  refine ⟨hl, ?_⟩
  subst heq
  simp [symbolArities, List.getElem_append_right]

-- Normal-form model over a closed subterm pool

private inductive Val (ar : List ℕ)
  | cls (q : ℕ)
  | app {l : ℕ} (f : (lang ar).Functions l) (args : Fin l → Val ar)

-- A class assignment `cls` on a list `S` of closed terms is congruence-closed when equal symbols
-- applied to class-equal arguments in `S` have equal classes.
private def PoolClosed {ar : List ℕ} (S : List ((lang ar).Term Empty))
    (cls : Fin S.length → ℕ) : Prop :=
  ∀ (a b : Fin S.length) {l : ℕ} (f : (lang ar).Functions l)
    (u v : Fin l → (lang ar).Term Empty),
    S[a] = Term.func f u → S[b] = Term.func f v →
    (∀ r, ∃ i j : Fin S.length, S[i] = u r ∧ S[j] = v r ∧ cls i = cls j) →
    cls a = cls b

private def PoolSubterm {ar : List ℕ} (S : List ((lang ar).Term Empty)) : Prop :=
  ∀ (a : Fin S.length) {l : ℕ} (f : (lang ar).Functions l) (u : Fin l → (lang ar).Term Empty),
    S[a] = Term.func f u → ∀ r, ∃ j : Fin S.length, S[j] = u r

private def PoolAxioms {ar : List ℕ} (Γ : List ((lang ar).Term Empty × (lang ar).Term Empty))
    (S : List ((lang ar).Term Empty)) (cls : Fin S.length → ℕ) : Prop :=
  ∀ p ∈ Γ, ∃ a b : Fin S.length, S[a] = p.1 ∧ S[b] = p.2 ∧ cls a = cls b

open Classical in
private noncomputable def applyVal {ar : List ℕ} (S : List ((lang ar).Term Empty))
    (cls : Fin S.length → ℕ) {l : ℕ} (f : (lang ar).Functions l)
    (vs : Fin l → Val ar) : Val ar :=
  if h : ∃ a : Fin S.length, ∃ u : Fin l → (lang ar).Term Empty,
      S[a] = Term.func f u ∧ ∀ r, ∃ j : Fin S.length, S[j] = u r ∧ vs r = Val.cls (cls j) then
    Val.cls (cls h.choose)
  else
    Val.app f vs

private theorem applyVal_eq_cls {ar : List ℕ} {S : List ((lang ar).Term Empty)}
    {cls : Fin S.length → ℕ} (hC : PoolClosed S cls) {l : ℕ} (f : (lang ar).Functions l)
    (vs : Fin l → Val ar) (a : Fin S.length) (u : Fin l → (lang ar).Term Empty)
    (ha : S[a] = Term.func f u)
    (hvs : ∀ r, ∃ j : Fin S.length, S[j] = u r ∧ vs r = Val.cls (cls j)) :
    applyVal S cls f vs = Val.cls (cls a) := by
  classical
  have hex : ∃ a' : Fin S.length, ∃ u' : Fin l → (lang ar).Term Empty,
      S[a'] = Term.func f u' ∧ ∀ r, ∃ j : Fin S.length, S[j] = u' r ∧ vs r = Val.cls (cls j) :=
    ⟨a, u, ha, hvs⟩
  simp only [applyVal, dite_eq_left hex]
  obtain ⟨u', ha', hvs'⟩ := hex.choose_spec
  congr 1
  refine hC hex.choose a f u' u ha' ha fun r => ?_
  obtain ⟨j₁, hj₁, hv₁⟩ := hvs' r
  obtain ⟨j₂, hj₂, hv₂⟩ := hvs r
  exact ⟨j₁, j₂, hj₁, hj₂, Val.cls.inj (hv₁.symm.trans hv₂)⟩

private noncomputable def evalVal {ar : List ℕ} (S : List ((lang ar).Term Empty))
    (cls : Fin S.length → ℕ) : (lang ar).Term Empty → Val ar
  | .var e => Empty.elim e
  | .func f ts => applyVal S cls f fun r => evalVal S cls (ts r)

private theorem evalVal_mem {ar : List ℕ} {S : List ((lang ar).Term Empty)}
    {cls : Fin S.length → ℕ} (hC : PoolClosed S cls) (hSub : PoolSubterm S) :
    ∀ (t : (lang ar).Term Empty) (a : Fin S.length),
      S[a] = t → evalVal S cls t = Val.cls (cls a) := by
  intro t
  induction t with
  | var e => exact Empty.elim e
  | func f ts ih =>
    intro a ha
    rw [evalVal]
    refine applyVal_eq_cls hC f _ a ts ha fun r => ?_
    obtain ⟨j, hj⟩ := hSub a f ts ha r
    exact ⟨j, hj, ih r j hj⟩

private theorem evalVal_eq_of_congruent {ar : List ℕ}
    {Γ : List ((lang ar).Term Empty × (lang ar).Term Empty)}
    {S : List ((lang ar).Term Empty)} {cls : Fin S.length → ℕ}
    (hC : PoolClosed S cls) (hSub : PoolSubterm S) (hAx : PoolAxioms Γ S cls)
    {s t : (lang ar).Term Empty} (h : Congruent Γ s t) :
    evalVal S cls s = evalVal S cls t := by
  refine h (fun a b => evalVal S cls a = evalVal S cls b)
    ⟨fun _ => rfl, fun e => e.symm, fun e₁ e₂ => e₁.trans e₂⟩ ?_ ?_
  · intro p hp
    obtain ⟨a, b, ha, hb, hab⟩ := hAx p hp
    rw [evalVal_mem hC hSub p.1 a ha, evalVal_mem hC hSub p.2 b hb, hab]
  · intro l f u v huv
    simp only [evalVal]
    congr 1
    funext r
    exact huv r

private theorem evalVal_func_eq_cls {ar : List ℕ} {S : List ((lang ar).Term Empty)}
    {cls : Fin S.length → ℕ} {l : ℕ} {f : (lang ar).Functions l}
    {ts : Fin l → (lang ar).Term Empty} {q : ℕ}
    (h : evalVal S cls (Term.func f ts) = Val.cls q) :
    ∃ (a : Fin S.length) (u : Fin l → (lang ar).Term Empty),
      S[a] = Term.func f u ∧ cls a = q ∧
      ∀ r, ∃ j : Fin S.length, S[j] = u r ∧ evalVal S cls (ts r) = Val.cls (cls j) := by
  classical
  rw [evalVal, applyVal] at h
  split_ifs at h with hex
  obtain ⟨u, ha, hvs⟩ := hex.choose_spec
  exact ⟨hex.choose, u, ha, Val.cls.inj h, hvs⟩

-- Decoded certificate check

@[expose] public def hasVar (l : List Tok) : Bool :=
  l.any fun t => decide (t.1 = 0)

private theorem hasVar_eq_true_iff (l : List Tok) : hasVar l = true ↔ HasVariable l := by
  simp [hasVar, HasVariable]

@[expose] public def isIndexed {β : Type} (m : ℕ) : List (ℕ × β) → Bool
  | [] => false
  | a :: rest =>
    decide (a.1 = 0) &&
      ((a :: rest).zip (rest.map Prod.fst ++ [m])).all fun p => decide (p.1.1 + 1 = p.2)

public theorem isIndexed_iff {β : Type} {m : ℕ} {L : List (ℕ × β)} :
    isIndexed m L = true ↔ L.length = m ∧ 0 < L.length ∧
      ∀ (k : ℕ) (hk : k < L.length), L[k].1 = k := by
  cases L with
  | nil => simp [isIndexed]
  | cons a rest =>
    simp only [isIndexed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.length_cons, Nat.zero_lt_succ, true_and]
    constructor
    · rintro ⟨ha, hstep⟩
      have hidx : ∀ (k : ℕ) (hk : k < (a :: rest).length), (a :: rest)[k].1 = k ∧
          (k + 1 = (a :: rest).length → (a :: rest)[k].1 + 1 = m) := by
        intro k
        induction k with
        | zero =>
          intro hk
          refine ⟨ha, fun hlast => ?_⟩
          have hmem : (a, (rest.map Prod.fst ++ [m])[0]'(by simp)) ∈
              (a :: rest).zip (rest.map Prod.fst ++ [m]) := by
            have := List.getElem_mem (l := (a :: rest).zip (rest.map Prod.fst ++ [m]))
              (n := 0) (by simp)
            simpa using this
          have h0 := hstep _ hmem
          cases rest with
          | nil => simpa using h0
          | cons _ _ => simp at hlast
        | succ k ih =>
          intro hk
          have hk' : k < (a :: rest).length := by omega
          have hmem : ((a :: rest)[k], (rest.map Prod.fst ++ [m])[k]'(by simp at hk' ⊢; omega)) ∈
              (a :: rest).zip (rest.map Prod.fst ++ [m]) := by
            have := List.getElem_mem (l := (a :: rest).zip (rest.map Prod.fst ++ [m]))
              (n := k) (by simp at hk' ⊢; omega)
            simpa using this
          have hstepk := hstep _ hmem
          have hk_val : (a :: rest)[k].1 = k := (ih hk').1
          have hrest : k < rest.length := by simp at hk; omega
          have hget : (rest.map Prod.fst ++ [m])[k]'(by simp; omega) = (a :: rest)[k + 1].1 := by
            rw [List.getElem_append_left (by simp only [List.length_map]; exact hrest)]
            simp
          rw [hget, hk_val] at hstepk
          refine ⟨hstepk.symm, fun hlast => ?_⟩
          have hmem2 : ((a :: rest)[k + 1],
              (rest.map Prod.fst ++ [m])[k + 1]'(by simp at hk ⊢; omega)) ∈
              (a :: rest).zip (rest.map Prod.fst ++ [m]) := by
            have := List.getElem_mem (l := (a :: rest).zip (rest.map Prod.fst ++ [m]))
              (n := k + 1) (by simp at hk ⊢; omega)
            simpa using this
          have hstep2 := hstep _ hmem2
          have hlen_rest : rest.length = k + 1 := by simp at hlast; omega
          have hget2 : (rest.map Prod.fst ++ [m])[k + 1]'(by simp; omega) = m := by
            rw [List.getElem_append_right (by simp [hlen_rest])]
            simp [hlen_rest]
          rwa [hget2] at hstep2
      have hlast := (hidx rest.length (by simp)).2 (by simp)
      have hval := (hidx rest.length (by simp)).1
      exact ⟨by omega, fun k hk => (hidx k hk).1⟩
    · rintro ⟨hlen, hidx⟩
      refine ⟨hidx 0 (by simp), fun p hp => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hk_lt : k < rest.length + 1 := by
        simp only [List.length_zip, List.length_cons, List.length_append, List.length_map,
          List.length_nil] at hk
        omega
      simp only [List.getElem_zip]
      have h1 := hidx k (by simp; omega)
      by_cases hlt : k < rest.length
      · rw [List.getElem_append_left (by simp only [List.length_map]; exact hlt), List.getElem_map]
        have h2 := hidx (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h2
        omega
      · have heq : k = rest.length := by omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, Nat.sub_self, List.getElem_singleton]
        omega

@[expose] public def dagNodeOk (g : ℕ) (ops : List ℕ) (node : DagNode) : Bool :=
  let (idx, sym, opIdx, ch) := node
  ch.all (fun c => decide (c < idx)) &&
    if decide (sym < g) then ch.isEmpty
    else decide (opIdx < ops.length) && decide (g + opIdx = sym) &&
      decide (ch.length = ops.getD opIdx 0)

@[expose] public def checkDag (g : ℕ) (ops : List ℕ) (dagSize : ℕ) (D : List DagNode) : Bool :=
  isIndexed dagSize D && D.all (dagNodeOk g ops)

@[expose] public def sliceOk (P : List ParseEntry) (entry : ParseEntry) : Bool :=
  let (pos, endPos, ch, _) := entry
  let total := (P.headD (0, 0, [], 0)).2.1
  decide (pos < endPos) && !decide (total < endPos) &&
    match ch with
    | [] => decide (pos + 1 = endPos)
    | c₀ :: cs =>
      decide (pos + 1 = c₀) &&
        ((c₀ :: cs).zip (cs ++ [endPos])).all fun p =>
          decide (p.1 < P.length) && decide ((P.getD p.1 (0, 0, [], 0)).2.1 = p.2)

@[expose] public def groundEntryOk (D : List DagNode) (P : List ParseEntry)
    (tok : Tok) (entry : ParseEntry) : Bool :=
  let (_, _, ch, node) := entry
  let d := D.getD node (0, 0, 0, [])
  sliceOk P entry && decide (node < D.length) &&
    decide (tok.1 = 1) && decide (tok.2 = d.2.1) &&
    (decide (ch.length = d.2.2.2.length) &&
      (ch.zip d.2.2.2).all fun p =>
        decide (p.1 < P.length) && decide ((P.getD p.1 (0, 0, [], 0)).2.2.2 = p.2))

@[expose] public def checkGroundParse (D : List DagNode) (toks : List Tok)
    (P : List ParseEntry) : Bool :=
  isIndexed (P.headD (0, 0, [], 0)).2.1 P &&
    (decide (toks.length = P.length) &&
      (toks.zip P).all fun p => groundEntryOk D P p.1 p.2)

@[expose] public def strictDec (c : List ℕ) : Bool :=
  match c with
  | [] => true
  | x :: xs => ((x :: xs).zip (xs ++ [0])).all fun p => decide (p.2 < p.1)

private theorem strictDec_nodup {c : List ℕ} (h : strictDec c = true) :
    ∀ {i j : ℕ} (hi : i < c.length) (hj : j < c.length), c[i] = c[j] → i = j := by
  have hdec : ∀ (k : ℕ) (hk : k + 1 < c.length), c[k + 1] < c[k] := by
    cases c with
    | nil => intro k hk; simp at hk
    | cons x xs =>
      simp only [strictDec, List.all_eq_true, decide_eq_true_eq] at h
      intro k hk
      have hk' : k < xs.length := by simp at hk; omega
      have hmem : ((x :: xs)[k], (xs ++ [0])[k]'(by simp; omega)) ∈
          (x :: xs).zip (xs ++ [0]) := by
        have := List.getElem_mem (l := (x :: xs).zip (xs ++ [0])) (n := k) (by simp; omega)
        simpa using this
      have hlt := h _ hmem
      rwa [List.getElem_append_left hk'] at hlt
  have hmono : ∀ {a b : ℕ} (hab : a < b) (hb : b < c.length), c[b] < c[a] := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
      · exact (hdec b hb).trans (ih hlt (by omega))
      · exact hdec a hb
  intro i j hi hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (ne_of_gt (hmono hlt hj))
  · rfl
  · exact absurd heq (ne_of_lt (hmono hgt hi))

@[expose] public def axiomHit (PΓ : List (List ParseEntry × List ParseEntry)) (ab : ℕ × ℕ) : Bool :=
  PΓ.any fun pPair =>
    let nl := (pPair.1.headD (0, 0, [], 0)).2.2.2
    let nr := (pPair.2.headD (0, 0, [], 0)).2.2.2
    (decide (nl = ab.1) && decide (nr = ab.2)) || (decide (nl = ab.2) && decide (nr = ab.1))

@[expose] public def congHit (D : List DagNode) (c : List ℕ) (a b : ℕ) : Bool :=
  let da := D.getD a (0, 0, 0, [])
  let db := D.getD b (0, 0, 0, [])
  decide (da.2.1 = db.2.1) &&
    (decide (da.2.2.2.length = db.2.2.2.length) &&
      (da.2.2.2.zip db.2.2.2).all fun p => decide (c.getD p.1 0 = c.getD p.2 0))

@[expose] public def stepOk (D : List DagNode) (PΓ : List (List ParseEntry × List ParseEntry))
    (cur nxt : MergeStep) : Bool :=
  let (c, ab) := cur
  let c' := nxt.1
  let ca := c.getD ab.1 0
  let cb := c.getD ab.2 0
  decide (ab.1 < D.length) && decide (ab.2 < D.length) &&
    (axiomHit PΓ ab || congHit D c ab.1 ab.2) &&
    (decide (c.length = c'.length) &&
      (c.zip c').all fun p => if decide (p.1 = cb) then decide (p.2 = ca) else decide (p.2 = p.1))

@[expose] public def checkCongruence (D : List DagNode)
    (PΓ : List (List ParseEntry × List ParseEntry))
    (steps : List MergeStep) (cFinal : List ℕ) : Bool :=
  let cFirst := (steps.headD (cFinal, (0, 0))).1
  decide (cFirst.length = D.length) && strictDec cFirst &&
    (match steps with
    | [] => true
    | s :: rest => ((s :: rest).zip (rest ++ [(cFinal, (0, 0))])).all fun p =>
        stepOk D PΓ p.1 p.2)

@[expose] public def patEntryOk (D : List DagNode) (v : ℕ) (cFinal : List ℕ) (Q : List ParseEntry)
    (tok : Tok) (entry : ParseEntry) : Bool :=
  let (_, _, ch, node) := entry
  let d := D.getD node (0, 0, 0, [])
  sliceOk Q entry && decide (node < D.length) &&
    if decide (tok.1 = 0) then
      decide (tok.2 < v) && ch.isEmpty
    else
      decide (tok.1 = 1) && decide (tok.2 = d.2.1) &&
        (decide (ch.length = d.2.2.2.length) &&
          (ch.zip d.2.2.2).all fun p =>
            decide (p.1 < Q.length) &&
              decide (cFinal.getD (Q.getD p.1 (0, 0, [], 0)).2.2.2 0 = cFinal.getD p.2 0))

@[expose] public def varConsistent (pat : List Tok) (Q : List ParseEntry) : Bool :=
  decide (pat.length = Q.length) &&
    (pat.zip Q).all fun p₁ =>
      if decide (p₁.1.1 = 0) then
        decide (pat.length = Q.length) &&
          (pat.zip Q).all fun p₂ =>
            if decide (p₂.1.1 = 0) && decide (p₂.1.2 = p₁.1.2) then
              decide (p₂.2.2.2.2 = p₁.2.2.2.2)
            else true
      else true

@[expose] public def checkPattern (D : List DagNode) (v : ℕ) (cFinal : List ℕ)
    (Ptgt : List ParseEntry) (pat : List Tok) (Q : List ParseEntry) : Bool :=
  isIndexed (Q.headD (0, 0, [], 0)).2.1 Q &&
    (decide (pat.length = Q.length) &&
      (pat.zip Q).all fun p => patEntryOk D v cFinal Q p.1 p.2) &&
    varConsistent pat Q &&
    decide (cFinal.getD (Q.headD (0, 0, [], 0)).2.2.2 0 =
      cFinal.getD (Ptgt.headD (0, 0, [], 0)).2.2.2 0)

@[expose] public def check (i : Inst) (cert : Cert) : Bool :=
  let (g, ops, rawΓ, v, rawX, rawY) := i
  let ((dagSize, D), PΓ, Ptgt, Qpat, steps, cFinal) := cert
  let hx := hasVar rawX
  let hy := hasVar rawY
  let pat := if hx then rawX else rawY
  let tgt := if hx then rawY else rawX
  (hx != hy) &&
    checkDag g ops dagSize D &&
    (decide (rawΓ.length = PΓ.length) &&
      (rawΓ.zip PΓ).all fun p =>
        checkGroundParse D p.1.1 p.2.1 && checkGroundParse D p.1.2 p.2.2) &&
    checkGroundParse D tgt Ptgt &&
    checkCongruence D PΓ steps cFinal &&
    checkPattern D v cFinal Ptgt pat Qpat

-- Soundness

private def DagValid (i : Inst) (D : List DagNode) : Prop :=
  0 < D.length ∧
    (∀ (k : ℕ) (hk : k < D.length), D[k].1 = k) ∧
    (∀ (k : ℕ) (hk : k < D.length),
      (∀ c ∈ D[k].2.2.2, c < k) ∧
      ∃ hs : D[k].2.1 < (symbolArities i).length,
        (symbolArities i)[D[k].2.1]'hs = D[k].2.2.2.length)

private theorem dagValid_of_checkDag {i : Inst} {dagSize : ℕ} {D : List DagNode}
    (h : checkDag i.1 i.2.1 dagSize D = true) : DagValid i D := by
  simp only [checkDag, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hidx, hall⟩ := h
  obtain ⟨_, hpos, hpos_eq⟩ := isIndexed_iff.mp hidx
  refine ⟨hpos, hpos_eq, fun k hk => ?_⟩
  have hn := hall D[k] (List.getElem_mem hk)
  rcases hdk : D[k] with ⟨idx, sym, opIdx, ch⟩
  have hki : idx = k := by simpa [hdk] using hpos_eq k hk
  subst hki
  simp only [hdk, dagNodeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨hch, hsym⟩ := hn
  refine ⟨fun c hc => hch c hc, ?_⟩
  split_ifs at hsym with hlt
  · obtain ⟨hs, ha⟩ := symbolArities_lt (i := i) hlt
    exact ⟨hs, by rw [ha, List.isEmpty_iff.mp hsym]; rfl⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsym
    obtain ⟨⟨hop, hadd⟩, hlen⟩ := hsym
    obtain ⟨hs, ha⟩ := symbolArities_ge (i := i) hop hadd
    refine ⟨hs, ?_⟩
    rw [ha, hlen, List.getD_eq_getElem _ _ hop]

private noncomputable def dagTerm (i : Inst) (D : List DagNode) (k : ℕ) :
    Option ((lang (symbolArities i)).Term Empty) :=
  match D[k]? with
  | none => none
  | some (_, sym, _, ch) =>
    if hs : sym < (symbolArities i).length then
      if ha : (symbolArities i)[sym]'hs = ch.length then
        if hc : ∀ c ∈ ch, c < k then
          if hdef : ∀ r : Fin ch.length, (dagTerm i D ch[r]).isSome then
            some (Term.func (mkFunc ⟨sym, hs⟩ ha)
              fun r => (dagTerm i D ch[r]).get (hdef r))
          else none
        else none
      else none
    else none
termination_by k
decreasing_by
  all_goals exact hc _ (List.getElem_mem _)

private theorem dagTerm_isSome {i : Inst} {D : List DagNode} (hD : DagValid i D) :
    ∀ (k : ℕ), k < D.length → (dagTerm i D k).isSome := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨hch, hs, ha⟩ := hD.2.2 k hk
    rw [dagTerm, List.getElem?_eq_getElem hk]
    rcases hdk : D[k] with ⟨idx, sym, opIdx, ch⟩
    simp only [hdk] at hch hs ha
    have hdef : ∀ r : Fin ch.length, (dagTerm i D ch[r]).isSome := fun r =>
      ih ch[r] (hch _ (List.getElem_mem r.isLt)) ((hch _ (List.getElem_mem r.isLt)).trans hk)
    dsimp only
    rw [dite_eq_left hs, dite_eq_left ha, dite_eq_left hch, dite_eq_left hdef]
    rfl

private noncomputable def dagTermVal (i : Inst) (D : List DagNode) (hD : DagValid i D)
    (k : ℕ) (hk : k < D.length) : (lang (symbolArities i)).Term Empty :=
  (dagTerm i D k).get (dagTerm_isSome hD k hk)

private theorem dagTermVal_eq {i : Inst} {D : List DagNode} (hD : DagValid i D)
    {k : ℕ} (hk : k < D.length) :
    ∃ (hs : D[k].2.1 < (symbolArities i).length)
      (ha : (symbolArities i)[D[k].2.1]'hs = D[k].2.2.2.length),
      dagTermVal i D hD k hk =
        Term.func (mkFunc ⟨D[k].2.1, hs⟩ ha)
          fun r : Fin D[k].2.2.2.length =>
            dagTermVal i D hD (D[k].2.2.2)[r]
              ((hD.2.2 k hk).1 _ (List.getElem_mem r.isLt) |>.trans hk) := by
  obtain ⟨hch, hs, ha⟩ := hD.2.2 k hk
  refine ⟨hs, ha, ?_⟩
  have hdt : dagTerm i D k = some (Term.func (mkFunc ⟨D[k].2.1, hs⟩ ha)
      fun r : Fin D[k].2.2.2.length =>
        dagTermVal i D hD (D[k].2.2.2)[r]
          ((hD.2.2 k hk).1 _ (List.getElem_mem r.isLt) |>.trans hk)) := by
    rw [dagTerm, List.getElem?_eq_getElem hk]
    dsimp only
    have hdef : ∀ r : Fin D[k].2.2.2.length, (dagTerm i D (D[k].2.2.2)[r]).isSome := fun r =>
      dagTerm_isSome hD (D[k].2.2.2)[r]
        (((hD.2.2 k hk).1 _ (List.getElem_mem r.isLt)).trans hk)
    rw [dite_eq_left hs, dite_eq_left ha, dite_eq_left hch, dite_eq_left hdef]
    rfl
  unfold dagTermVal
  simp only [hdt, Option.get_some]
  rfl

-- Telescoping consecutive slices of a list.
private theorem slice_flatMap_eq {α : Type} (l : List α) :
    ∀ (ch : List ℕ) (start endPos : ℕ) (e : ℕ → ℕ) (f : Fin ch.length → List α)
      (hne : ch ≠ []),
      ch.headD 0 = start →
      (∀ (r : ℕ) (hr : r + 1 < ch.length), e ch[r] = ch[r + 1]) →
      e (ch.getLast hne) = endPos →
      (∀ (r : ℕ) (hr : r < ch.length), ch[r] ≤ e ch[r]) →
      (∀ r : Fin ch.length, f r = (l.drop ch[r]).take (e ch[r] - ch[r])) →
      (List.finRange ch.length).flatMap f = (l.drop start).take (endPos - start) := by
  intro ch
  induction ch with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons c cs ih =>
    intro start endPos e f _ hhead hstep hlast hle hf
    simp only [List.headD_cons] at hhead
    subst hhead
    cases cs with
    | nil =>
      simp only [List.length_singleton, List.finRange_succ, List.finRange_zero,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hf 0]
      simp only [List.getLast_singleton] at hlast
      simp [hlast]
    | cons c' cs' =>
      change (List.finRange ((c' :: cs').length + 1)).flatMap f = _
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      have h0 : e c = c' := hstep 0 (by simp)
      have hc_le : c ≤ c' := h0 ▸ hle 0 (by simp)
      have hrest := ih c' endPos e (fun r => f r.succ) (by simp) rfl
        (fun r hr => hstep (r + 1) (by simp at hr ⊢; omega))
        (by simpa using hlast)
        (fun r hr => hle (r + 1) (by simp at hr ⊢; omega))
        (fun r => hf r.succ)
      rw [hrest, hf 0]
      change (l.drop c).take (e c - c) ++ (l.drop c').take (endPos - c') = _
      rw [h0]
      have hce : c' ≤ endPos := by
        clear hrest hf f
        suffices ∀ (xs : List ℕ) (a : ℕ),
            (∀ (r : ℕ) (hr : r + 1 < (a :: xs).length), e (a :: xs)[r] = (a :: xs)[r + 1]) →
            e ((a :: xs).getLast (by simp)) = endPos →
            (∀ (r : ℕ) (hr : r < (a :: xs).length), (a :: xs)[r] ≤ e (a :: xs)[r]) →
            a ≤ endPos from
          this cs' c' (fun r hr => hstep (r + 1) (by simp at hr ⊢; omega))
            (by simpa using hlast) (fun r hr => hle (r + 1) (by simp at hr ⊢; omega))
        intro xs
        induction xs with
        | nil =>
          intro a _ hl hle'
          simp only [List.getLast_singleton] at hl
          have h0 := hle' 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          omega
        | cons b ys ihy =>
          intro a hs hl hle'
          have hab : a ≤ b := by
            have h1 := hs 0 (by simp)
            have h2 := hle' 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
            omega
          exact hab.trans (ihy b (fun r hr => hs (r + 1) (by simp at hr ⊢; omega))
            (by simpa using hl) (fun r hr => hle' (r + 1) (by simp at hr ⊢; omega)))
      have hdrop : l.drop c' = (l.drop c).drop (c' - c) := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [hdrop, ← List.take_add]
      congr 1
      omega

private theorem slice_props {P : List ParseEntry} {p : ℕ} (hp : p < P.length)
    (hidx : P.length = (P.headD (0, 0, [], 0)).2.1 ∧ ∀ (q : ℕ) (hq : q < P.length), P[q].1 = q)
    (hslice : ∀ (q : ℕ) (hq : q < P.length), sliceOk P P[q] = true) :
    p < P[p].2.1 ∧ P[p].2.1 ≤ P.length ∧
      (P[p].2.2.1 = [] → P[p].2.1 = p + 1) ∧
      (∀ (hne : P[p].2.2.1 ≠ []),
        P[p].2.2.1.headD 0 = p + 1 ∧
        (∀ c ∈ P[p].2.2.1, p < c ∧ c < P.length) ∧
        (∀ (r : ℕ) (hr : r + 1 < P[p].2.2.1.length),
          (P.getD (P[p].2.2.1)[r] (0, 0, [], 0)).2.1 = (P[p].2.2.1)[r + 1]) ∧
        (P.getD (P[p].2.2.1.getLast hne) (0, 0, [], 0)).2.1 = P[p].2.1) := by
  have hs := hslice p hp
  have hpos : P[p].1 = p := hidx.2 p hp
  set endPos := P[p].2.1
  set ch := P[p].2.2.1
  set node := P[p].2.2.2
  have hpp : P[p] = (p, endPos, ch, node) := by
    rcases h : P[p] with ⟨a, b, c, d⟩
    simp only [endPos, ch, node, h]
    have ha : a = p := by simpa [h] using hpos
    rw [ha]
  rw [hpp] at hs
  simp only [sliceOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, ← hidx.1] at hs
  obtain ⟨⟨hlt, hle⟩, hch⟩ := hs
  refine ⟨hlt, hle, ?_, ?_⟩
  · intro he
    change ch = [] at he
    rw [he] at hch
    exact (of_decide_eq_true hch).symm
  · intro hne
    change ch ≠ [] at hne
    cases hch_eq : ch with
    | nil => exact absurd hch_eq hne
    | cons c₀ cs =>
      rw [hch_eq] at hch
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hch
      obtain ⟨hc₀, hall⟩ := hch
      have hzip : ∀ (r : ℕ) (hr : r < (c₀ :: cs).length),
          (c₀ :: cs)[r] < P.length ∧
          (P.getD (c₀ :: cs)[r] (0, 0, [], 0)).2.1 =
            (cs ++ [endPos])[r]'(by simp at hr ⊢; omega) := by
        intro r hr
        have hmem : ((c₀ :: cs)[r], (cs ++ [endPos])[r]'(by simp at hr ⊢; omega)) ∈
            (c₀ :: cs).zip (cs ++ [endPos]) := by
          have := List.getElem_mem (l := (c₀ :: cs).zip (cs ++ [endPos]))
            (n := r) (by simp at hr ⊢; omega)
          simpa using this
        exact hall _ hmem
      have hgt : ∀ (r : ℕ) (hr : r < (c₀ :: cs).length), p < (c₀ :: cs)[r] := by
        intro r
        induction r with
        | zero => intro _; simp [← hc₀]
        | succ r ihr =>
          intro hr
          have hr' : r < (c₀ :: cs).length := by omega
          have h1 := ihr hr'
          obtain ⟨hltP, heq⟩ := hzip r hr'
          have hr_cs : r < cs.length := by simp at hr; omega
          rw [List.getElem_append_left hr_cs] at heq
          set cr := (c₀ :: cs)[r]
          have hqs := hslice cr hltP
          simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq] at hqs
          have hqpos := hidx.2 cr hltP
          rw [List.getD_eq_getElem _ _ hltP] at heq
          have : cr < P[cr].2.1 := by
            have := hqs.1.1
            rwa [hqpos] at this
          simp only [List.getElem_cons_succ]
          omega
      change ch.headD 0 = p + 1 ∧ (∀ c ∈ ch, p < c ∧ c < P.length) ∧
        (∀ (r : ℕ) (hr : r + 1 < ch.length), (P.getD ch[r] (0, 0, [], 0)).2.1 = ch[r + 1]) ∧
        (P.getD (ch.getLast hne) (0, 0, [], 0)).2.1 = endPos
      simp only [hch_eq]
      refine ⟨hc₀.symm, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
        exact ⟨hgt r hr, (hzip r hr).1⟩
      · intro r hr
        have := (hzip r (by omega)).2
        rwa [List.getElem_append_left (by simp at hr; omega)] at this
      · rw [List.getLast_eq_getElem]
        have := (hzip ((c₀ :: cs).length - 1) (by simp)).2
        simpa [List.getElem_append_right] using this

private theorem groundParse_sound {i : Inst} {D : List DagNode} (hD : DagValid i D)
    {toks : List Tok} {P : List ParseEntry} (h : checkGroundParse D toks P = true) :
    0 < P.length ∧ ∃ (hn : (P.headD (0, 0, [], 0)).2.2.2 < D.length),
      tokens Empty.elim (dagTermVal i D hD (P.headD (0, 0, [], 0)).2.2.2 hn) = toks := by
  simp only [checkGroundParse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hidx, hlen, hall⟩ := h
  obtain ⟨hPm, hpos, hpos_eq⟩ := isIndexed_iff.mp hidx
  have hentry : ∀ (p : ℕ) (hp : p < P.length),
      groundEntryOk D P (toks[p]'(by omega)) P[p] = true := by
    intro p hp
    have hmem : (toks[p]'(by omega), P[p]) ∈ toks.zip P := by
      have := List.getElem_mem (l := toks.zip P) (n := p) (by simp [hlen, hp])
      simpa using this
    exact hall _ hmem
  have hslice : ∀ (p : ℕ) (hp : p < P.length), sliceOk P P[p] = true := by
    intro p hp
    have := hentry p hp
    simp only [groundEntryOk, Bool.and_eq_true] at this
    exact this.1.1.1.1
  have hmain : ∀ (d p : ℕ) (hp : p < P.length), P.length - p = d →
      ∃ hn : P[p].2.2.2 < D.length,
        tokens Empty.elim (dagTermVal i D hD P[p].2.2.2 hn) =
          (toks.drop p).take (P[p].2.1 - p) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hp hd
      have he := hentry p hp
      have hsp := slice_props hp ⟨hPm, hpos_eq⟩ hslice
      rcases hpp : P[p] with ⟨pos, endPos, ch, node⟩
      have hpos_p : pos = p := by simpa [hpp] using hpos_eq p hp
      subst pos
      simp only [hpp] at hsp
      obtain ⟨hlt, hle, hnil, hcons⟩ := hsp
      simp only [hpp, groundEntryOk, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at he
      obtain ⟨⟨⟨⟨_, hnode⟩, htok1⟩, htok2⟩, hchlen, hchzip⟩ := he
      refine ⟨hnode, ?_⟩
      obtain ⟨hs, ha, hterm⟩ := dagTermVal_eq hD hnode
      rw [hterm, tokens_func]
      rw [List.getD_eq_getElem _ _ hnode] at htok2 hchlen hchzip
      have hhead : (toks.drop p).take (endPos - p) =
          toks[p]'(by omega) :: (toks.drop (p + 1)).take (endPos - (p + 1)) := by
        have h1 : endPos - p = (endPos - (p + 1)) + 1 := by omega
        rw [h1, List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
      rw [hhead]
      have htok_eq : ((1, D[node].2.1) : Tok) = toks[p]'(by omega) :=
        Prod.ext htok1.symm htok2.symm
      congr 1
      have hch_eq : ∀ r : Fin D[node].2.2.2.length,
          ∃ hcr : ch[r.val]'(by omega) < P.length,
            P[ch[r.val]'(by omega)].2.2.2 = (D[node].2.2.2)[r] := by
        intro r
        have hmem : (ch[r.val]'(by omega), (D[node].2.2.2)[r]) ∈ ch.zip D[node].2.2.2 := by
          have := List.getElem_mem (l := ch.zip D[node].2.2.2) (n := r.val) (by simp [hchlen])
          simpa using this
        have hr := hchzip _ hmem
        refine ⟨hr.1, ?_⟩
        rw [List.getD_eq_getElem _ _ hr.1] at hr
        exact hr.2
      cases hch_cases : ch with
      | nil =>
        have hdl : D[node].2.2.2.length = 0 := by simp [hch_cases] at hchlen; omega
        have hend : endPos = p + 1 := hnil hch_cases
        simp [hdl, hend]
      | cons c₀ cs =>
        obtain ⟨hstart, hbounds, hstep, hlast⟩ := hcons (by simp [hch_cases])
        have hlen_eq : D[node].2.2.2.length = ch.length := hchlen.symm
        have hrec : ∀ r : Fin ch.length,
            tokens Empty.elim (dagTermVal i D hD
              ((D[node].2.2.2)[r.val]'(by omega))
              ((hD.2.2 node hnode).1 _ (List.getElem_mem (by omega)) |>.trans hnode)) =
              (toks.drop ch[r]).take
                ((P[ch[r] ]'((hbounds ch[r] (List.getElem_mem r.isLt)).2)).2.1 - ch[r]) := by
          intro r
          have hc_lt : ch[r] < P.length := (hbounds ch[r] (List.getElem_mem r.isLt)).2
          have hc_gt : p < ch[r] := (hbounds ch[r] (List.getElem_mem r.isLt)).1
          obtain ⟨hn', hsub⟩ := ih (P.length - ch[r]) (by omega) ch[r] hc_lt rfl
          obtain ⟨_, hneq⟩ := hch_eq ⟨r.val, by omega⟩
          have hneq' : (D[node].2.2.2)[r.val]'(by omega) = (P[ch[r] ]'hc_lt).2.2.2 := hneq.symm
          have heq_t : dagTermVal i D hD ((D[node].2.2.2)[r.val]'(by omega))
              ((hD.2.2 node hnode).1 _ (List.getElem_mem (by omega)) |>.trans hnode) =
              dagTermVal i D hD (P[ch[r] ]'hc_lt).2.2.2 hn' := by
            simp only [dagTermVal, hneq']
          rw [heq_t, hsub]
        have hflat : (List.finRange D[node].2.2.2.length).flatMap
            (fun r : Fin D[node].2.2.2.length =>
              tokens Empty.elim (dagTermVal i D hD (D[node].2.2.2)[r]
                ((hD.2.2 node hnode).1 _ (List.getElem_mem r.isLt) |>.trans hnode))) =
            (List.finRange ch.length).flatMap (fun r : Fin ch.length =>
              (toks.drop ch[r]).take ((P.getD ch[r] (0, 0, [], 0)).2.1 - ch[r])) := by
          have hstep_f : ∀ r : Fin D[node].2.2.2.length,
              tokens Empty.elim (dagTermVal i D hD (D[node].2.2.2)[r]
                ((hD.2.2 node hnode).1 _ (List.getElem_mem r.isLt) |>.trans hnode)) =
              (toks.drop (ch[r.val]'(by omega))).take
                ((P.getD (ch[r.val]'(by omega)) (0, 0, [], 0)).2.1 - ch[r.val]'(by omega)) := by
            intro r
            have hc_lt : ch[r.val]'(by omega) < P.length :=
              (hbounds _ (List.getElem_mem (by omega))).2
            rw [List.getD_eq_getElem _ _ hc_lt]
            exact hrec ⟨r.val, by omega⟩
          clear hrec hch_eq
          have : ∀ (n m : ℕ) (he : n = m) (g₁ : Fin n → List Tok) (g₂ : Fin m → List Tok),
              (∀ r : Fin n, g₁ r = g₂ ⟨r.val, he ▸ r.isLt⟩) →
              (List.finRange n).flatMap g₁ = (List.finRange m).flatMap g₂ := by
            rintro n _ rfl g₁ g₂ hg
            exact List.flatMap_congr fun r _ => hg r
          exact this _ _ hlen_eq _ _ hstep_f
        rw [hflat]
        refine slice_flatMap_eq toks ch (p + 1) endPos
          (fun c => (P.getD c (0, 0, [], 0)).2.1) _
          (by simp [hch_cases]) hstart hstep hlast ?_ (fun _ => rfl)
        intro r hr
        have hc_lt : ch[r] < P.length := (hbounds _ (List.getElem_mem hr)).2
        rw [List.getD_eq_getElem _ _ hc_lt]
        exact (slice_props hc_lt ⟨hPm, hpos_eq⟩ hslice).1.le
  obtain ⟨hn0, htok0⟩ := hmain P.length 0 hpos (by simp)
  have hhd : (P.headD (0, 0, [], 0)) = P[0] := by
    cases P with
    | nil => simp at hpos
    | cons _ _ => rfl
  refine ⟨hpos, by rwa [hhd], ?_⟩
  simp only [hhd]
  rw [htok0]
  have he0 : P[0].2.1 = P.length := by rw [← hhd, ← hPm]
  rw [he0, Nat.sub_zero, List.drop_zero, ← hlen, List.take_length]

private theorem congruence_sound {i : Inst} {D : List DagNode} (hD : DagValid i D)
    {PΓ : List (List ParseEntry × List ParseEntry)}
    (hPΓ : ∀ p ∈ PΓ, 0 < p.1.length ∧ 0 < p.2.length ∧
      (p.1.headD (0, 0, [], 0)).2.2.2 < D.length ∧ (p.2.headD (0, 0, [], 0)).2.2.2 < D.length)
    {steps : List MergeStep} {cFinal : List ℕ}
    (hc : checkCongruence D PΓ steps cFinal = true) :
    let Γ := PΓ.attach.map fun ⟨p, hp⟩ =>
      (dagTermVal i D hD _ (hPΓ p hp).2.2.1, dagTermVal i D hD _ (hPΓ p hp).2.2.2)
    cFinal.length = D.length ∧
      ∀ {u w : ℕ} (hu : u < D.length) (hw : w < D.length),
        cFinal.getD u 0 = cFinal.getD w 0 →
        Congruent Γ (dagTermVal i D hD u hu) (dagTermVal i D hD w hw) := by
  intro Γ
  have hstep_pres : ∀ (cur nxt : MergeStep),
      cur.1.length = D.length →
      (∀ {u w : ℕ} (hu : u < D.length) (hw : w < D.length),
        cur.1.getD u 0 = cur.1.getD w 0 →
        Congruent Γ (dagTermVal i D hD u hu) (dagTermVal i D hD w hw)) →
      stepOk D PΓ cur nxt = true →
      nxt.1.length = D.length ∧
      (∀ {u w : ℕ} (hu : u < D.length) (hw : w < D.length),
        nxt.1.getD u 0 = nxt.1.getD w 0 →
        Congruent Γ (dagTermVal i D hD u hu) (dagTermVal i D hD w hw)) := by
    rintro ⟨c, a, b⟩ ⟨c', _⟩ hclen hcinv hst
    dsimp only at hclen hcinv
    simp only [stepOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hst
    obtain ⟨⟨⟨ha, hb⟩, hjust⟩, hcc', hmerge⟩ := hst
    have hc'len : c'.length = D.length := by omega
    have hab : Congruent Γ (dagTermVal i D hD a ha) (dagTermVal i D hD b hb) := by
      rcases hjust with hax | hcong
      · simp only [axiomHit, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hax
        obtain ⟨p, hp, hdir⟩ := hax
        have hmem : (dagTermVal i D hD _ (hPΓ p hp).2.2.1,
            dagTermVal i D hD _ (hPΓ p hp).2.2.2) ∈ Γ :=
          List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
        rcases hdir with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have e₁ : dagTermVal i D hD a ha = dagTermVal i D hD _ (hPΓ p hp).2.2.1 := by
            simp only [dagTermVal, hl]
          have e₂ : dagTermVal i D hD b hb = dagTermVal i D hD _ (hPΓ p hp).2.2.2 := by
            simp only [dagTermVal, hr]
          rw [e₁, e₂]
          exact congruent_mem hmem
        · have e₁ : dagTermVal i D hD b hb = dagTermVal i D hD _ (hPΓ p hp).2.2.1 := by
            simp only [dagTermVal, hl]
          have e₂ : dagTermVal i D hD a ha = dagTermVal i D hD _ (hPΓ p hp).2.2.2 := by
            simp only [dagTermVal, hr]
          rw [e₁, e₂]
          exact congruent_symm (congruent_mem hmem)
      · simp only [congHit, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcong
        obtain ⟨hsym, hchl, hchc⟩ := hcong
        obtain ⟨hsa, haa, hta⟩ := dagTermVal_eq hD ha
        obtain ⟨hsb, hab', htb⟩ := dagTermVal_eq hD hb
        rw [hta, htb]
        have hsym_fin : (⟨D[a].2.1, hsa⟩ : Fin (symbolArities i).length) = ⟨D[b].2.1, hsb⟩ :=
          Fin.ext hsym
        have hch_cong : ∀ r : Fin D[a].2.2.2.length,
            Congruent Γ
              (dagTermVal i D hD (D[a].2.2.2)[r]
                ((hD.2.2 a ha).1 _ (List.getElem_mem r.isLt) |>.trans ha))
              (dagTermVal i D hD ((D[b].2.2.2)[r.val]'(by have := r.isLt; omega))
                ((hD.2.2 b hb).1 _ (List.getElem_mem (by have := r.isLt; omega)) |>.trans hb)) := by
          intro r
          have hrb : r.val < D[b].2.2.2.length := by have := r.isLt; omega
          have hmem : ((D[a].2.2.2)[r], (D[b].2.2.2)[r.val]'hrb) ∈
              D[a].2.2.2.zip D[b].2.2.2 := by
            have := List.getElem_mem (l := D[a].2.2.2.zip D[b].2.2.2) (n := r.val)
              (by simp only [List.length_zip, lt_min_iff, Fin.is_lt, true_and]; exact hrb)
            simpa using this
          have hc_eq := hchc _ hmem
          have hua : (D[a].2.2.2)[r] < D.length :=
            ((hD.2.2 a ha).1 _ (List.getElem_mem r.isLt)).trans ha
          have hvb : (D[b].2.2.2)[r.val]'hrb < D.length :=
            ((hD.2.2 b hb).1 _ (List.getElem_mem hrb)).trans hb
          exact hcinv hua hvb hc_eq
        have hlen_eq : D[a].2.2.2.length = D[b].2.2.2.length := hchl
        have hfunc_cong : ∀ (n m : ℕ) (he : n = m)
            (fa : (lang (symbolArities i)).Functions n) (fb : (lang (symbolArities i)).Functions m)
            (ua : Fin n → (lang (symbolArities i)).Term Empty)
            (ub : Fin m → (lang (symbolArities i)).Term Empty),
            fa.1 = fb.1 → (∀ r : Fin n, Congruent Γ (ua r) (ub ⟨r.val, by have := r.isLt; omega⟩)) →
            Congruent Γ (Term.func fa ua) (Term.func fb ub) := by
          rintro n _ rfl fa fb ua ub hfeq hargs
          have : fa = fb := Subtype.ext hfeq
          subst this
          exact congruent_func fa hargs
        exact hfunc_cong _ _ hlen_eq _ _ _ _ hsym_fin hch_cong
    have hpt : ∀ (k : ℕ) (hk : k < D.length),
        c'.getD k 0 = if c.getD k 0 = c.getD b 0 then c.getD a 0 else c.getD k 0 := by
      intro k hk
      have hmem : (c[k]'(by omega), c'[k]'(by omega)) ∈ c.zip c' := by
        have := List.getElem_mem (l := c.zip c') (n := k) (by simp [hclen, hc'len, hk])
        simpa using this
      have hm := hmerge _ hmem
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      by_cases heq : c[k]'(by omega) = c.getD b 0
      · simp only [heq, ↓reduceIte, decide_eq_true_eq] at hm ⊢; exact hm
      · simp only [heq, ↓reduceIte, decide_eq_true_eq] at hm ⊢; exact hm
    refine ⟨hc'len, fun {u w} hu hw heq => ?_⟩
    rw [hpt u hu, hpt w hw] at heq
    by_cases hub : c.getD u 0 = c.getD b 0 <;>
      by_cases hwb : c.getD w 0 = c.getD b 0
    · exact hcinv hu hw (hub.trans hwb.symm)
    · simp only [hub, hwb, ↓reduceIte] at heq
      exact congruent_trans (hcinv hu hb hub)
        (congruent_trans (congruent_symm hab) (hcinv ha hw heq))
    · simp only [hub, hwb, ↓reduceIte] at heq
      exact congruent_trans (hcinv hu ha heq)
        (congruent_trans hab (hcinv hb hw hwb.symm))
    · simp only [hub, hwb, ↓reduceIte] at heq
      exact hcinv hu hw heq
  simp only [checkCongruence, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hflen, hfdec⟩, hsteps⟩ := hc
  have hfirst_inv : ∀ {u w : ℕ} (hu : u < D.length) (hw : w < D.length),
      (steps.headD (cFinal, (0, 0))).1.getD u 0 = (steps.headD (cFinal, (0, 0))).1.getD w 0 →
      Congruent Γ (dagTermVal i D hD u hu) (dagTermVal i D hD w hw) := by
    intro u w hu hw heq
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
    have := strictDec_nodup hfdec (by omega) (by omega) heq
    subst this
    exact congruent_refl Γ _
  cases steps with
  | nil => exact ⟨hflen, hfirst_inv⟩
  | cons s rest =>
    simp only [List.headD_cons] at hflen hfirst_inv
    simp only [List.all_eq_true] at hsteps
    clear hfdec
    induction rest generalizing s with
    | nil =>
      exact hstep_pres s (cFinal, (0, 0)) hflen hfirst_inv (hsteps (s, (cFinal, (0, 0))) (by simp))
    | cons s' rest ih =>
      have h1 := hstep_pres s s' hflen hfirst_inv (hsteps (s, s') (by simp))
      exact ih s' h1.1 h1.2 (fun p hp => hsteps p (List.mem_cons_of_mem _ hp))

private theorem patternParse_sound {i : Inst} {D : List DagNode} (hD : DagValid i D)
    {Γ : List ((lang (symbolArities i)).Term Empty × (lang (symbolArities i)).Term Empty)}
    {cFinal : List ℕ}
    (hcSound : ∀ {u w : ℕ} (hu : u < D.length) (hw : w < D.length),
      cFinal.getD u 0 = cFinal.getD w 0 →
      Congruent Γ (dagTermVal i D hD u hu) (dagTermVal i D hD w hw))
    {Ptgt : List ParseEntry} (hPtgt : (Ptgt.headD (0, 0, [], 0)).2.2.2 < D.length)
    {pat : List Tok} {Q : List ParseEntry}
    (h : checkPattern D i.2.2.2.1 cFinal Ptgt pat Q = true) :
    ∃ (x : (lang (symbolArities i)).Term (Fin i.2.2.2.1))
      (I : Fin i.2.2.2.1 → (lang (symbolArities i)).Term Empty),
      tokens Fin.val x = pat ∧
      Congruent Γ (x.subst I) (dagTermVal i D hD (Ptgt.headD (0, 0, [], 0)).2.2.2 hPtgt) := by
  classical
  simp only [checkPattern, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hidx, hlen, hall⟩, hvar⟩, hroot⟩ := h
  obtain ⟨hQm, hpos, hpos_eq⟩ := isIndexed_iff.mp hidx
  have hentry : ∀ (p : ℕ) (hp : p < Q.length),
      patEntryOk D i.2.2.2.1 cFinal Q (pat[p]'(by omega)) Q[p] = true := by
    intro p hp
    have hmem : (pat[p]'(by omega), Q[p]) ∈ pat.zip Q := by
      have := List.getElem_mem (l := pat.zip Q) (n := p) (by simp [hlen, hp])
      simpa using this
    exact hall _ hmem
  have hslice : ∀ (p : ℕ) (hp : p < Q.length), sliceOk Q Q[p] = true := by
    intro p hp
    have := hentry p hp
    simp only [patEntryOk, Bool.and_eq_true] at this
    exact this.1.1
  have hnode_lt : ∀ (p : ℕ) (hp : p < Q.length), Q[p].2.2.2 < D.length := by
    intro p hp
    have := hentry p hp
    simp only [patEntryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.2
  have hvar_eq : ∀ {p₁ p₂ : ℕ} (h₁ : p₁ < Q.length) (h₂ : p₂ < Q.length),
      (pat[p₁]'(by omega)).1 = 0 → (pat[p₂]'(by omega)).1 = 0 →
      (pat[p₁]'(by omega)).2 = (pat[p₂]'(by omega)).2 →
      Q[p₁].2.2.2 = Q[p₂].2.2.2 := by
    intro p₁ p₂ h₁ h₂ ht₁ ht₂ hw
    simp only [varConsistent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvar
    have hm₁ : (pat[p₁]'(by omega), Q[p₁]) ∈ pat.zip Q := by
      have := List.getElem_mem (l := pat.zip Q) (n := p₁) (by simp [hlen, h₁])
      simpa using this
    have hm₂ : (pat[p₂]'(by omega), Q[p₂]) ∈ pat.zip Q := by
      have := List.getElem_mem (l := pat.zip Q) (n := p₂) (by simp [hlen, h₂])
      simpa using this
    have hr := hvar.2 _ hm₁
    simp only [ht₁, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hr
    have hr₂ := hr.2 _ hm₂
    simpa [ht₂, hw.symm, eq_comm] using hr₂
  let I : Fin i.2.2.2.1 → (lang (symbolArities i)).Term Empty := fun w =>
    if hex : ∃ p : Fin Q.length, (pat[p.val]'(by omega)).1 = 0 ∧
        (pat[p.val]'(by omega)).2 = w.val then
      dagTermVal i D hD Q[hex.choose.val].2.2.2 (hnode_lt hex.choose.val hex.choose.isLt)
    else
      dagTermVal i D hD 0 hD.1
  have hI_at : ∀ {p : ℕ} (hp : p < Q.length) (ht : (pat[p]'(by omega)).1 = 0)
      (hw : (pat[p]'(by omega)).2 < i.2.2.2.1),
      I ⟨(pat[p]'(by omega)).2, hw⟩ = dagTermVal i D hD Q[p].2.2.2 (hnode_lt p hp) := by
    intro p hp ht hw
    have hex : ∃ q : Fin Q.length, (pat[q.val]'(by omega)).1 = 0 ∧
        (pat[q.val]'(by omega)).2 = (pat[p]'(by omega)).2 := ⟨⟨p, hp⟩, ht, rfl⟩
    simp only [I, dite_eq_left hex]
    have hq := hex.choose_spec
    have heq := hvar_eq hex.choose.isLt hp hq.1 ht hq.2
    simp only [dagTermVal, heq]
  have hmain : ∀ (d p : ℕ) (hp : p < Q.length), Q.length - p = d →
      ∃ t : (lang (symbolArities i)).Term (Fin i.2.2.2.1),
        tokens Fin.val t = (pat.drop p).take (Q[p].2.1 - p) ∧
        Congruent Γ (t.subst I) (dagTermVal i D hD Q[p].2.2.2 (hnode_lt p hp)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hp hd
      have he := hentry p hp
      have hsp := slice_props hp ⟨hQm, hpos_eq⟩ hslice
      have hnode_p : Q[p].2.2.2 < D.length := hnode_lt p hp
      have hpos_p : Q[p].1 = p := hpos_eq p hp
      set endPos := Q[p].2.1
      set ch := Q[p].2.2.1
      set node := Q[p].2.2.2
      obtain ⟨hlt, hle, hnil, hcons⟩ := hsp
      have hqp_eq : Q[p] = (p, endPos, ch, node) := by
        rcases h : Q[p] with ⟨a, b, c, d⟩
        simp only [endPos, ch, node, h]
        have ha : a = p := by simpa [h] using hpos_p
        rw [ha]
      rw [hqp_eq] at he
      simp only [patEntryOk, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨-, hbody⟩ := he
      split_ifs at hbody with hvar0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨hwlt, hche⟩ := hbody
        have hend : endPos = p + 1 := hnil (List.isEmpty_iff.mp hche)
        refine ⟨Term.var ⟨(pat[p]'(by omega)).2, hwlt⟩, ?_, ?_⟩
        · rw [tokens_var, show endPos = p + 1 from hend, Nat.add_sub_cancel_left,
            List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
          congr 1
          exact Prod.ext hvar0.symm rfl
        · simp only [Term.subst]
          rw [hI_at hp hvar0 hwlt]
          exact congruent_refl Γ _
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hbody
        obtain ⟨⟨htok1, htok2⟩, hchlen, hchzip⟩ := hbody
        rw [List.getD_eq_getElem _ _ hnode_p] at htok2 hchlen hchzip
        obtain ⟨hs, ha, hterm⟩ := dagTermVal_eq hD hnode_p
        have hch_lt : ∀ r : Fin D[node].2.2.2.length,
            ch[r.val]'(by have := r.isLt; omega) < Q.length := by
          intro r
          have hmem : (ch[r.val]'(by have := r.isLt; omega), (D[node].2.2.2)[r]) ∈
              ch.zip D[node].2.2.2 := by
            have := List.getElem_mem (l := ch.zip D[node].2.2.2) (n := r.val) (by simp [hchlen])
            simpa using this
          exact (hchzip _ hmem).1
        have hch_gt : ∀ r : Fin D[node].2.2.2.length, p < ch[r.val]'(by have := r.isLt; omega) := by
          intro r
          have hne : Q[p].2.2.1 ≠ [] := by
            change ch ≠ []; intro he; simp [he] at hchlen; have := r.isLt; omega
          have hrl : r.val < Q[p].2.2.1.length := by change r.val < ch.length; have := r.isLt; omega
          exact ((hcons hne).2.1 _ (List.getElem_mem hrl)).1
        choose ts hts_tok hts_cong using fun r : Fin D[node].2.2.2.length =>
          ih (Q.length - ch[r.val]'(by have := r.isLt; omega)) (by have := hch_gt r; omega)
            (ch[r.val]'(by have := r.isLt; omega)) (hch_lt r) rfl
        refine ⟨Term.func (mkFunc ⟨D[node].2.1, hs⟩ ha) ts, ?_, ?_⟩
        · rw [tokens_func]
          have hhead : (pat.drop p).take (endPos - p) =
              pat[p]'(by omega) :: (pat.drop (p + 1)).take (endPos - (p + 1)) := by
            have h1 : endPos - p = (endPos - (p + 1)) + 1 := by omega
            rw [h1, List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
          change _ = (pat.drop p).take (endPos - p)
          rw [hhead]
          have htok_eq : ((1, D[node].2.1) : Tok) = pat[p]'(by omega) :=
            Prod.ext htok1.symm htok2.symm
          congr 1
          cases hch_cases : ch with
          | nil =>
            have hdl : D[node].2.2.2.length = 0 := by simp [hch_cases] at hchlen; omega
            have hend : endPos = p + 1 := hnil hch_cases
            simp [hdl, hend]
          | cons c₀ cs =>
            have hch_ne : Q[p].2.2.1 ≠ [] := by change ch ≠ []; simp [hch_cases]
            obtain ⟨hstart, hbounds, hstep, hlast⟩ := hcons hch_ne
            have hlen_eq : D[node].2.2.2.length = ch.length := hchlen.symm
            have hflat :
                (List.finRange D[node].2.2.2.length).flatMap (fun r => tokens Fin.val (ts r)) =
                (List.finRange ch.length).flatMap (fun r : Fin ch.length =>
                  (pat.drop ch[r]).take ((Q.getD ch[r] (0, 0, [], 0)).2.1 - ch[r])) := by
              have hstep_f : ∀ r : Fin D[node].2.2.2.length,
                  tokens Fin.val (ts r) =
                  (pat.drop (ch[r.val]'(by omega))).take
                    ((Q.getD (ch[r.val]'(by omega)) (0, 0, [], 0)).2.1 - ch[r.val]'(by omega)) := by
                intro r
                have hc_lt := hch_lt r
                rw [List.getD_eq_getElem _ _ hc_lt]
                exact hts_tok r
              have : ∀ (n m : ℕ) (he : n = m) (g₁ : Fin n → List Tok) (g₂ : Fin m → List Tok),
                  (∀ r : Fin n, g₁ r = g₂ ⟨r.val, he ▸ r.isLt⟩) →
                  (List.finRange n).flatMap g₁ = (List.finRange m).flatMap g₂ := by
                rintro n _ rfl g₁ g₂ hg
                exact List.flatMap_congr fun r _ => hg r
              exact this _ _ hlen_eq _ _ hstep_f
            rw [hflat]
            refine slice_flatMap_eq pat ch (p + 1) endPos
              (fun c => (Q.getD c (0, 0, [], 0)).2.1) _
              (by simp [hch_cases]) hstart hstep hlast ?_ (fun _ => rfl)
            intro r hr
            have hc_lt : ch[r] < Q.length := (hbounds _ (List.getElem_mem hr)).2
            rw [List.getD_eq_getElem _ _ hc_lt]
            exact (slice_props hc_lt ⟨hQm, hpos_eq⟩ hslice).1.le
        · simp only [Term.subst]
          change Congruent Γ _ (dagTermVal i D hD node hnode_p)
          rw [hterm]
          refine congruent_func _ fun r => ?_
          have h1 := hts_cong r
          have hmem : (ch[r.val]'(by omega), (D[node].2.2.2)[r]) ∈ ch.zip D[node].2.2.2 := by
            have := List.getElem_mem (l := ch.zip D[node].2.2.2) (n := r.val) (by simp [hchlen])
            simpa using this
          have h2 := (hchzip _ hmem).2
          have hcr := hch_lt r
          have hqn := hnode_lt (ch[r.val]'(by omega)) hcr
          have hdn : (D[node].2.2.2)[r] < D.length :=
            ((hD.2.2 node hnode_p).1 _ (List.getElem_mem r.isLt)).trans hnode_p
          rw [List.getD_eq_getElem _ _ hcr] at h2
          exact congruent_trans h1 (hcSound hqn hdn h2)
  obtain ⟨x, hx_tok, hx_cong⟩ := hmain Q.length 0 hpos (by simp)
  have hhd : Q.headD (0, 0, [], 0) = Q[0] := by
    cases Q with
    | nil => simp at hpos
    | cons _ _ => rfl
  have he0 : Q[0].2.1 = Q.length := by rw [← hhd, ← hQm]
  rw [he0, Nat.sub_zero, List.drop_zero, ← hlen, List.take_length] at hx_tok
  have hq0 : Q[0].2.2.2 < D.length := hnode_lt 0 hpos
  rw [hhd] at hroot
  exact ⟨x, I, hx_tok, congruent_trans hx_cong (hcSound hq0 hPtgt hroot)⟩

public theorem check_sound {i : Inst} {cert : Cert} (h : check i cert = true) :
    WellFormed i ∧ UnificationForFinitelyPresentedAlgebrasFeasible i := by
  obtain ⟨g, ops, rawΓ, v, rawX, rawY⟩ := i
  obtain ⟨⟨dagSize, D⟩, PΓ, Ptgt, Qpat, steps, cFinal⟩ := cert
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hdir, hdag⟩, hΓlen, hΓall⟩, htgt⟩, hcong⟩, hpat⟩ := h
  have hD := dagValid_of_checkDag (i := (g, ops, rawΓ, v, rawX, rawY)) hdag
  have hPΓ_info : ∀ p ∈ PΓ, 0 < p.1.length ∧ 0 < p.2.length ∧
      (p.1.headD (0, 0, [], 0)).2.2.2 < D.length ∧
      (p.2.headD (0, 0, [], 0)).2.2.2 < D.length := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hmem : (rawΓ[k]'(by omega), PΓ[k]) ∈ rawΓ.zip PΓ := by
      have := List.getElem_mem (l := rawΓ.zip PΓ) (n := k) (by simp [hΓlen, hk])
      simpa using this
    obtain ⟨hl, hr⟩ := hΓall _ hmem
    obtain ⟨h1, h2, _⟩ := groundParse_sound hD hl
    obtain ⟨h3, h4, _⟩ := groundParse_sound hD hr
    exact ⟨h1, h3, h2, h4⟩
  let Γ : List ((lang (symbolArities (g, ops, rawΓ, v, rawX, rawY))).Term Empty ×
      (lang (symbolArities (g, ops, rawΓ, v, rawX, rawY))).Term Empty) :=
    PΓ.attach.map fun ⟨p, hp⟩ =>
      (dagTermVal _ D hD _ (hPΓ_info p hp).2.2.1, dagTermVal _ D hD _ (hPΓ_info p hp).2.2.2)
  have hΓ_def : DefiningRelations (g, ops, rawΓ, v, rawX, rawY) Γ := by
    unfold DefiningRelations
    apply List.ext_getElem
    · simp [Γ, hΓlen]
    · intro k h₁ h₂
      simp only [Γ, List.getElem_map, List.getElem_attach]
      have hk : k < PΓ.length := by
        simp only [Γ, List.length_map, List.length_attach] at h₁
        exact h₁
      have hmem : (rawΓ[k]'(by omega), PΓ[k]) ∈ rawΓ.zip PΓ := by
        have := List.getElem_mem (l := rawΓ.zip PΓ) (n := k) (by simp [hΓlen, hk])
        simpa using this
      obtain ⟨hl, hr⟩ := hΓall _ hmem
      obtain ⟨_, hn₁, ht₁⟩ := groundParse_sound hD hl
      obtain ⟨_, hn₂, ht₂⟩ := groundParse_sound hD hr
      exact Prod.ext ht₁ ht₂
  obtain ⟨_, hcSound⟩ := congruence_sound hD hPΓ_info hcong
  obtain ⟨_, hPtgt_n, htgt_tok⟩ := groundParse_sound hD htgt
  obtain ⟨x, I, hx_tok, hx_cong⟩ := patternParse_sound hD hcSound hPtgt_n hpat
  let y₀ := dagTermVal (g, ops, rawΓ, v, rawX, rawY) D hD _ hPtgt_n
  let y : (lang (symbolArities (g, ops, rawΓ, v, rawX, rawY))).Term (Fin v) :=
    y₀.relabel Empty.elim
  have hy_tok : tokens Fin.val y = if hasVar rawX then rawY else rawX := by
    rw [relabel_tokens, htgt_tok]
  have hy_sub : y.subst I = y₀ := relabel_subst y₀ I
  cases hx : hasVar rawX <;> cases hy : hasVar rawY <;> simp only [hx, hy] at hdir
  · simp at hdir
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hx_tok hy_tok
    have hwf_dir : HasVariable rawX ∧ ¬ HasVariable rawY ∨ HasVariable rawY ∧ ¬ HasVariable rawX :=
      Or.inr ⟨(hasVar_eq_true_iff _).mp hy, by rw [← hasVar_eq_true_iff]; simp [hx]⟩
    refine ⟨⟨⟨⟨Γ, hΓ_def⟩, ⟨y, hy_tok⟩, ⟨x, hx_tok⟩⟩, hwf_dir⟩,
      Γ, hΓ_def, y, x, hy_tok, hx_tok, I, ?_⟩
    rw [hy_sub]
    exact congruent_symm hx_cong
  · simp only [hx, ↓reduceIte] at hx_tok hy_tok
    have hwf_dir : HasVariable rawX ∧ ¬ HasVariable rawY ∨ HasVariable rawY ∧ ¬ HasVariable rawX :=
      Or.inl ⟨(hasVar_eq_true_iff _).mp hx, by rw [← hasVar_eq_true_iff]; simp [hy]⟩
    refine ⟨⟨⟨⟨Γ, hΓ_def⟩, ⟨x, hx_tok⟩, ⟨y, hy_tok⟩⟩, hwf_dir⟩,
      Γ, hΓ_def, x, y, hx_tok, hy_tok, I, ?_⟩
    rw [hy_sub]
    exact hx_cong
  · simp at hdir

-- Completeness

open Classical in
private noncomputable def addTermAux {ar : List ℕ} (t : (lang ar).Term Empty) :
    List ((lang ar).Term Empty) → List ((lang ar).Term Empty) :=
  match t with
  | .var e => fun _ => Empty.elim e
  | .func f ts => fun acc =>
    let acc' := (List.finRange _).foldl (fun a r => addTermAux (ts r) a) acc
    if .func f ts ∈ acc' then acc' else acc' ++ [.func f ts]

-- A subterm pool is ordered when it has no duplicates and every node's children appear earlier.
private def PoolOrdered {ar : List ℕ} (S : List ((lang ar).Term Empty)) : Prop :=
  S.Nodup ∧
    ∀ (k : ℕ) (hk : k < S.length) {l : ℕ} (f : (lang ar).Functions l)
      (u : Fin l → (lang ar).Term Empty),
      S[k] = Term.func f u → ∀ r, ∃ j < k, ∃ hj : j < S.length, S[j]'hj = u r

private theorem addTermAux_props {ar : List ℕ} (t : (lang ar).Term Empty) :
    ∀ acc : List ((lang ar).Term Empty),
      PoolOrdered acc →
      (∃ rest, addTermAux t acc = acc ++ rest) ∧
      t ∈ addTermAux t acc ∧
      PoolOrdered (addTermAux t acc) ∧
      (addTermAux t acc).length ≤ acc.length + (tokens Empty.elim t).length ∧
      (∀ u ∈ addTermAux t acc, u ∈ acc ∨
        (tokens Empty.elim u).length ≤ (tokens Empty.elim t).length ∧
        ∀ (l : ℕ) (f : (lang ar).Functions l) (v : Fin l → (lang ar).Term Empty),
          u = Term.func f v → (1, f.1.val) ∈ tokens Empty.elim t) := by
  classical
  induction t with
  | var e => exact Empty.elim e
  | @func l f ts ih =>
    intro acc hord
    have hfold : ∀ (rs : List (Fin l)) (a : List ((lang ar).Term Empty)),
        PoolOrdered a →
        (∃ rest, rs.foldl (fun b r => addTermAux (ts r) b) a = a ++ rest) ∧
        (∀ r ∈ rs, ts r ∈ rs.foldl (fun b r => addTermAux (ts r) b) a) ∧
        PoolOrdered (rs.foldl (fun b r => addTermAux (ts r) b) a) ∧
        (rs.foldl (fun b r => addTermAux (ts r) b) a).length ≤
          a.length + (rs.flatMap fun r => tokens Empty.elim (ts r)).length ∧
        (∀ u ∈ rs.foldl (fun b r => addTermAux (ts r) b) a, u ∈ a ∨
          (tokens Empty.elim u).length ≤ (rs.flatMap fun r => tokens Empty.elim (ts r)).length ∧
          ∀ (l' : ℕ) (f' : (lang ar).Functions l') (v' : Fin l' → (lang ar).Term Empty),
            u = Term.func f' v' →
            (1, f'.1.val) ∈ rs.flatMap fun r => tokens Empty.elim (ts r)) := by
      intro rs
      induction rs with
      | nil => intro a ha; exact ⟨⟨[], by simp⟩, by simp, ha, by simp, fun _ hu => Or.inl hu⟩
      | cons r rs ihrs =>
        intro a ha
        simp only [List.foldl_cons, List.flatMap_cons, List.length_append]
        obtain ⟨⟨rest₁, hpre₁⟩, hmem₁, hord₁, hlen₁, htok₁⟩ := ih r a ha
        obtain ⟨⟨rest₂, hpre₂⟩, hmem₂, hord₂, hlen₂, htok₂⟩ := ihrs _ hord₁
        refine ⟨⟨rest₁ ++ rest₂, by rw [hpre₂, hpre₁, List.append_assoc]⟩, ?_, hord₂, by omega, ?_⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | htail
          · rw [hpre₂]; exact List.mem_append_left _ hmem₁
          · exact hmem₂ r' htail
        · intro u hu
          rcases htok₂ u hu with hu₁ | ⟨hul₂, hu₂⟩
          · rcases htok₁ u hu₁ with hu₀ | ⟨hul₁, htf⟩
            · exact Or.inl hu₀
            · exact Or.inr ⟨by omega, fun l' f' v' heq => List.mem_append_left _ (htf l' f' v' heq)⟩
          · exact Or.inr ⟨by omega, fun l' f' v' heq => List.mem_append_right _ (hu₂ l' f' v' heq)⟩
    obtain ⟨⟨rest, hpre⟩, hmem_ch, hord', hlen', htok'⟩ := hfold (List.finRange l) acc hord
    set acc' := (List.finRange l).foldl (fun b r => addTermAux (ts r) b) acc
    have htok : (tokens Empty.elim (Term.func f ts)).length =
        1 + ((List.finRange l).flatMap fun r => tokens Empty.elim (ts r)).length := by
      rw [tokens_func, List.length_cons]
      omega
    have htok_lift : ∀ u ∈ acc', u ∈ acc ∨
        (tokens Empty.elim u).length ≤ (tokens Empty.elim (Term.func f ts)).length ∧
        ∀ (l' : ℕ) (f' : (lang ar).Functions l') (v' : Fin l' → (lang ar).Term Empty),
          u = Term.func f' v' →
          (1, f'.1.val) ∈ tokens Empty.elim (Term.func f ts) := by
      intro u hu
      rcases htok' u hu with hu₀ | ⟨hul, htf⟩
      · exact Or.inl hu₀
      · refine Or.inr ⟨by omega, fun l' f' v' heq => ?_⟩
        rw [tokens_func]
        exact List.mem_cons_of_mem _ (htf l' f' v' heq)
    have hdef : addTermAux (Term.func f ts) acc =
        if Term.func f ts ∈ acc' then acc' else acc' ++ [Term.func f ts] := rfl
    rw [hdef]
    split_ifs with hmem
    · exact ⟨⟨rest, hpre⟩, hmem, hord', by omega, htok_lift⟩
    · refine ⟨⟨rest ++ [Term.func f ts], by rw [hpre, List.append_assoc]⟩, by simp, ?_, ?_, ?_⟩
      · refine ⟨List.nodup_append.mpr ⟨hord'.1, List.nodup_singleton _, fun x hx y hy => ?_⟩, ?_⟩
        · simp only [List.mem_singleton] at hy
          subst hy
          exact fun hxy => hmem (hxy ▸ hx)
        · intro k hk l' f' u' hget r
          by_cases hlt : k < acc'.length
          · rw [List.getElem_append_left hlt] at hget
            obtain ⟨j, hj, hjl, hju⟩ := hord'.2 k hlt f' u' hget r
            exact ⟨j, hj, by simp; omega, by rw [List.getElem_append_left hjl]; exact hju⟩
          · have hkeq : k = acc'.length := by simp at hk; omega
            rw [List.getElem_append_right (by omega)] at hget
            simp only [hkeq, Nat.sub_self, List.getElem_singleton] at hget
            cases hget
            have hmem_r : ts r ∈ acc' := hmem_ch r (List.mem_finRange r)
            obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hmem_r
            exact ⟨j, by omega, by simp; omega, by rw [List.getElem_append_left hj]; exact hju⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro u hu
        rcases List.mem_append.mp hu with hu' | hu'
        · exact htok_lift u hu'
        · simp only [List.mem_singleton] at hu'
          subst hu'
          refine Or.inr ⟨le_rfl, fun l' f' v' heq => ?_⟩
          cases heq
          rw [tokens_func]
          exact List.mem_cons_self

private theorem addTermList_props {ar : List ℕ} (ts : List ((lang ar).Term Empty)) :
    ∃ S : List ((lang ar).Term Empty),
      PoolOrdered S ∧ (∀ t ∈ ts, t ∈ S) ∧
      S.length ≤ (ts.map fun t => (tokens Empty.elim t).length).sum ∧
      (∀ u ∈ S, ∃ t ∈ ts, (tokens Empty.elim u).length ≤ (tokens Empty.elim t).length ∧
        ∀ (l : ℕ) (f : (lang ar).Functions l) (v : Fin l → (lang ar).Term Empty),
          u = Term.func f v → (1, f.1.val) ∈ tokens Empty.elim t) := by
  induction ts with
  | nil => exact ⟨[], ⟨List.nodup_nil, fun k hk => by simp at hk⟩, by simp, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨S, hord, hmem, hlen, htok⟩ := ih
    obtain ⟨⟨rest, hpre⟩, hmt, hord', hlen', htok'⟩ := addTermAux_props t S hord
    refine ⟨addTermAux t S, hord', ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hmt
      · rw [hpre]; exact List.mem_append_left _ (hmem u hu')
    · simp only [List.map_cons, List.sum_cons]
      omega
    · intro u hu
      rcases htok' u hu with huS | ⟨hul, hut⟩
      · obtain ⟨t', ht', hul', hmem'⟩ := htok u huS
        exact ⟨t', List.mem_cons_of_mem _ ht', hul', hmem'⟩
      · exact ⟨t, List.mem_cons_self, hul, hut⟩

private theorem poolSubterm_of_ordered {ar : List ℕ} {S : List ((lang ar).Term Empty)}
    (h : PoolOrdered S) : PoolSubterm S := by
  intro a l f u ha r
  obtain ⟨j, _, hjl, hju⟩ := h.2 a.val a.isLt f u ha r
  exact ⟨⟨j, hjl⟩, hju⟩

private theorem dagNode_of_term {i : Inst} {S : List ((lang (symbolArities i)).Term Empty)}
    (hord : PoolOrdered S) (k : ℕ) (hk : k < S.length) :
    ∃ (sym opIdx : ℕ) (ch : List ℕ),
      dagNodeOk i.1 i.2.1 (k, sym, opIdx, ch) = true ∧
      opIdx ≤ i.2.1.length ∧
      (∀ c ∈ ch, c < k) ∧
      ch.length ≤ (tokens Empty.elim S[k]).length ∧
      (∃ (l : ℕ) (f : (lang (symbolArities i)).Functions l)
        (u : Fin l → (lang (symbolArities i)).Term Empty) (hcl : ch.length = l),
        S[k] = Term.func f u ∧ sym = f.1.val ∧
        ∀ r : Fin l, ∃ hc : ch[r.val]'(by rw [hcl]; exact r.isLt) < S.length,
          S[ch[r.val]'(by rw [hcl]; exact r.isLt)]'hc = u r) := by
  classical
  have hterm_func : ∀ t : (lang (symbolArities i)).Term Empty,
      ∃ (l : ℕ) (f : (lang (symbolArities i)).Functions l)
        (u : Fin l → (lang (symbolArities i)).Term Empty), t = Term.func f u := by
    intro t
    cases t with
    | var e => exact Empty.elim e
    | func f u => exact ⟨_, f, u, rfl⟩
  obtain ⟨l, f, u, hSk⟩ := hterm_func S[k]
  choose j hj hjl hju using fun r => hord.2 k hk f u hSk r
  let ch := (List.finRange l).map j
  have hch_len : ch.length = l := by simp [ch]
  have hch_lt : ∀ c ∈ ch, c < k := by
    intro c hc
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hc
    exact hj r
  have hch_tok : ch.length ≤ (tokens Empty.elim S[k]).length := by
    rw [hSk, hch_len, tokens_func, List.length_cons, List.length_flatMap]
    have : ∀ (rs : List (Fin l)),
        rs.length ≤ (rs.map fun r => (tokens Empty.elim (u r)).length).sum := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rs ihrs =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := tokens_pos Empty.elim (u r)
        omega
    have := this (List.finRange l)
    simp only [List.length_finRange] at this
    omega
  have hch_get : ∀ r : Fin l, ∃ hc : ch[r.val]'(by rw [hch_len]; exact r.isLt) < S.length,
      S[ch[r.val]'(by rw [hch_len]; exact r.isLt)]'hc = u r := by
    intro r
    have heq : ch[r.val]'(by rw [hch_len]; exact r.isLt) = j r := by simp [ch]
    exact ⟨by rw [heq]; exact hjl r, by simpa [heq] using hju r⟩
  have hsym_lt : f.1.val < i.1 + i.2.1.length := by
    rw [← symbolArities_length]; exact f.1.isLt
  by_cases hfg : f.1.val < i.1
  · have har : l = 0 := by
      obtain ⟨hs, ha⟩ := symbolArities_lt (i := i) hfg
      rw [← f.2]; exact ha
    refine ⟨f.1.val, 0, ch, ?_, Nat.zero_le _, hch_lt, hch_tok, l, f, u, hch_len, hSk, rfl, hch_get⟩
    simp only [dagNodeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      hfg, ↓reduceIte, List.isEmpty_iff]
    exact ⟨hch_lt, List.eq_nil_of_length_eq_zero (by omega)⟩
  · let opIdx := f.1.val - i.1
    have hop : opIdx < i.2.1.length := by omega
    have hadd : i.1 + opIdx = f.1.val := by omega
    have har : i.2.1[opIdx] = l := by
      obtain ⟨hs, ha⟩ := symbolArities_ge (i := i) hop hadd
      rw [← f.2]; exact ha.symm
    refine ⟨f.1.val, opIdx, ch, ?_, hop.le, hch_lt, hch_tok, l, f, u, hch_len, hSk, rfl, hch_get⟩
    simp only [dagNodeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      hfg, ↓reduceIte]
    exact ⟨hch_lt, ⟨hop, hadd⟩, by rw [List.getD_eq_getElem _ _ hop, har, hch_len]⟩

-- One merge on a class table `c`.
private def mergeTable (c : List ℕ) (a b : ℕ) : List ℕ :=
  c.map fun x => if x = c.getD b 0 then c.getD a 0 else x

private theorem mergeTable_card_lt {c : List ℕ} {a b : ℕ}
    (ha : a < c.length) (hb : b < c.length) (hne : c[a] ≠ c[b]) :
    (mergeTable c a b).toFinset.card < c.toFinset.card := by
  have hsub : (mergeTable c a b).toFinset ⊂ c.toFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_toFinset, mergeTable, List.mem_map] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      split_ifs
      · rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
      · exact hy
    · intro heq
      have hcb : c[b] ∈ (mergeTable c a b).toFinset := by
        rw [heq]; exact List.mem_toFinset.mpr (List.getElem_mem hb)
      simp only [List.mem_toFinset, mergeTable, List.mem_map] at hcb
      obtain ⟨y, _, hy⟩ := hcb
      rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hy
      split_ifs at hy with hyeq
      · exact hne hy
      · exact hyeq hy
  exact Finset.card_lt_card hsub

private theorem mergeTable_card_lt_getD {c : List ℕ} {a b : ℕ}
    (ha : a < c.length) (hb : b < c.length) (hne : c.getD a 0 ≠ c.getD b 0) :
    (mergeTable c a b).toFinset.card < c.toFinset.card := by
  apply mergeTable_card_lt ha hb
  intro heq
  apply hne
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  exact heq

open Classical in
-- Build a short congruence-closure merge sequence from an initial class table `c`.
private noncomputable def buildSteps (D : List DagNode)
    (PΓ : List (List ParseEntry × List ParseEntry)) (c : List ℕ) :
    List MergeStep × List ℕ :=
  if h : ∃ p : Fin D.length × Fin D.length,
      c.getD p.1.val 0 ≠ c.getD p.2.val 0 ∧
      (axiomHit PΓ (p.1.val, p.2.val) = true ∨ congHit D c p.1.val p.2.val = true) ∧
      p.1.val < c.length ∧ p.2.val < c.length then
    let p := h.choose
    let c' := mergeTable c p.1.val p.2.val
    let res := buildSteps D PΓ c'
    ((c, (p.1.val, p.2.val)) :: res.1, res.2)
  else
    ([], c)
termination_by c.toFinset.card
decreasing_by
  obtain ⟨hne, _, ha, hb⟩ := h.choose_spec
  exact mergeTable_card_lt_getD ha hb hne

private theorem buildSteps_props (D : List DagNode)
    (PΓ : List (List ParseEntry × List ParseEntry)) :
    ∀ (c : List ℕ), c.length = D.length → (∀ x ∈ c, x ≤ D.length) →
      let res := buildSteps D PΓ c
      res.1.length ≤ c.toFinset.card ∧
      res.2.length = D.length ∧
      (∀ x ∈ res.2, x ≤ D.length) ∧
      (∀ st ∈ res.1, st.1.length = D.length ∧ (∀ x ∈ st.1, x ≤ D.length) ∧
        st.2.1 < D.length ∧ st.2.2 < D.length) ∧
      (res.1.headD (res.2, (0, 0))).1 = c ∧
      (match res.1 with
      | [] => true
      | s :: rest => ((s :: rest).zip (rest ++ [(res.2, (0, 0))])).all fun p =>
          stepOk D PΓ p.1 p.2) = true ∧
      (∀ a b : Fin D.length,
        (axiomHit PΓ (a.val, b.val) = true ∨ congHit D res.2 a.val b.val = true) →
        res.2.getD a.val 0 = res.2.getD b.val 0) := by
  intro c
  induction hcard : c.toFinset.card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro hlen hle
    classical
    by_cases hex : ∃ p : Fin D.length × Fin D.length,
        c.getD p.1.val 0 ≠ c.getD p.2.val 0 ∧
        (axiomHit PΓ (p.1.val, p.2.val) = true ∨ congHit D c p.1.val p.2.val = true) ∧
        p.1.val < c.length ∧ p.2.val < c.length
    · rw [buildSteps, dite_eq_left hex]
      dsimp only
      set p := hex.choose
      obtain ⟨hne, hjust, ha, hb⟩ := hex.choose_spec
      set c' := mergeTable c p.1.val p.2.val
      have hlt : c'.toFinset.card < n := hcard ▸ mergeTable_card_lt_getD ha hb hne
      have hc'len : c'.length = D.length := by simp [c', mergeTable, hlen]
      have hc'le : ∀ x ∈ c', x ≤ D.length := by
        intro x hx
        simp only [c', mergeTable, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        split_ifs
        · rw [List.getD_eq_getElem _ _ ha]; exact hle _ (List.getElem_mem ha)
        · exact hle y hy
      obtain ⟨hslen, hflen, hfle, hsin, hhead, hchain, hterm⟩ := ih _ hlt c' rfl hc'len hc'le
      have hstep : stepOk D PΓ (c, (p.1.val, p.2.val))
          ((buildSteps D PΓ c').1.headD ((buildSteps D PΓ c').2, (0, 0))) = true := by
        rw [stepOk, hhead]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨⟨p.1.isLt, p.2.isLt⟩, hjust⟩, by simp [c', mergeTable], ?_⟩
        intro q hq
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
        have hkl : k < c.length := by
          simp only [List.length_zip, c', mergeTable, List.length_map, min_self] at hk; exact hk
        simp only [List.getElem_zip]
        have hc'k : c'[k]'(by simp [c', mergeTable, hkl]) =
            if c[k]'hkl = c.getD p.2.val 0 then c.getD p.1.val 0 else c[k]'hkl := by
          simp [c', mergeTable]
        rw [hc'k]
        split_ifs <;> simp
      refine ⟨by rw [List.length_cons]; omega, hflen, hfle, ?_, rfl, ?_, hterm⟩
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hst'
        · exact ⟨hlen, hle, p.1.isLt, p.2.isLt⟩
        · exact hsin st hst'
      · cases hres : (buildSteps D PΓ c').1 with
        | nil =>
          simp only [hres, List.headD_nil] at hstep
          simpa using hstep
        | cons s' rest' =>
          simp only [hres, List.headD_cons] at hstep
          simp only [hres] at hchain
          simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
          exact ⟨hstep, hchain⟩
    · rw [buildSteps, dite_eq_right hex]
      refine ⟨Nat.zero_le _, hlen, hle, by simp, rfl, rfl, fun a b hjust => ?_⟩
      by_contra hne
      exact hex ⟨(a, b), hne, hjust, by omega, by omega⟩

private def packChildren {X : Type} (build : ℕ → X → List ParseEntry)
    (off : ℕ) : List X → List ℕ × List ParseEntry × ℕ
  | [] => ([], [], off)
  | u :: us =>
    let sub := build off u
    let (chs, rest, fin) := packChildren build (off + sub.length) us
    (off :: chs, sub ++ rest, fin)

private theorem packChildren_head {X : Type} (build : ℕ → X → List ParseEntry)
    (off : ℕ) (xs : List X) :
    ((packChildren build off xs).1 ++ [(packChildren build off xs).2.2]).headD 0 = off := by
  cases xs <;> rfl

private theorem packChildren_props {X : Type} (build : ℕ → X → List ParseEntry)
    (len : X → ℕ) (nodeFn : X → ℕ) (tokFn : X → List Tok)
    (hlen : ∀ o x, (build o x).length = len x)
    (hpos : ∀ x, 0 < len x)
    (htokLen : ∀ x, (tokFn x).length = len x)
    (hhead : ∀ o x (h0 : 0 < (build o x).length),
      (build o x)[0].2.1 = o + len x ∧ (build o x)[0].2.2.2 = nodeFn x)
    (hidx : ∀ o x k (hk : k < (build o x).length), (build o x)[k].1 = o + k) :
    ∀ (xs : List X) (off : ℕ),
      let res := packChildren build off xs
      res.1.length = xs.length ∧
      res.2.1.length = (xs.map len).sum ∧
      res.2.2 = off + res.2.1.length ∧
      (∀ k (hk : k < res.2.1.length), res.2.1[k].1 = off + k) ∧
      (∀ (Pfull : List ParseEntry),
        (∀ k (hk : k < res.2.1.length),
          off + k < Pfull.length ∧ Pfull.getD (off + k) (0, 0, [], 0) = res.2.1[k]) →
        (∀ p ∈ res.1.zip (res.1.tail ++ [res.2.2]),
          p.1 < Pfull.length ∧ (Pfull.getD p.1 (0, 0, [], 0)).2.1 = p.2) ∧
        (∀ (r : ℕ) (hr : r < xs.length),
          let c := res.1.getD r 0
          c < Pfull.length ∧ (Pfull.getD c (0, 0, [], 0)).2.2.2 = nodeFn xs[r]) ∧
        (∀ (k : ℕ) (hk : k < res.2.1.length),
          ∃ (x : X) (_ : x ∈ xs) (o : ℕ) (m : ℕ) (hm : m < (build o x).length),
            res.2.1[k] = (build o x)[m] ∧
            (∀ j (hj : j < (build o x).length), o + j < Pfull.length ∧
              Pfull.getD (o + j) (0, 0, [], 0) = (build o x)[j]) ∧
            (xs.flatMap tokFn).getD k (0, 0) = (tokFn x).getD m (0, 0))) := by
  intro xs
  induction xs with
  | nil =>
    intro off
    refine ⟨rfl, rfl, by simp [packChildren], fun k hk => by simp [packChildren] at hk,
      fun Pfull _ => ⟨by simp [packChildren], fun r hr => by simp at hr,
        fun k hk => by simp [packChildren] at hk⟩⟩
  | cons u us ih =>
    intro off
    set sub := build off u
    have hsub_len : sub.length = len u := hlen off u
    have hsub_pos : 0 < sub.length := by rw [hsub_len]; exact hpos u
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := ih (off + sub.length)
    set res' := packChildren build (off + sub.length) us
    have hres : packChildren build off (u :: us) = (off :: res'.1, sub ++ res'.2.1, res'.2.2) := rfl
    rw [hres]
    refine ⟨by simp [hr1], by simp [hsub_len, hr2], by simp [hr3]; omega, ?_, ?_⟩
    · intro k hk
      by_cases hlt : k < sub.length
      · rw [List.getElem_append_left hlt]; exact hidx off u k hlt
      · rw [List.getElem_append_right (by omega)]
        have hk' : k - sub.length < res'.2.1.length := by simp at hk; omega
        rw [hr4 (k - sub.length) hk']
        omega
    · intro Pfull hpre
      have hpre_sub : ∀ j (hj : j < sub.length),
          off + j < Pfull.length ∧ Pfull.getD (off + j) (0, 0, [], 0) = sub[j] := by
        intro j hj
        have h1 := hpre j (by simp; omega)
        rw [List.getElem_append_left hj] at h1
        exact h1
      have hpre_rest : ∀ j (hj : j < res'.2.1.length),
          off + sub.length + j < Pfull.length ∧
          Pfull.getD (off + sub.length + j) (0, 0, [], 0) = res'.2.1[j] := by
        intro j hj
        have h1 := hpre (sub.length + j) (by simp; omega)
        simpa only [List.getElem_append_right (Nat.le_add_right sub.length j),
          Nat.add_sub_cancel_left, Nat.add_assoc] using h1
      obtain ⟨hzip', hnode', hmem'⟩ := hr5 Pfull hpre_rest
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        have htail : (off :: res'.1).tail ++ [res'.2.2] = res'.1 ++ [res'.2.2] := rfl
        rw [htail] at hp
        have hhead_next : (res'.1 ++ [res'.2.2]).headD 0 = off + sub.length :=
          packChildren_head build (off + sub.length) us
        cases hrc : res'.1 with
        | nil =>
          simp only [hrc, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
            List.mem_singleton] at hp
          subst hp
          have h0 := hpre_sub 0 hsub_pos
          have hr2_0 : res'.2.1.length = 0 := by
            have : us = [] := List.eq_nil_of_length_eq_zero (by simp [hrc] at hr1; omega)
            subst this; rfl
          refine ⟨by simpa using h0.1, ?_⟩
          have hpeq : Pfull.getD off (0, 0, [], 0) = sub[0]'hsub_pos := by simpa using h0.2
          rw [hpeq, (hhead off u hsub_pos).1, hr3, hr2_0, Nat.add_zero, hsub_len]
        | cons c₁ cs₁ =>
          simp only [hrc, List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hrest_mem
          · have h0 := hpre_sub 0 hsub_pos
            have hc1_eq : c₁ = off + sub.length := by simpa [hrc] using hhead_next
            refine ⟨by simpa using h0.1, ?_⟩
            have hpeq : Pfull.getD off (0, 0, [], 0) = sub[0]'hsub_pos := by simpa using h0.2
            rw [hpeq, (hhead off u hsub_pos).1, hc1_eq, hsub_len]
          · exact hzip' p (by simpa [hrc] using hrest_mem)
      · intro r hr
        cases r with
        | zero =>
          have h0 := hpre_sub 0 hsub_pos
          refine ⟨by simpa using h0.1, ?_⟩
          have hpeq : Pfull.getD off (0, 0, [], 0) = sub[0]'hsub_pos := by simpa using h0.2
          rw [List.getD_cons_zero, hpeq]
          exact (hhead off u hsub_pos).2
        | succ r =>
          exact hnode' r (by simp at hr; omega)
      · intro k hk
        by_cases hlt : k < sub.length
        · refine ⟨u, List.mem_cons_self, off, k, hlt, ?_, hpre_sub, ?_⟩
          · rw [List.getElem_append_left hlt]
          · simp only [List.flatMap_cons]
            rw [List.getD_eq_getElem _ _ (by simp [htokLen, ← hsub_len]; omega),
              List.getElem_append_left (by rw [htokLen, ← hsub_len]; exact hlt),
              List.getD_eq_getElem _ _ (by rw [htokLen, ← hsub_len]; exact hlt)]
        · have hk' : k - sub.length < res'.2.1.length := by simp at hk; omega
          obtain ⟨x, hx, o, m, hm, hget, hpre_x, htok_x⟩ := hmem' (k - sub.length) hk'
          have hflat_len : (us.flatMap tokFn).length = res'.2.1.length := by
            rw [List.length_flatMap, hr2]; simp [htokLen]
          refine ⟨x, List.mem_cons_of_mem _ hx, o, m, hm, ?_, hpre_x, ?_⟩
          · rw [List.getElem_append_right (by omega)]; exact hget
          · simp only [List.flatMap_cons]
            have hk1 : k < (tokFn u ++ us.flatMap tokFn).length := by
              rw [List.length_append, htokLen, ← hsub_len, hflat_len]; omega
            have hk2 : (tokFn u).length ≤ k := by rw [htokLen, ← hsub_len]; omega
            have hk3 : k - (tokFn u).length < (us.flatMap tokFn).length := by
              rw [hflat_len, htokLen, ← hsub_len]; exact hk'
            rw [List.getD_eq_getElem _ _ hk1, List.getElem_append_right hk2,
              ← List.getD_eq_getElem (us.flatMap tokFn) (0, 0) hk3]
            have heq_idx : k - (tokFn u).length = k - sub.length := by rw [htokLen, hsub_len]
            rw [heq_idx]
            exact htok_x

private def buildParse {ar : List ℕ} {α : Type} (assign : (lang ar).Term α → ℕ) :
    (lang ar).Term α → ℕ → List ParseEntry
  | .var a, off => [(off, off + 1, [], assign (.var a))]
  | .func s ts, off =>
    let (chs, acc, fin) :=
      packChildren (fun o r => buildParse assign (ts r) o) (off + 1) (List.finRange _)
    (off, fin, chs, assign (.func s ts)) :: acc

private theorem buildParse_basic {ar : List ℕ} {α : Type} (f : α → ℕ)
    (assign : (lang ar).Term α → ℕ) (t : (lang ar).Term α) :
    ∀ off,
      let P := buildParse assign t off
      P.length = (tokens f t).length ∧
      (∀ h0 : 0 < P.length, P[0].2.1 = off + (tokens f t).length ∧ P[0].2.2.2 = assign t) ∧
      (∀ k (hk : k < P.length), P[k].1 = off + k) := by
  induction t with
  | var a =>
    intro off
    refine ⟨by simp [buildParse, tokens_var], fun _ => by simp [buildParse, tokens_var],
      fun k hk => ?_⟩
    simp only [buildParse, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [buildParse]
  | @func l s ts ih =>
    intro off
    obtain ⟨hr1, hr2, hr3, hr4, -⟩ :=
      packChildren_props (fun o r => buildParse assign (ts r) o)
        (fun r => (tokens f (ts r)).length) (fun r => assign (ts r)) (fun r => tokens f (ts r))
        (fun o r => (ih r o).1) (fun r => tokens_pos f (ts r)) (fun _ => rfl)
        (fun o r h0 => (ih r o).2.1 h0) (fun o r => (ih r o).2.2) (List.finRange l) (off + 1)
    have hsum : ((List.finRange l).map fun r => (tokens f (ts r)).length).sum =
        ((List.finRange l).flatMap fun r => tokens f (ts r)).length :=
      List.length_flatMap.symm
    have hlen : (buildParse assign (Term.func s ts) off).length =
        (tokens f (Term.func s ts)).length := by
      simp only [buildParse, List.length_cons, tokens_func, hr2, hsum]
    refine ⟨hlen, fun _ => ?_, ?_⟩
    · simp only [buildParse, List.getElem_cons_zero, tokens_func, List.length_cons, hr3, hr2, hsum]
      exact ⟨by omega, trivial⟩
    · intro k hk
      cases k with
      | zero => simp [buildParse]
      | succ k =>
        simp only [buildParse, List.getElem_cons_succ]
        have hk' : k < (packChildren (fun o r => buildParse assign (ts r) o) (off + 1)
            (List.finRange l)).2.1.length := by simp [buildParse] at hk; omega
        rw [hr4 k hk']
        omega

private inductive IsSubterm {ar : List ℕ} {α : Type} :
    (lang ar).Term α → (lang ar).Term α → Prop
  | refl (t) : IsSubterm t t
  | child {l : ℕ} (s : (lang ar).Functions l) (ts : Fin l → (lang ar).Term α)
      (r : Fin l) {u} : IsSubterm u (ts r) → IsSubterm u (Term.func s ts)

private theorem isSubterm_trans {ar : List ℕ} {α : Type} {u v w : (lang ar).Term α}
    (h₁ : IsSubterm u v) (h₂ : IsSubterm v w) : IsSubterm u w := by
  induction h₂ with
  | refl => exact h₁
  | child s ts r _ ih => exact .child s ts r (ih h₁)

private theorem isSubterm_mem_pool {ar : List ℕ} {S : List ((lang ar).Term Empty)}
    (hSub : PoolSubterm S) {u t : (lang ar).Term Empty} (h : IsSubterm u t) (ht : t ∈ S) :
    u ∈ S := by
  induction h with
  | refl => exact ht
  | child s ts r _ ih =>
    obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
    obtain ⟨j, hj⟩ := hSub ⟨k, hk⟩ s ts htk r
    exact ih (hj ▸ List.getElem_mem j.isLt)

private theorem isSubterm_eval_mem_cls {ar : List ℕ} {v : ℕ} {S : List ((lang ar).Term Empty)}
    {cls : Fin S.length → ℕ} {I : Fin v → (lang ar).Term Empty}
    {u t : (lang ar).Term (Fin v)} (h : IsSubterm u t)
    (ht : ∃ j : Fin S.length, evalVal S cls (t.subst I) = Val.cls (cls j)) :
    ∃ j : Fin S.length, evalVal S cls (u.subst I) = Val.cls (cls j) := by
  induction h with
  | refl => exact ht
  | child s ts r _ ih =>
    obtain ⟨j, hj⟩ := ht
    simp only [Term.subst] at hj
    obtain ⟨_, _, _, _, hargs⟩ := evalVal_func_eq_cls hj
    obtain ⟨j', _, hj'⟩ := hargs r
    exact ih ⟨j', hj'⟩

-- Every entry of `buildParse` satisfies `sliceOk`, matches a subterm of `t`, and has bounded
-- fields.
private theorem buildParse_entries {ar : List ℕ} {α : Type} (f : α → ℕ)
    (assign : (lang ar).Term α → ℕ) (t : (lang ar).Term α) :
    ∀ (off : ℕ) (Pfull : List ParseEntry),
      (Pfull.headD (0, 0, [], 0)).2.1 = Pfull.length →
      (∀ k (hk : k < (buildParse assign t off).length),
        off + k < Pfull.length ∧
        Pfull.getD (off + k) (0, 0, [], 0) = (buildParse assign t off)[k]) →
      ∀ (k : ℕ) (hk : k < (buildParse assign t off).length),
        let e := (buildParse assign t off)[k]
        sliceOk Pfull e = true ∧
        e.1 ≤ Pfull.length ∧ e.2.1 ≤ Pfull.length ∧ e.2.2.1.length ≤ Pfull.length ∧
        (∀ c ∈ e.2.2.1, c ≤ Pfull.length) ∧
        (∃ u : (lang ar).Term α,
          IsSubterm u t ∧ e.2.2.2 = assign u ∧
          match u with
          | .var a =>
            (tokens f t).getD k (0, 0) = (0, f a) ∧ e.2.2.1 = []
          | .func (l := l') s' us' =>
            (tokens f t).getD k (0, 0) = (1, s'.1.val) ∧
            e.2.2.1.length = l' ∧
              ∀ r : Fin l',
                let c := e.2.2.1.getD r.val 0
                c < Pfull.length ∧ (Pfull.getD c (0, 0, [], 0)).2.2.2 = assign (us' r)) := by
  induction t with
  | var a =>
    intro off Pfull hhead hpre k hk
    simp only [buildParse, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hoff : off < Pfull.length := by simpa using (hpre 0 (by simp [buildParse])).1
    refine ⟨?_, by simp [buildParse]; omega, by simp [buildParse]; omega,
      by simp [buildParse], by simp [buildParse], Term.var a, .refl _, rfl, rfl, rfl⟩
    simp only [buildParse, List.getElem_cons_zero, sliceOk, hhead, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact ⟨⟨decide_eq_true (Nat.lt_succ_self off), hoff⟩, rfl⟩
  | @func l s ts ih =>
    intro off Pfull hhead hpre k hk
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ :=
      packChildren_props (fun o r => buildParse assign (ts r) o)
        (fun r => (tokens f (ts r)).length) (fun r => assign (ts r)) (fun r => tokens f (ts r))
        (fun o r => (buildParse_basic f assign (ts r) o).1)
        (fun r => tokens_pos f (ts r)) (fun _ => rfl)
        (fun o r h0 => (buildParse_basic f assign (ts r) o).2.1 h0)
        (fun o r => (buildParse_basic f assign (ts r) o).2.2) (List.finRange l) (off + 1)
    set res := packChildren (fun o r => buildParse assign (ts r) o) (off + 1) (List.finRange l)
    have hbp : buildParse assign (Term.func s ts) off =
        (off, res.2.2, res.1, assign (Term.func s ts)) :: res.2.1 := rfl
    have hpre_acc : ∀ j (hj : j < res.2.1.length),
        off + 1 + j < Pfull.length ∧ Pfull.getD (off + 1 + j) (0, 0, [], 0) = res.2.1[j] := by
      intro j hj
      have h1 := hpre (j + 1) (by rw [hbp, List.length_cons]; omega)
      simp only [hbp, List.getElem_cons_succ] at h1
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
    obtain ⟨hzip, hnodes, hmem⟩ := hr5 Pfull hpre_acc
    have hfin_le : res.2.2 ≤ Pfull.length := by
      have hlast := (hpre res.2.1.length (by rw [hbp, List.length_cons]; omega)).1
      omega
    cases k with
    | zero =>
      have hoff_lt : off < Pfull.length := by simpa using (hpre 0 (by rw [hbp]; simp)).1
      have hch_bound : ∀ c ∈ res.1, c ≤ Pfull.length := by
        intro c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        have hj' : j < (List.finRange l).length := by omega
        have := (hnodes j hj').1
        rw [List.getD_eq_getElem _ _ hj] at this
        exact this.le
      have hch_len_le : res.1.length ≤ Pfull.length := by
        have hsum_le : l ≤ res.2.1.length := by
          rw [hr2]
          have : ∀ (rs : List (Fin l)),
              rs.length ≤ (rs.map fun r => (tokens f (ts r)).length).sum := by
            intro rs
            induction rs with
            | nil => simp
            | cons r rs ihrs =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have := tokens_pos f (ts r)
              omega
          simpa using this (List.finRange l)
        have h1 : res.1.length = l := by simpa using hr1
        omega
      have h0_eq : (buildParse assign (Term.func s ts) off)[0] =
          (off, res.2.2, res.1, assign (Term.func s ts)) := rfl
      simp only [h0_eq]
      refine ⟨?_, by omega, hfin_le, hch_len_le, hch_bound,
        Term.func s ts, .refl _, rfl, ?_, by simpa using hr1, ?_⟩
      · simp only [sliceOk, hhead, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        refine ⟨⟨decide_eq_true (by omega), hfin_le⟩, ?_⟩
        cases hch : res.1 with
        | nil =>
          have hl0 : l = 0 := by simp [hch] at hr1; omega
          subst hl0
          have hacc0 : res.2.1.length = 0 := by simpa using hr2
          exact decide_eq_true (by omega)
        | cons c₀ cs =>
          have hc₀ : c₀ = off + 1 := by
            have := packChildren_head (fun o r => buildParse assign (ts r) o) (off + 1)
              (List.finRange l)
            simpa [res, hch] using this
          simp only [Bool.and_eq_true, List.all_eq_true]
          refine ⟨decide_eq_true hc₀.symm, fun p hp => ?_⟩
          have hz := hzip p (by simpa [hch] using hp)
          exact ⟨decide_eq_true hz.1, decide_eq_true hz.2⟩
      · simp [tokens_func]
      · intro r
        have h1 := hnodes r.val (by simp)
        simpa using h1
    | succ k =>
      have hk' : k < res.2.1.length := by simp [buildParse] at hk; omega
      obtain ⟨r, _, o, m, hm, hget, hpre_r, htok_r⟩ := hmem k hk'
      obtain ⟨hsl, hb1, hb2, hb3, hb4, u, husub, hunode, hurest⟩ :=
        ih r o Pfull hhead hpre_r m hm
      have hpeq : (buildParse assign (Term.func s ts) off)[k + 1] =
          (buildParse assign (ts r) o)[m] := by
        simp only [buildParse, List.getElem_cons_succ]
        exact hget
      have hteq : (tokens f (Term.func s ts)).getD (k + 1) (0, 0) =
          (tokens f (ts r)).getD m (0, 0) := by
        simp only [tokens_func, List.getD_cons_succ]
        exact htok_r
      simp only [hpeq]
      refine ⟨hsl, hb1, hb2, hb3, hb4, u, .child s ts r husub, hunode, ?_⟩
      cases u with
      | var a => rwa [hteq]
      | func s' us' => rwa [hteq]

private theorem groundParse_complete {i : Inst}
    {S : List ((lang (symbolArities i)).Term Empty)} (hSord : PoolOrdered S)
    {symFn opFn : Fin S.length → ℕ} {chFn : Fin S.length → List ℕ}
    (hterm_info : ∀ k : Fin S.length,
      ∃ (l : ℕ) (f : (lang (symbolArities i)).Functions l)
        (u : Fin l → (lang (symbolArities i)).Term Empty) (hcl : (chFn k).length = l),
        S[k.val] = Term.func f u ∧ symFn k = f.1.val ∧
        ∀ r : Fin l, ∃ hc : (chFn k)[r.val]'(by rw [hcl]; exact r.isLt) < S.length,
          S[(chFn k)[r.val]'(by rw [hcl]; exact r.isLt)]'hc = u r)
    (idxS : (lang (symbolArities i)).Term Empty → ℕ)
    (hidxS_lt : ∀ {t}, t ∈ S → idxS t < S.length)
    (hidxS_get : ∀ {t} (ht : t ∈ S), S[idxS t]'(hidxS_lt ht) = t)
    (hidxS_eq : ∀ k : Fin S.length, idxS S[k.val] = k.val)
    {t : (lang (symbolArities i)).Term Empty} (ht : t ∈ S) :
    let D : List DagNode := (List.finRange S.length).map fun k => (k.val, symFn k, opFn k, chFn k)
    let P := buildParse idxS t 0
    checkGroundParse D (tokens Empty.elim t) P = true ∧
    P.length = (tokens Empty.elim t).length ∧
    (P.headD (0, 0, [], 0)).2.2.2 = idxS t ∧
    (∀ e ∈ P, e.1 ≤ P.length ∧ e.2.1 ≤ P.length ∧ e.2.2.1.length ≤ P.length ∧
      (∀ c ∈ e.2.2.1, c ≤ P.length) ∧ e.2.2.2 ≤ S.length) := by
  intro D P
  have hDlen : D.length = S.length := by simp [D]
  obtain ⟨hPlen, hP0, hPpos⟩ := buildParse_basic Empty.elim idxS t 0
  have hPpos_gt : 0 < P.length := by rw [hPlen]; exact tokens_pos _ _
  have hPhead_eq : P.headD (0, 0, [], 0) = P[0]'hPpos_gt := by
    have : ∀ (l : List ParseEntry) (hl : 0 < l.length), l.headD (0, 0, [], 0) = l[0]'hl := by
      intro l hl; cases l with | nil => simp at hl | cons _ _ => rfl
    exact this P hPpos_gt
  have hPhead : (P.headD (0, 0, [], 0)).2.1 = P.length := by
    rw [hPhead_eq, (hP0 hPpos_gt).1, Nat.zero_add, hPlen]
  have hPhead_node : (P.headD (0, 0, [], 0)).2.2.2 = idxS t := by
    rw [hPhead_eq, (hP0 hPpos_gt).2]
  have hpre : ∀ k (hk : k < P.length),
      0 + k < P.length ∧ P.getD (0 + k) (0, 0, [], 0) = P[k] :=
    fun k hk => ⟨by omega, by rw [Nat.zero_add, List.getD_eq_getElem _ _ hk]⟩
  have hentries := buildParse_entries Empty.elim idxS t 0 P hPhead hpre
  refine ⟨?_, hPlen, hPhead_node, ?_⟩
  · simp only [checkGroundParse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨isIndexed_iff.mpr ⟨hPhead.symm, hPpos_gt, fun k hk => by simpa using hPpos k hk⟩,
      hPlen.symm, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hkl : k < P.length := by simp only [List.length_zip] at hk; omega
    simp only [List.getElem_zip]
    obtain ⟨hsl, -, -, -, -, u, husub, hunode, hurest⟩ := hentries k hkl
    have huS : u ∈ S := isSubterm_mem_pool (poolSubterm_of_ordered hSord) husub ht
    have hnode_lt : idxS u < D.length := by rw [hDlen]; exact hidxS_lt huS
    cases u with
    | var e => exact Empty.elim e
    | @func lu fu us =>
      obtain ⟨htok_k, hcl, hch_ok⟩ := hurest
      have htok_k' : (tokens Empty.elim t)[k]'(by rw [← hPlen]; exact hkl) = (1, fu.1.val) := by
        rwa [List.getD_eq_getElem _ _ (by rw [← hPlen]; exact hkl)] at htok_k
      set nd : Fin S.length := ⟨idxS (Term.func fu us), hidxS_lt huS⟩
      obtain ⟨l', f', u', hchl', hSnd, hsym_eq, hch_get⟩ := hterm_info nd
      have hSnd_eq : S[nd.val] = Term.func fu us := hidxS_get huS
      rw [hSnd_eq] at hSnd
      cases hSnd
      have hDnd : D.getD (P[k].2.2.2) (0, 0, 0, []) = (nd.val, symFn nd, opFn nd, chFn nd) := by
        rw [hunode, List.getD_eq_getElem _ _ hnode_lt]
        simp [D, nd]
      simp only [groundEntryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hDnd]
      refine ⟨⟨⟨⟨hsl, by rw [hunode]; exact hnode_lt⟩, by simp [htok_k']⟩,
        by simp [htok_k', hsym_eq]⟩, by rw [hcl, hchl'], fun q hq => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
      have hrl : r < lu := by simp only [List.length_zip, hchl'] at hr; omega
      simp only [List.getElem_zip]
      obtain ⟨hcr_lt, hcr_node⟩ := hch_ok ⟨r, hrl⟩
      have hcr_eq : P[k].2.2.1.getD r 0 = (P[k].2.2.1)[r]'(by rw [hcl]; exact hrl) :=
        List.getD_eq_getElem _ _ (by rw [hcl]; exact hrl)
      rw [hcr_eq] at hcr_lt hcr_node
      obtain ⟨hc_lt, hS_ch⟩ := hch_get ⟨r, hrl⟩
      refine ⟨hcr_lt, ?_⟩
      rw [hcr_node, ← hS_ch]
      exact hidxS_eq ⟨(chFn nd)[r]'(by rw [hchl']; exact hrl), hc_lt⟩
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨_, hb1, hb2, hb3, hb4, u, husub, hunode, _⟩ := hentries k hk
    have huS : u ∈ S := isSubterm_mem_pool (poolSubterm_of_ordered hSord) husub ht
    exact ⟨hb1, hb2, hb3, hb4, by rw [hunode]; exact (hidxS_lt huS).le⟩

private theorem patternParse_complete {i : Inst}
    {S : List ((lang (symbolArities i)).Term Empty)} (hSord : PoolOrdered S)
    {symFn opFn : Fin S.length → ℕ} {chFn : Fin S.length → List ℕ}
    (hterm_info : ∀ k : Fin S.length,
      ∃ (l : ℕ) (f : (lang (symbolArities i)).Functions l)
        (u : Fin l → (lang (symbolArities i)).Term Empty) (hcl : (chFn k).length = l),
        S[k.val] = Term.func f u ∧ symFn k = f.1.val ∧
        ∀ r : Fin l, ∃ hc : (chFn k)[r.val]'(by rw [hcl]; exact r.isLt) < S.length,
          S[(chFn k)[r.val]'(by rw [hcl]; exact r.isLt)]'hc = u r)
    {cFinal : List ℕ} {I : Fin i.2.2.2.1 → (lang (symbolArities i)).Term Empty}
    {Ptgt : List ParseEntry} {tgtIdx : Fin S.length}
    (hPtgt_node : (Ptgt.headD (0, 0, [], 0)).2.2.2 = tgtIdx.val)
    {patTerm : (lang (symbolArities i)).Term (Fin i.2.2.2.1)}
    (hEvalRoot : evalVal S (fun k => cFinal.getD k.val 0) (patTerm.subst I) =
      Val.cls (cFinal.getD tgtIdx.val 0)) :
    let D : List DagNode := (List.finRange S.length).map fun k => (k.val, symFn k, opFn k, chFn k)
    let pat := tokens Fin.val patTerm
    ∃ Qpat : List ParseEntry,
      checkPattern D i.2.2.2.1 cFinal Ptgt pat Qpat = true ∧
      Qpat.length = pat.length ∧
      (∀ e ∈ Qpat, e.1 ≤ Qpat.length ∧ e.2.1 ≤ Qpat.length ∧ e.2.2.1.length ≤ Qpat.length ∧
        (∀ c ∈ e.2.2.1, c ≤ Qpat.length) ∧ e.2.2.2 ≤ S.length) := by
  classical
  intro D pat
  let cls : Fin S.length → ℕ := fun k => cFinal.getD k.val 0
  have hDlen : D.length = S.length := by simp [D]
  let varNode : Fin i.2.2.2.1 → ℕ := fun w =>
    if h : ∃ j : Fin S.length, evalVal S cls (I w) = Val.cls (cls j) then h.choose.val else 0
  let patAssign : (lang (symbolArities i)).Term (Fin i.2.2.2.1) → ℕ := fun u =>
    match u with
    | .var w => varNode w
    | .func f us =>
      if h : ∃ a : Fin S.length, ∃ ws : Fin _ → (lang (symbolArities i)).Term Empty,
          S[a] = Term.func f ws ∧
          Val.cls (cls a) = evalVal S cls ((Term.func f us).subst I) ∧
          ∀ r, ∃ j : Fin S.length, S[j] = ws r ∧
            evalVal S cls ((us r).subst I) = Val.cls (cls j) then
        h.choose.val
      else 0
  have hpatAssign_prop : ∀ {u : (lang (symbolArities i)).Term (Fin i.2.2.2.1)},
      IsSubterm u patTerm →
      ∃ hlt : patAssign u < S.length,
        evalVal S cls (u.subst I) = Val.cls (cls ⟨patAssign u, hlt⟩) ∧
        (∀ {l : ℕ} {f : (lang (symbolArities i)).Functions l}
            {us : Fin l → (lang (symbolArities i)).Term (Fin i.2.2.2.1)},
          u = Term.func f us →
          ∃ ws : Fin l → (lang (symbolArities i)).Term Empty,
            S[patAssign u]'hlt = Term.func f ws ∧
            ∀ r, ∃ j : Fin S.length, S[j] = ws r ∧
              evalVal S cls ((us r).subst I) = Val.cls (cls j)) := by
    intro u husub
    obtain ⟨j₀, hj₀⟩ := isSubterm_eval_mem_cls husub ⟨tgtIdx, hEvalRoot⟩
    cases u with
    | var w =>
      have hex : ∃ j : Fin S.length, evalVal S cls (I w) = Val.cls (cls j) := ⟨j₀, hj₀⟩
      have heq : patAssign (Term.var w) = hex.choose.val := by
        dsimp only [patAssign, varNode]; rw [dite_eq_left hex]
      refine ⟨by rw [heq]; exact hex.choose.isLt, ?_, fun h => by cases h⟩
      simp only [Term.subst]
      have hfin : (⟨patAssign (Term.var w), by rw [heq]; exact hex.choose.isLt⟩ : Fin S.length) =
          hex.choose := Fin.ext heq
      rw [hfin]
      exact hex.choose_spec
    | @func lu fu us =>
      have hj₀' : evalVal S cls (Term.func fu fun r => (us r).subst I) = Val.cls (cls j₀) := hj₀
      obtain ⟨a, ws, hSa, hclsa, hargs⟩ := evalVal_func_eq_cls hj₀'
      have hex : ∃ a' : Fin S.length, ∃ ws' : Fin lu → (lang (symbolArities i)).Term Empty,
          S[a'] = Term.func fu ws' ∧
          Val.cls (cls a') = evalVal S cls ((Term.func fu us).subst I) ∧
          ∀ r, ∃ j : Fin S.length, S[j] = ws' r ∧
            evalVal S cls ((us r).subst I) = Val.cls (cls j) :=
        ⟨a, ws, hSa, by rw [Term.subst, hj₀', hclsa], hargs⟩
      have heq : patAssign (Term.func fu us) = hex.choose.val := by
        dsimp only [patAssign]; rw [dite_eq_left hex]
      obtain ⟨ws', hSa', heval', hargs'⟩ := hex.choose_spec
      refine ⟨by rw [heq]; exact hex.choose.isLt, ?_, ?_⟩
      · have hfin : (⟨patAssign (Term.func fu us), by rw [heq]; exact hex.choose.isLt⟩ :
            Fin S.length) = hex.choose := Fin.ext heq
        rw [hfin]
        exact heval'.symm
      · intro l' f' us' hfeq
        cases hfeq
        exact ⟨ws', by simpa [heq] using hSa', hargs'⟩
  let Qpat : List ParseEntry := buildParse patAssign patTerm 0
  obtain ⟨hQlen, hQ0, hQpos⟩ := buildParse_basic Fin.val patAssign patTerm 0
  have hQpos_gt : 0 < Qpat.length := by rw [hQlen]; exact tokens_pos _ _
  have hQhead_eq : Qpat.headD (0, 0, [], 0) = Qpat[0]'hQpos_gt := by
    have : ∀ (l : List ParseEntry) (hl : 0 < l.length), l.headD (0, 0, [], 0) = l[0]'hl := by
      intro l hl; cases l with | nil => simp at hl | cons _ _ => rfl
    exact this Qpat hQpos_gt
  have hQhead : (Qpat.headD (0, 0, [], 0)).2.1 = Qpat.length := by
    rw [hQhead_eq, (hQ0 hQpos_gt).1, Nat.zero_add, hQlen]
  have hQhead_node : (Qpat.headD (0, 0, [], 0)).2.2.2 = patAssign patTerm := by
    rw [hQhead_eq, (hQ0 hQpos_gt).2]
  have hQpre : ∀ k (hk : k < Qpat.length),
      0 + k < Qpat.length ∧ Qpat.getD (0 + k) (0, 0, [], 0) = Qpat[k] :=
    fun k hk => ⟨by omega, by rw [Nat.zero_add, List.getD_eq_getElem _ _ hk]⟩
  have hQentries := buildParse_entries Fin.val patAssign patTerm 0 Qpat hQhead hQpre
  refine ⟨Qpat, ?_, hQlen, ?_⟩
  · simp only [checkPattern, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨isIndexed_iff.mpr ⟨hQhead.symm, hQpos_gt, fun k hk => by simpa using hQpos k hk⟩,
      hQlen.symm, fun p hp => ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hkl : k < Qpat.length := by simp only [List.length_zip] at hk; omega
      simp only [List.getElem_zip]
      obtain ⟨hsl, -, -, -, -, u, husub, hunode, hurest⟩ := hQentries k hkl
      obtain ⟨hu_lt, hu_eval, hu_func⟩ := hpatAssign_prop husub
      have hnode_lt : Qpat[k].2.2.2 < D.length := by rw [hunode, hDlen]; exact hu_lt
      cases u with
      | var w =>
        obtain ⟨htok_k, hch_nil⟩ := hurest
        have hpat_k : pat[k]'(by rw [← hQlen]; exact hkl) = (0, w.val) := by
          rwa [List.getD_eq_getElem _ _ (by rw [← hQlen]; exact hkl)] at htok_k
        have hch_nil' : Qpat[k].2.2.1 = [] := hch_nil
        simp only [patEntryOk, Bool.and_eq_true, decide_eq_true_eq, hpat_k, ↓reduceIte]
        exact ⟨⟨hsl, hnode_lt⟩, w.isLt, by simp [hch_nil']⟩
      | @func lu fu us =>
        obtain ⟨htok_k, hcl, hch_ok⟩ := hurest
        have hpat_k : pat[k]'(by rw [← hQlen]; exact hkl) = (1, fu.1.val) := by
          rwa [List.getD_eq_getElem _ _ (by rw [← hQlen]; exact hkl)] at htok_k
        obtain ⟨ws, hSws, hws_eval⟩ := hu_func rfl
        set nd : Fin S.length := ⟨patAssign (Term.func fu us), hu_lt⟩
        obtain ⟨l', f', u', hchl', hSnd, hsym_eq, hch_get⟩ := hterm_info nd
        rw [hSws] at hSnd
        cases hSnd
        have hDnd : D.getD (Qpat[k].2.2.2) (0, 0, 0, []) =
            (nd.val, symFn nd, opFn nd, chFn nd) := by
          rw [hunode, List.getD_eq_getElem _ _ (by rw [hDlen]; exact hu_lt)]
          simp [D, nd]
        simp only [patEntryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          hpat_k, hDnd, Nat.one_ne_zero, ↓reduceIte]
        refine ⟨⟨hsl, hnode_lt⟩, ⟨trivial, hsym_eq.symm⟩, by rw [hcl, hchl'], fun q hq => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
        have hrl : r < lu := by simp only [List.length_zip, hchl'] at hr; omega
        simp only [List.getElem_zip]
        obtain ⟨hcr_lt, hcr_node⟩ := hch_ok ⟨r, hrl⟩
        have hcr_eq : Qpat[k].2.2.1.getD r 0 = (Qpat[k].2.2.1)[r]'(by rw [hcl]; exact hrl) :=
          List.getD_eq_getElem _ _ (by rw [hcl]; exact hrl)
        rw [hcr_eq] at hcr_lt hcr_node
        obtain ⟨hc_lt, hS_ch⟩ := hch_get ⟨r, hrl⟩
        obtain ⟨j_r, hSj, hj_eval⟩ := hws_eval ⟨r, hrl⟩
        have hus_sub : IsSubterm (us ⟨r, hrl⟩) patTerm :=
          isSubterm_trans (.child fu us ⟨r, hrl⟩ (.refl _)) husub
        obtain ⟨_, hus_eval, _⟩ := hpatAssign_prop hus_sub
        refine ⟨hcr_lt, ?_⟩
        rw [hcr_node]
        have hch_eq_j : (chFn nd)[r]'(by rw [hchl']; exact hrl) = j_r.val :=
          (List.Nodup.getElem_inj_iff hSord.1).mp (hS_ch.trans hSj.symm)
        rw [hch_eq_j]
        exact Val.cls.inj (hus_eval.symm.trans hj_eval)
    · simp only [varConsistent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hQlen.symm, fun p₁ hp₁ => ?_⟩
      obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hp₁
      have hk₁l : k₁ < Qpat.length := by simp only [List.length_zip] at hk₁; omega
      simp only [List.getElem_zip]
      split_ifs with h0₁
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hQlen.symm, fun p₂ hp₂ => ?_⟩
        obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hp₂
        have hk₂l : k₂ < Qpat.length := by simp only [List.length_zip] at hk₂; omega
        simp only [List.getElem_zip]
        split_ifs with h0₂
        · obtain ⟨-, -, -, -, -, u₁, -, hu₁node, hu₁rest⟩ := hQentries k₁ hk₁l
          obtain ⟨-, -, -, -, -, u₂, -, hu₂node, hu₂rest⟩ := hQentries k₂ hk₂l
          cases u₁ with
          | func _ _ =>
            have h1 := hu₁rest.1
            rw [List.getD_eq_getElem _ _ (by rw [← hQlen]; exact hk₁l)] at h1
            have : (pat[k₁]'(by rw [← hQlen]; exact hk₁l)).1 = 1 := by simp [pat, h1]
            omega
          | var w₁ =>
            cases u₂ with
            | func _ _ =>
              have h2 := hu₂rest.1
              rw [List.getD_eq_getElem _ _ (by rw [← hQlen]; exact hk₂l)] at h2
              have : (pat[k₂]'(by rw [← hQlen]; exact hk₂l)).1 = 1 := by simp [pat, h2]
              omega
            | var w₂ =>
              have h1 := hu₁rest.1
              have h2 := hu₂rest.1
              rw [List.getD_eq_getElem _ _ (by rw [← hQlen]; exact hk₁l)] at h1
              rw [List.getD_eq_getElem _ _ (by rw [← hQlen]; exact hk₂l)] at h2
              have hw1 : (pat[k₁]'(by rw [← hQlen]; exact hk₁l)).2 = w₁.val := by simp [pat, h1]
              have hw2 : (pat[k₂]'(by rw [← hQlen]; exact hk₂l)).2 = w₂.val := by simp [pat, h2]
              have hw_eq : w₂ = w₁ := Fin.ext (by omega)
              rw [hu₂node, hu₁node, hw_eq]
              simp
        · rfl
      · rfl
    · rw [hQhead_node, hPtgt_node]
      obtain ⟨_, hrt_eval, _⟩ := hpatAssign_prop (.refl patTerm)
      exact Val.cls.inj (hrt_eval.symm.trans hEvalRoot)
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    obtain ⟨_, hb1, hb2, hb3, hb4, u, husub, hunode, _⟩ := hQentries k hk
    obtain ⟨hu_lt, -, -⟩ := hpatAssign_prop husub
    exact ⟨hb1, hb2, hb3, hb4, by rw [hunode]; exact hu_lt.le⟩

public theorem check_complete {i : Inst}
    (hw : WellFormed i) (hf : UnificationForFinitelyPresentedAlgebrasFeasible i) :
    ∃ cert : Cert,
      check i cert = true ∧
      let (_, ops, rawΓ, _, rawX, rawY) := i
      let ((dagSize, D), PΓ, Ptgt, Qpat, steps, cFinal) := cert
      let totalToks :=
        (rawΓ.map fun p => p.1.length + p.2.length).sum + rawX.length + rawY.length
      dagSize = D.length ∧
      D.length ≤ totalToks ∧
      (∀ d ∈ D, d.1 ≤ totalToks ∧ d.2.2.1 ≤ ops.length ∧ d.2.2.2.length ≤ totalToks ∧
        (∀ c ∈ d.2.2.2, c ≤ totalToks) ∧
        (∃ tok ∈ (rawΓ.flatMap fun p => p.1 ++ p.2) ++ rawX ++ rawY, tok.2 = d.2.1)) ∧
      PΓ.length = rawΓ.length ∧
      (PΓ.map fun p => p.1.length + p.2.length).sum ≤ totalToks ∧
      (∀ p ∈ PΓ, (∀ e ∈ p.1, e.1 ≤ totalToks ∧ e.2.1 ≤ totalToks ∧ e.2.2.1.length ≤ totalToks ∧
          (∀ c ∈ e.2.2.1, c ≤ totalToks) ∧ e.2.2.2 ≤ totalToks) ∧
        (∀ e ∈ p.2, e.1 ≤ totalToks ∧ e.2.1 ≤ totalToks ∧ e.2.2.1.length ≤ totalToks ∧
          (∀ c ∈ e.2.2.1, c ≤ totalToks) ∧ e.2.2.2 ≤ totalToks)) ∧
      Ptgt.length ≤ totalToks ∧
      (∀ e ∈ Ptgt, e.1 ≤ totalToks ∧ e.2.1 ≤ totalToks ∧ e.2.2.1.length ≤ totalToks ∧
        (∀ c ∈ e.2.2.1, c ≤ totalToks) ∧ e.2.2.2 ≤ totalToks) ∧
      Qpat.length ≤ totalToks ∧
      (∀ e ∈ Qpat, e.1 ≤ totalToks ∧ e.2.1 ≤ totalToks ∧ e.2.2.1.length ≤ totalToks ∧
        (∀ c ∈ e.2.2.1, c ≤ totalToks) ∧ e.2.2.2 ≤ totalToks) ∧
      steps.length ≤ totalToks ∧
      (∀ st ∈ steps, st.1.length ≤ totalToks ∧ (∀ a ∈ st.1, a ≤ totalToks) ∧
        st.2.1 ≤ totalToks ∧ st.2.2 ≤ totalToks) ∧
      cFinal.length ≤ totalToks ∧ (∀ a ∈ cFinal, a ≤ totalToks) := by
  classical
  obtain ⟨g, ops, rawΓ, v, rawX, rawY⟩ := i
  set inst : Inst := (g, ops, rawΓ, v, rawX, rawY)
  obtain ⟨-, hdir⟩ := hw
  obtain ⟨Γ, hΓ, xRaw, yRaw, hxRaw, hyRaw, I, hCongRaw⟩ := hf
  have hΓ_eq : Γ.map (fun p => (tokens Empty.elim p.1, tokens Empty.elim p.2)) = rawΓ := hΓ
  have hxRaw' : tokens Fin.val xRaw = rawX := hxRaw
  have hyRaw' : tokens Fin.val yRaw = rawY := hyRaw
  have hdir' : HasVariable rawX ∧ ¬ HasVariable rawY ∨ HasVariable rawY ∧ ¬ HasVariable rawX := hdir
  have horient : ∃ (patTerm : (lang (symbolArities inst)).Term (Fin v))
      (tgtTerm : (lang (symbolArities inst)).Term Empty),
      tokens Fin.val patTerm = (if hasVar rawX then rawX else rawY) ∧
      tokens Empty.elim tgtTerm = (if hasVar rawX then rawY else rawX) ∧
      (hasVar rawX != hasVar rawY) = true ∧
      Congruent Γ (patTerm.subst I) tgtTerm := by
    rcases hdir' with ⟨hx, hny⟩ | ⟨hy, hnx⟩
    · have hxt : hasVar rawX = true := (hasVar_eq_true_iff _).mpr hx
      have hyf : hasVar rawY = false := by
        cases h : hasVar rawY with
        | false => rfl
        | true => exact absurd ((hasVar_eq_true_iff _).mp h) hny
      obtain ⟨y₀, hy₀⟩ := ground_of_not_hasVariable yRaw (hyRaw' ▸ hny)
      refine ⟨xRaw, y₀, ?_, ?_, by simp [hxt, hyf], ?_⟩
      · simp only [hxt, ↓reduceIte]; exact hxRaw'
      · simp only [hxt, ↓reduceIte]
        rw [← relabel_tokens (v := v), ← hy₀, hyRaw']
      · rw [hy₀, relabel_subst] at hCongRaw
        exact hCongRaw
    · have hyt : hasVar rawY = true := (hasVar_eq_true_iff _).mpr hy
      have hxf : hasVar rawX = false := by
        cases h : hasVar rawX with
        | false => rfl
        | true => exact absurd ((hasVar_eq_true_iff _).mp h) hnx
      obtain ⟨x₀, hx₀⟩ := ground_of_not_hasVariable xRaw (hxRaw' ▸ hnx)
      refine ⟨yRaw, x₀, ?_, ?_, by simp [hxf, hyt], ?_⟩
      · simp only [hxf, Bool.false_eq_true, ↓reduceIte]; exact hyRaw'
      · simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        rw [← relabel_tokens (v := v), ← hx₀, hxRaw']
      · rw [hx₀, relabel_subst] at hCongRaw
        exact congruent_symm hCongRaw
  obtain ⟨patTerm, tgtTerm, hpat_tok, htgt_tok, hdir_bool, hCong⟩ := horient
  set pat := if hasVar rawX then rawX else rawY
  set tgt := if hasVar rawX then rawY else rawX
  set totalToks := (rawΓ.map fun p => p.1.length + p.2.length).sum + rawX.length + rawY.length
  let groundTerms : List ((lang (symbolArities inst)).Term Empty) :=
    (Γ.flatMap fun p => [p.1, p.2]) ++ [tgtTerm]
  obtain ⟨S, hSord, hSmem, hSlen, hStok⟩ := addTermList_props groundTerms
  have hsum_Γ : (Γ.flatMap fun p => [(tokens Empty.elim p.1).length,
      (tokens Empty.elim p.2).length]).sum =
      (rawΓ.map fun p => p.1.length + p.2.length).sum := by
    rw [← hΓ_eq, List.map_map]
    clear hΓ_eq hΓ hCongRaw hCong hSmem hSlen hStok groundTerms
    induction Γ with
    | nil => simp
    | cons p ps ih => simp [ih, Nat.add_assoc]
  have hground_sum : (groundTerms.map fun t => (tokens Empty.elim t).length).sum ≤ totalToks := by
    have h1 : (groundTerms.map fun t => (tokens Empty.elim t).length).sum =
        (rawΓ.map fun p => p.1.length + p.2.length).sum + tgt.length := by
      simp only [groundTerms, List.map_append, List.sum_append, List.map_flatMap,
        List.sum_singleton, htgt_tok, List.map_cons, List.map_nil, hsum_Γ]
    have htgt_le : tgt.length ≤ rawX.length + rawY.length := by
      dsimp only [tgt]; split_ifs <;> omega
    omega
  have hSlen_le : S.length ≤ totalToks := hSlen.trans hground_sum
  have htgt_mem : tgtTerm ∈ S := hSmem tgtTerm (by simp [groundTerms])
  have hSpos : 0 < S.length := List.length_pos_of_mem htgt_mem
  have hpat_le : pat.length ≤ totalToks := by dsimp only [pat]; split_ifs <;> omega
  have htgt_le : tgt.length ≤ totalToks := by dsimp only [tgt]; split_ifs <;> omega
  choose symFn opFn chFn hdagOk hopLe hchLt hchTok hterm_info using
    fun k : Fin S.length => dagNode_of_term (i := inst) hSord k.val k.isLt
  let D : List DagNode := (List.finRange S.length).map fun k => (k.val, symFn k, opFn k, chFn k)
  have hDlen : D.length = S.length := by simp [D]
  have hDcheck : checkDag g ops D.length D = true := by
    simp only [checkDag, Bool.and_eq_true, List.all_eq_true]
    refine ⟨isIndexed_iff.mpr ⟨rfl, by omega, fun k hk => by simp [D]⟩, fun d hd => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
    exact hdagOk k
  let idxS : (lang (symbolArities inst)).Term Empty → ℕ := fun t =>
    if h : ∃ k : Fin S.length, S[k.val] = t then h.choose.val else 0
  have hidxS_lt : ∀ {t}, t ∈ S → idxS t < S.length := by
    intro t ht
    obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
    have hex : ∃ j : Fin S.length, S[j.val] = t := ⟨⟨k, hk⟩, htk⟩
    simp only [idxS, dite_eq_left hex]
    exact hex.choose.isLt
  have hidxS_get : ∀ {t} (ht : t ∈ S), S[idxS t]'(hidxS_lt ht) = t := by
    intro t ht
    obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
    have hex : ∃ j : Fin S.length, S[j.val] = t := ⟨⟨k, hk⟩, htk⟩
    simp only [idxS, dite_eq_left hex]
    exact hex.choose_spec
  have hidxS_eq : ∀ k : Fin S.length, idxS S[k.val] = k.val := by
    intro k
    exact (List.Nodup.getElem_inj_iff hSord.1).mp (hidxS_get (List.getElem_mem k.isLt))
  have hgp := fun {t} (ht : t ∈ S) =>
    groundParse_complete (opFn := opFn) hSord hterm_info idxS hidxS_lt hidxS_get hidxS_eq ht
  let PΓ : List (List ParseEntry × List ParseEntry) :=
    Γ.map fun p => (buildParse idxS p.1 0, buildParse idxS p.2 0)
  let Ptgt : List ParseEntry := buildParse idxS tgtTerm 0
  have hrawΓ_len : rawΓ.length = Γ.length := by rw [← hΓ_eq, List.length_map]
  have hPΓ_len : PΓ.length = rawΓ.length := by simp [PΓ, hrawΓ_len]
  have hPΓ_check : ∀ p ∈ rawΓ.zip PΓ,
      checkGroundParse D p.1.1 p.2.1 = true ∧ checkGroundParse D p.1.2 p.2.2 = true := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hkΓ : k < Γ.length := by simp only [List.length_zip] at hk; omega
    have hraw_k : rawΓ[k]'(by rw [hrawΓ_len]; exact hkΓ) =
        (tokens Empty.elim Γ[k].1, tokens Empty.elim Γ[k].2) := by
      have h1 := congrArg (fun l => l[k]?) hΓ_eq
      simp only [List.getElem?_map, List.getElem?_eq_getElem hkΓ, Option.map_some,
        List.getElem?_eq_getElem (show k < rawΓ.length by rw [hrawΓ_len]; exact hkΓ)] at h1
      exact (Option.some.inj h1).symm
    have hPΓ_k : PΓ[k]'(by simp [PΓ, hkΓ]) =
        (buildParse idxS Γ[k].1 0, buildParse idxS Γ[k].2 0) := by simp [PΓ]
    simp only [List.getElem_zip, hraw_k, hPΓ_k]
    have hm1 : Γ[k].1 ∈ S := hSmem _ (by
      simp only [groundTerms, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨Γ[k], List.getElem_mem hkΓ, by simp⟩)
    have hm2 : Γ[k].2 ∈ S := hSmem _ (by
      simp only [groundTerms, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨Γ[k], List.getElem_mem hkΓ, by simp⟩)
    exact ⟨(hgp hm1).1, (hgp hm2).1⟩
  have hPtgt_ok := hgp htgt_mem
  let c₀ : List ℕ := (List.range S.length).map fun k => S.length - k
  have hc₀_len : c₀.length = D.length := by simp [c₀, hDlen]
  have hc₀_le : ∀ x ∈ c₀, x ≤ D.length := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [hDlen]; omega
  have hc₀_dec : strictDec c₀ = true := by
    cases hc : c₀ with
    | nil => rfl
    | cons x xs =>
      simp only [strictDec, List.all_eq_true, decide_eq_true_eq]
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hkl : k < c₀.length := by
        have hlen : c₀.length = xs.length + 1 := by simp [hc]
        simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil] at hk
        omega
      simp only [List.getElem_zip]
      have h1 : (x :: xs)[k]'(by simp [← hc, hkl]) = S.length - k := by
        have : (x :: xs)[k]'(by simp [← hc, hkl]) = c₀[k]'hkl := by simp [hc]
        rw [this]; simp [c₀]
      by_cases hlt : k < xs.length
      · rw [List.getElem_append_left hlt]
        have h2 : xs[k]'hlt = c₀[k + 1]'(by simp [hc]; omega) := by simp [hc]
        rw [h2, h1]
        have hks : k + 1 < S.length := by
          have : c₀.length = S.length := by simp [c₀]
          simp [hc] at this; omega
        simp only [c₀, List.getElem_map, List.getElem_range]
        omega
      · have hkeq : k = xs.length := by simp [hc] at hkl; omega
        rw [List.getElem_append_right (by omega)]
        simp only [hkeq, Nat.sub_self, List.getElem_singleton]
        have hks : xs.length < S.length := by
          have : c₀.length = S.length := by simp [c₀]
          simp [hc] at this; omega
        have h1' : (x :: xs)[xs.length]'(Nat.lt_succ_self _) = S.length - xs.length := by
          subst hkeq; exact h1
        omega
  obtain ⟨hsteps_len, hcF_len, hcF_le, hsteps_in, hsteps_head, hsteps_chain, hcF_closed⟩ :=
    buildSteps_props D PΓ c₀ hc₀_len hc₀_le
  set steps := (buildSteps D PΓ c₀).1
  set cFinal := (buildSteps D PΓ c₀).2
  have hsteps_le_tot : steps.length ≤ totalToks := by
    have hcard : c₀.toFinset.card ≤ c₀.length := List.toFinset_card_le c₀
    omega
  have hcong_check : checkCongruence D PΓ steps cFinal = true := by
    simp only [checkCongruence, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by rw [hsteps_head]; exact hc₀_len, by rw [hsteps_head]; exact hc₀_dec⟩, hsteps_chain⟩
  let cls : Fin S.length → ℕ := fun k => cFinal.getD k.val 0
  have hPoolAx : PoolAxioms Γ S cls := by
    intro p hp
    have hm1 : p.1 ∈ S := hSmem _ (by
      simp only [groundTerms, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨p, hp, by simp⟩)
    have hm2 : p.2 ∈ S := hSmem _ (by
      simp only [groundTerms, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨p, hp, by simp⟩)
    refine ⟨⟨idxS p.1, hidxS_lt hm1⟩, ⟨idxS p.2, hidxS_lt hm2⟩, hidxS_get hm1, hidxS_get hm2, ?_⟩
    apply hcF_closed ⟨idxS p.1, by rw [hDlen]; exact hidxS_lt hm1⟩
      ⟨idxS p.2, by rw [hDlen]; exact hidxS_lt hm2⟩
    left
    simp only [axiomHit, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(buildParse idxS p.1 0, buildParse idxS p.2 0),
      List.mem_map.mpr ⟨p, hp, rfl⟩, Or.inl ⟨(hgp hm1).2.2.1, (hgp hm2).2.2.1⟩⟩
  have hPoolClosed : PoolClosed S cls := by
    intro a b l f u v ha hb hargs
    obtain ⟨la, fa, ua, hcla, hSa, hsyma, hcha⟩ := hterm_info a
    obtain ⟨lb, fb, ub, hclb, hSb, hsymb, hchb⟩ := hterm_info b
    have ha' : S[a.val] = Term.func f u := ha
    have hb' : S[b.val] = Term.func f v := hb
    rw [ha'] at hSa
    rw [hb'] at hSb
    cases hSa
    cases hSb
    apply hcF_closed ⟨a.val, by rw [hDlen]; exact a.isLt⟩ ⟨b.val, by rw [hDlen]; exact b.isLt⟩
    right
    have hDa : D.getD a.val (0, 0, 0, []) = (a.val, symFn a, opFn a, chFn a) := by
      rw [List.getD_eq_getElem _ _ (by rw [hDlen]; exact a.isLt)]; simp [D]
    have hDb : D.getD b.val (0, 0, 0, []) = (b.val, symFn b, opFn b, chFn b) := by
      rw [List.getD_eq_getElem _ _ (by rw [hDlen]; exact b.isLt)]; simp [D]
    simp only [congHit, hDa, hDb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by rw [hsyma, hsymb], by omega, fun q hq => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
    have hrl : r < l := by simp only [List.length_zip] at hr; omega
    simp only [List.getElem_zip]
    obtain ⟨i_r, j_r, hi_r, hj_r, hij_cls⟩ := hargs ⟨r, hrl⟩
    obtain ⟨hc_a, hS_a⟩ := hcha ⟨r, hrl⟩
    obtain ⟨hc_b, hS_b⟩ := hchb ⟨r, hrl⟩
    have hea : (chFn a)[r]'(by rw [hcla]; exact hrl) = i_r.val :=
      (List.Nodup.getElem_inj_iff hSord.1).mp (hS_a.trans hi_r.symm)
    have heb : (chFn b)[r]'(by rw [hclb]; exact hrl) = j_r.val :=
      (List.Nodup.getElem_inj_iff hSord.1).mp (hS_b.trans hj_r.symm)
    rw [hea, heb]
    exact hij_cls
  have hEvalRoot : evalVal S cls (patTerm.subst I) =
      Val.cls (cFinal.getD (idxS tgtTerm) 0) := by
    rw [evalVal_eq_of_congruent hPoolClosed (poolSubterm_of_ordered hSord) hPoolAx hCong]
    exact evalVal_mem hPoolClosed (poolSubterm_of_ordered hSord) tgtTerm
      ⟨idxS tgtTerm, hidxS_lt htgt_mem⟩ (hidxS_get htgt_mem)
  obtain ⟨Qpat, hQpat_check, hQlen, hQbounds⟩ :=
    patternParse_complete (i := inst) hSord hterm_info (cFinal := cFinal) (I := I)
      (Ptgt := Ptgt) (tgtIdx := ⟨idxS tgtTerm, hidxS_lt htgt_mem⟩) hPtgt_ok.2.2.1 hEvalRoot
  rw [hpat_tok] at hQpat_check hQlen
  refine ⟨((D.length, D), PΓ, Ptgt, Qpat, steps, cFinal), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨hdir_bool, hDcheck⟩, hPΓ_len.symm, hPΓ_check⟩,
      by change checkGroundParse D tgt Ptgt = true; rw [← htgt_tok]; exact hPtgt_ok.1⟩,
      hcong_check⟩, hQpat_check⟩
  · dsimp only
    refine ⟨rfl, by omega, ?_, hPΓ_len, ?_, ?_, by rw [hPtgt_ok.2.1, htgt_tok]; exact htgt_le,
      ?_, by rw [hQlen]; exact hpat_le, ?_, hsteps_le_tot, ?_, by omega,
      fun a ha => (hcF_le a ha).trans (by omega)⟩
    · intro d hd
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
      obtain ⟨l', f', u', hchl', hSk, hsym_eq, _⟩ := hterm_info k
      obtain ⟨t, ht, hSk_le_t, hmem_t_fn⟩ := hStok S[k.val] (List.getElem_mem k.isLt)
      have hSk_len : (tokens Empty.elim S[k.val]).length ≤ totalToks :=
        hSk_le_t.trans ((List.le_sum_of_mem
          (xs := groundTerms.map fun t => (tokens Empty.elim t).length)
          (List.mem_map_of_mem ht)).trans hground_sum)
      have htok_in : ∃ tok ∈ (rawΓ.flatMap fun p => p.1 ++ p.2) ++ rawX ++ rawY,
          tok.2 = symFn k := by
        have hmem_t := hmem_t_fn l' f' u' hSk
        refine ⟨(1, f'.1.val), ?_, hsym_eq.symm⟩
        simp only [groundTerms, List.mem_append, List.mem_flatMap, List.mem_singleton] at ht
        rcases ht with ⟨p, hp, hmem_p⟩ | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_p
          have hpr : (tokens Empty.elim p.1, tokens Empty.elim p.2) ∈ rawΓ := by
            rw [← hΓ_eq]; exact List.mem_map_of_mem hp
          rcases hmem_p with rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨_, hpr, List.mem_append_left _ hmem_t⟩))
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_flatMap.mpr ⟨_, hpr, List.mem_append_right _ hmem_t⟩))
        · rw [htgt_tok] at hmem_t
          dsimp only [tgt] at hmem_t
          split_ifs at hmem_t
          · exact List.mem_append_right _ hmem_t
          · exact List.mem_append_left _ (List.mem_append_right _ hmem_t)
      exact ⟨by omega, hopLe k, (hchTok k).trans hSk_len,
        fun c hc => ((hchLt k c hc).trans k.isLt).le.trans hSlen_le, htok_in⟩
    · have h1 : (PΓ.map fun p => p.1.length + p.2.length).sum =
          (rawΓ.map fun p => p.1.length + p.2.length).sum := by
        rw [← hΓ_eq]
        simp only [PΓ, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_apply, (buildParse_basic Empty.elim idxS p.1 0).1,
          (buildParse_basic Empty.elim idxS p.2 0).1]
      omega
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hm1 : q.1 ∈ S := hSmem _ (by
        simp only [groundTerms, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨q, hq, by simp⟩)
      have hm2 : q.2 ∈ S := hSmem _ (by
        simp only [groundTerms, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨q, hq, by simp⟩)
      have hpr : (tokens Empty.elim q.1, tokens Empty.elim q.2) ∈ rawΓ := by
        rw [← hΓ_eq]; exact List.mem_map_of_mem hq
      have hsum_q :
          (tokens Empty.elim q.1).length + (tokens Empty.elim q.2).length ≤ totalToks := by
        have hle := List.le_sum_of_mem (xs := rawΓ.map fun p => p.1.length + p.2.length)
          (List.mem_map_of_mem hpr)
        dsimp only at hle
        omega
      have h1 := hgp hm1
      have h2 := hgp hm2
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · obtain ⟨a1, a2, a3, a4, a5⟩ := h1.2.2.2 e he
        exact ⟨by omega, by omega, by omega, fun c hc => by have := a4 c hc; omega, by omega⟩
      · obtain ⟨a1, a2, a3, a4, a5⟩ := h2.2.2.2 e he
        exact ⟨by omega, by omega, by omega, fun c hc => by have := a4 c hc; omega, by omega⟩
    · intro e he
      obtain ⟨a1, a2, a3, a4, a5⟩ := hPtgt_ok.2.2.2 e he
      have hPl : (tokens Empty.elim tgtTerm).length ≤ totalToks := by rw [htgt_tok]; exact htgt_le
      have hPt : Ptgt.length = (tokens Empty.elim tgtTerm).length := hPtgt_ok.2.1
      exact ⟨by omega, by omega, by omega, fun c hc => by have := a4 c hc; omega, by omega⟩
    · intro e he
      obtain ⟨a1, a2, a3, a4, a5⟩ := hQbounds e he
      exact ⟨by omega, by omega, by omega, fun c hc => by have := a4 c hc; omega, by omega⟩
    · intro st hst
      obtain ⟨a1, a2, a3, a4⟩ := hsteps_in st hst
      exact ⟨by omega, fun a ha => (a2 a ha).trans (by omega), by omega, by omega⟩


end MetaMathlibExt.Complexity.NPComplete.MatchingForFinitelyPresentedAlgebras.Internal
