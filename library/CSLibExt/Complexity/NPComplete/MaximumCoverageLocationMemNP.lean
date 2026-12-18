/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumCoverageLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# MAXIMUM COVERAGE LOCATION ON A NETWORK belongs to NP

A certificate for an instance `(n, edges, customers, p, W)` consists of:
* a list `F` of at most `p` rational facility locations `(a, b, d, num, den)`, each either a vertex
  `(a, a, 0, 0, den)` with `a < n` and `0 < den`, or a point on an edge `{a, b}` of length `d` at
  distance `num / den` from `a` with `0 < den` and `num ≤ den * d`;
* one coverage record `(v, cov, facIdx, side, walk)` per customer `v = 0, …, n - 1`: when
  `cov = true`, `facIdx` names a facility in `F`, `side` selects endpoint `a` (`false`) or `b`
  (`true`), `walk` is a list of edge steps `(u, w, l)` from `v` to that endpoint, and the cleared
  strict inequality holds for the customer's radius `a_v / b_v`.

Any feasible real facility point on an edge `(a, b)` covers the same customers when shifted to `0`,
`d`, or the midpoint of the tightest active lower and upper coverage bounds, giving a rational
coordinate `num / den` whose denominator is at most twice the product of two customer denominators
and whose numerator is at most `den * d`. Shortening each witness walk to a simple path yields a
certificate of size at most `120 (|x| + 1)³` bits.

The verifier reads raw bit strings with polynomial-time loops built from
`Cslib.Complexity.PolynomialEncoding.FrameLoop` and
`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`, using binary addition and Horner
multiplication on canonical bit strings.

Source: derived here for the decision problem defined in
`CSLibExt.Complexity.NPComplete.MaximumCoverageLocationDefs`; for the underlying problem, see
N. Megiddo, E. Zemel, and S. L. Hakimi, "The maximum coverage location problem", SIAM Journal on
Algebraic and Discrete Methods 4 (1983), 253-261, doi:10.1137/0604028 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Decoded certificates and checks -/

/-- A facility certificate `(a, b, d, num, den)`: endpoints `a, b`, edge length `d`, and rational
offset `num / den` along the edge from `a` toward `b`. -/
private abbrev FacCert := ℕ × ℕ × ℕ × ℕ × ℕ

/-- One step `(u, w, l)` of a walk along an edge `{u, w}` of length `l`. -/
private abbrev WalkStep := ℕ × ℕ × ℕ

/-- Coverage witness for customer `v`: `(v, cov, facIdx, side, walk)`. -/
private abbrev CovCert := ℕ × Bool × ℕ × Bool × List WalkStep

/-- A full certificate: list of facilities and one coverage record per customer. -/
private abbrev Certificate := List FacCert × List CovCert

/-- Whether `(u, w, l)` matches an entry of `edges` in either orientation. -/
private def hasEdge (edges : List (ℕ × ℕ × ℕ)) (u w l : ℕ) : Bool :=
  edges.any fun e =>
    ((decide (e.1 = u) && decide (e.2.1 = w)) || (decide (e.1 = w) && decide (e.2.1 = u))) &&
      decide (e.2.2 = l)

/-- Two edge entries represent distinct unordered pairs of endpoints. -/
private def edgesDisjoint (e₁ e₂ : ℕ × ℕ × ℕ) : Bool :=
  !(decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1)) &&
    !(decide (e₁.1 = e₂.2.1) && decide (e₁.2.1 = e₂.1))

/-- Pairwise check on a list. -/
private def listPairwiseBool {α : Type} (P : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (P a) && listPairwiseBool P as

private theorem listPairwiseBool_eq_true {α : Type} {P : α → α → Bool} {as : List α} :
    listPairwiseBool P as = true ↔ as.Pairwise (fun a b => P a b = true) := by
  induction as with
  | nil => simp [listPairwiseBool]
  | cons a as ih => simp [listPairwiseBool, ih]

/-- Decidable well-formedness check on a decoded instance. -/
private def wellFormedBool (i : MaximumCoverageLocationInstance) : Bool :=
  listPairwiseBool edgesDisjoint i.2.1 &&
    (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1) && !decide (e.1 = e.2.1)) &&
    decide (i.2.2.1.length = i.1) &&
    (i.2.2.1.all fun c => !decide (c.2.1 = 0) && !decide (c.2.2 = 0))

private theorem wellFormedBool_iff (i : MaximumCoverageLocationInstance) :
    wellFormedBool i = true ↔ WellFormed i := by
  obtain ⟨n, edges, customers, p, W⟩ := i
  simp only [wellFormedBool, WellFormed, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, listPairwiseBool_eq_true]
  constructor
  · rintro ⟨⟨⟨hpw, hedge⟩, hlen⟩, hcust⟩
    refine ⟨⟨?_, ?_⟩, hlen, fun c hc => ⟨Nat.pos_of_ne_zero (hcust c hc).1,
      Nat.pos_of_ne_zero (hcust c hc).2⟩⟩
    · rw [List.Nodup, List.pairwise_map]
      refine hpw.imp fun {e₁ e₂} h => ?_
      simp only [edgesDisjoint, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at h
      intro heq
      obtain ⟨h1eq, h2eq⟩ := Prod.mk.inj heq
      rcases h.1 with h1 | h1
      · exact h1 h1eq
      · exact h1 h2eq
    · intro e he
      have hb := hedge e he
      refine ⟨hb.1.1, hb.1.2, hb.2, ?_⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      have hne : e ≠ e' := by
        intro h; subst h
        exact hb.2 (Prod.mk.inj heq).1
      have hrel : ∀ {a b : ℕ × ℕ × ℕ}, edgesDisjoint a b = true →
          (b.1, b.2.1) ≠ (a.2.1, a.1) := by
        intro a b hab heq'
        simp only [edgesDisjoint, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at hab
        obtain ⟨h1', h2'⟩ := Prod.mk.inj heq'
        rcases hab.2 with h2 | h2
        · exact h2 h2'.symm
        · exact h2 h1'.symm
      have hcases : ∀ {xs : List (ℕ × ℕ × ℕ)}, xs.Pairwise (fun a b => edgesDisjoint a b = true) →
          ∀ {a b}, a ∈ xs → b ∈ xs → a ≠ b → (b.1, b.2.1) ≠ (a.2.1, a.1) := by
        intro xs hxs
        induction hxs with
        | nil => intro _ _ ha; cases ha
        | @cons x xs hx _ ih =>
          intro a b ha hb hab
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd rfl hab
            · exact hrel (hx b hb')
          · rcases List.mem_cons.mp hb with rfl | hb'
            · intro h
              obtain ⟨h1', h2'⟩ := Prod.mk.inj h
              exact hrel (hx a ha') (Prod.ext h2'.symm h1'.symm)
            · exact ih ha' hb' hab
      exact hcases hpw he he' hne heq
  · rintro ⟨⟨hnodup, hedge⟩, hlen, hcust⟩
    refine ⟨⟨⟨?_, ?_⟩, hlen⟩, fun c hc => ⟨(hcust c hc).1.ne', (hcust c hc).2.ne'⟩⟩
    · rw [List.Nodup, List.pairwise_map] at hnodup
      have hrev : ∀ {xs : List (ℕ × ℕ × ℕ)},
          xs.Pairwise (fun a b => (a.1, a.2.1) ≠ (b.1, b.2.1)) →
          (∀ a ∈ xs, (a.2.1, a.1) ∉ xs.map fun e => (e.1, e.2.1)) →
          xs.Pairwise (fun a b => edgesDisjoint a b = true) := by
        intro xs hnd hr
        induction hnd with
        | nil => exact .nil
        | @cons x xs hx _ ih =>
          refine List.Pairwise.cons (fun y hy => ?_) (ih fun a ha hmem =>
            hr a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hmem))
          have h1 := hx y hy
          have h2 : (y.1, y.2.1) ≠ (x.2.1, x.1) := fun h =>
            hr x (List.mem_cons_self ..)
              (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, h⟩))
          simp only [edgesDisjoint, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not]
          refine ⟨?_, ?_⟩
          · by_contra h; push Not at h; exact h1 (Prod.ext h.1 h.2)
          · by_contra h; push Not at h; exact h2 (Prod.ext h.2.symm h.1.symm)
      exact hrev hnodup fun a ha => (hedge a ha).2.2.2
    · intro e he
      have hb := hedge e he
      exact ⟨⟨hb.1, hb.2.1⟩, hb.2.2.1⟩

/-- Facility check: either a vertex point `(a, a, 0, 0, den)` with `a < n` and `0 < den`, or an
edge point `(a, b, d, num, den)` on an edge `{a, b}` of length `d` with `0 < den` and
`num ≤ den * d`. -/
private def facOk (n : ℕ) (edges : List (ℕ × ℕ × ℕ)) (f : FacCert) : Bool :=
  let (fa, fb, d, num, den) := f
  !decide (den = 0) &&
    ((decide (fa < n) && decide (fa = fb) && decide (d = 0) && decide (num = 0)) ||
      (hasEdge edges fa fb d && !decide (den * d < num)))

/-- Walk chain check: starts at `cur`, steps connect end-to-end, ends at `target`. -/
private def chainOk (cur target : ℕ) : List WalkStep → Bool
  | [] => decide (cur = target)
  | (u, w, _) :: rest => decide (cur = u) && chainOk w target rest

/-- Total length of a walk certificate. -/
private def stepsLen (walk : List WalkStep) : ℕ :=
  (walk.map fun s => s.2.2).sum

/-- Coverage check for one customer `c = (w, a, b)` against its record
`r = (v, cov, j, side, walk)`. -/
private def covOk (edges : List (ℕ × ℕ × ℕ)) (F : List FacCert)
    (c : ℕ × ℕ × ℕ) (r : CovCert) : Bool :=
  let (v, cov, j, side, walk) := r
  if !cov then true
  else
    decide (j < F.length) &&
      let (fa, fb, d, num, den) := F.getD j (0, 0, 0, 0, 1)
      let endpt := if side then fb else fa
      chainOk v endpt walk && walk.all (fun s => hasEdge edges s.1 s.2.1 s.2.2) &&
        let L := stepsLen walk
        if side then
          decide ((L + d) * den * c.2.2 < c.2.1 * den + num * c.2.2)
        else
          decide ((L * den + num) * c.2.2 < c.2.1 * den)

/-- Check that the first components of `covs` are `k, k + 1, …`. -/
private def seqFrom : ℕ → List CovCert → Bool
  | _, [] => true
  | k, r :: rs => decide (r.1 = k) && seqFrom (k + 1) rs

private theorem seqFrom_iff : ∀ (k : ℕ) (rs : List CovCert),
    seqFrom k rs = true ↔ ∀ m (hm : m < rs.length), rs[m].1 = k + m
  | k, [] => by simp [seqFrom]
  | k, r :: rs => by
    simp only [seqFrom, Bool.and_eq_true, decide_eq_true_eq, seqFrom_iff (k + 1) rs]
    constructor
    · rintro ⟨hr, hrest⟩ m hm
      cases m with
      | zero => simpa using hr
      | succ m =>
        have := hrest m (by simpa using hm)
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using this
    · intro h
      refine ⟨by have h0 := h 0 (by simp); simpa using h0, fun m hm => ?_⟩
      have := h (m + 1) (by simpa using hm)
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using this

/-- Total gain of customers marked covered in lockstep lists. -/
private def coveredGain : List (ℕ × ℕ × ℕ) → List CovCert → ℕ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, r :: rs => (if r.2.1 then c.1 else 0) + coveredGain cs rs

/-- Full decoded certificate check. -/
private def check (i : MaximumCoverageLocationInstance) (cert : Certificate) : Bool :=
  let (F, covs) := cert
  wellFormedBool i && !decide (i.2.2.2.1 < F.length) &&
    F.all (facOk i.1 i.2.1) &&
    decide (i.2.2.1.length = covs.length) &&
    seqFrom 0 covs &&
    (i.2.2.1.zip covs).all (fun p => covOk i.2.1 F p.1 p.2) &&
    !decide (coveredGain i.2.2.1 covs < i.2.2.2.2)

/-! ### Graph and edge-length lemmas under `WellFormed` -/

private theorem edgeLength_eq_of_mem {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    {u v : Fin i.1} {l : ℕ}
    (h : (u.val, v.val, l) ∈ i.2.1 ∨ (v.val, u.val, l) ∈ i.2.1) :
    edgeLength i s(u, v) = l := by
  have huniq : ∀ e ∈ i.2.1, s(u, v).map Fin.val = s(e.1, e.2.1) → e.2.2 = l := by
    rintro ⟨e1, e2, e3⟩ he hsym
    have hcases : (e1 = u.val ∧ e2 = v.val) ∨ (e1 = v.val ∧ e2 = u.val) := by
      simpa [Sym2.eq_iff] using hsym.symm
    have hnodup := hw.1.1
    have hanti := hw.1.2
    have heq_of_same : ∀ {a b l₁ l₂ : ℕ}, (a, b, l₁) ∈ i.2.1 → (a, b, l₂) ∈ i.2.1 → l₁ = l₂ := by
      intro a b l₁ l₂ h₁ h₂
      have : ∀ {xs : List (ℕ × ℕ × ℕ)}, (xs.map fun e => (e.1, e.2.1)).Nodup →
          (a, b, l₁) ∈ xs → (a, b, l₂) ∈ xs → l₁ = l₂ := by
        intro xs hnd
        induction xs with
        | nil => intro h1; cases h1
        | cons x xs ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd ⊢
          intro h1 h2
          rcases h1 with rfl | h1
          · rcases h2 with h2 | h2
            · exact (Prod.mk.inj (Prod.mk.inj h2).2).2.symm
            · exact absurd (List.mem_map.mpr ⟨_, h2, rfl⟩) hnd.1
          · rcases h2 with rfl | h2
            · exact absurd (List.mem_map.mpr ⟨_, h1, rfl⟩) hnd.1
            · exact ih hnd.2 h1 h2
      exact this hnodup h₁ h₂
    rcases h with h | h <;> rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq_of_same he h
    · exact absurd (List.mem_map.mpr ⟨(v.val, u.val, e3), he, rfl⟩) (hanti _ h).2.2.2
    · exact absurd (List.mem_map.mpr ⟨(u.val, v.val, e3), he, rfl⟩) (hanti _ h).2.2.2
    · exact heq_of_same he h
  unfold edgeLength
  cases hf : i.2.1.find? (fun e => decide (s(u, v).map Fin.val = s(e.1, e.2.1))) with
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hp := decide_eq_true_eq.mp (List.find?_some (p := fun e : ℕ × ℕ × ℕ =>
      decide (s(u, v).map Fin.val = s(e.1, e.2.1))) hf)
    simpa using huniq e he hp
  | none =>
    exfalso
    rcases h with h | h
    · have := List.find?_eq_none.mp hf (u.val, v.val, l) h
      simp at this
    · have := List.find?_eq_none.mp hf (v.val, u.val, l) h
      simp at this

private theorem edgeLength_self {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    (a : Fin i.1) : edgeLength i s(a, a) = 0 := by
  unfold edgeLength
  have hnone : i.2.1.find? (fun e => decide (s(a, a).map Fin.val = s(e.1, e.2.1))) = none := by
    rw [List.find?_eq_none]
    intro e he hdec
    have hsym := decide_eq_true_eq.mp hdec
    have hcases : (a.val = e.1 ∧ a.val = e.2.1) ∨ (a.val = e.2.1 ∧ a.val = e.1) := by
      simpa [Sym2.eq_iff] using hsym
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hw.1.2 e he).2.2.1 (h1.symm.trans h2)
    · exact (hw.1.2 e he).2.2.1 (h2.symm.trans h1)
  rw [hnone]
  rfl

private theorem hasEdge_iff {edges : List (ℕ × ℕ × ℕ)} {u w l : ℕ} :
    hasEdge edges u w l = true ↔ (u, w, l) ∈ edges ∨ (w, u, l) ∈ edges := by
  simp only [hasEdge, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(u, w, l), h, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨(w, u, l), h, Or.inr ⟨rfl, rfl⟩, rfl⟩

private theorem adj_of_mem_edges {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    {u v : Fin i.1} {l : ℕ}
    (h : (u.val, v.val, l) ∈ i.2.1 ∨ (v.val, u.val, l) ∈ i.2.1) :
    (Graph i).Adj u v := by
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1.map (fun e => (e.1, e.2.1)) ∨
    (v.val, u.val) ∈ i.2.1.map (fun e => (e.1, e.2.1)))
  rcases h with h | h
  · exact ⟨fun heq => (hw.1.2 _ h).2.2.1 (congrArg Fin.val heq),
      Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)⟩
  · exact ⟨fun heq => (hw.1.2 _ h).2.2.1 (congrArg Fin.val heq).symm,
      Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)⟩

private theorem mem_edges_of_adj {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    {u v : Fin i.1} (hadj : (Graph i).Adj u v) :
    (u.val, v.val, edgeLength i s(u, v)) ∈ i.2.1 ∨
      (v.val, u.val, edgeLength i s(u, v)) ∈ i.2.1 := by
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1.map (fun e => (e.1, e.2.1)) ∨
    (v.val, u.val) ∈ i.2.1.map (fun e => (e.1, e.2.1))) at hadj
  rcases hadj.2 with h | h
  · obtain ⟨⟨a, b, l⟩, hm, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [edgeLength_eq_of_mem hw (Or.inl hm)]
    exact Or.inl hm
  · obtain ⟨⟨a, b, l⟩, hm, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [edgeLength_eq_of_mem hw (Or.inr hm)]
    exact Or.inr hm

private theorem walk_of_chain {i : MaximumCoverageLocationInstance} (hw : WellFormed i) :
    ∀ (walk : List WalkStep) (u endpt : ℕ) (hu : u < i.1),
      chainOk u endpt walk = true →
      walk.all (fun s => hasEdge i.2.1 s.1 s.2.1 s.2.2) = true →
      ∃ (he : endpt < i.1) (W : (Graph i).Walk ⟨u, hu⟩ ⟨endpt, he⟩),
        walkLength i W = stepsLen walk
  | [], u, endpt, hu, hch, _ => by
    simp only [chainOk, decide_eq_true_eq] at hch
    subst hch
    exact ⟨hu, .nil, by simp [walkLength, stepsLen]⟩
  | (a, b, l) :: rest, u, endpt, hu, hch, hed => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
    simp only [List.all_cons, Bool.and_eq_true] at hed
    obtain ⟨rfl, hch'⟩ := hch
    have hmem := hasEdge_iff.mp hed.1
    have hb : b < i.1 := by
      rcases hmem with hm | hm
      · exact (hw.1.2 _ hm).2.1
      · exact (hw.1.2 _ hm).1
    obtain ⟨he, W, hW⟩ := walk_of_chain hw rest b endpt hb hch' hed.2
    have hadj : (Graph i).Adj ⟨u, hu⟩ ⟨b, hb⟩ := adj_of_mem_edges hw hmem
    refine ⟨he, .cons hadj W, ?_⟩
    simp only [walkLength, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      edgeLength_eq_of_mem (u := ⟨u, hu⟩) (v := ⟨b, hb⟩) hw hmem, stepsLen]
    rw [← walkLength, hW]; rfl

private theorem walkLength_append {i : MaximumCoverageLocationInstance} {u v w : Fin i.1}
    (W₁ : (Graph i).Walk u v) (W₂ : (Graph i).Walk v w) :
    walkLength i (W₁.append W₂) = walkLength i W₁ + walkLength i W₂ := by
  simp [walkLength]

/-- Shorten any walk to a simple path of length `< i.1` without increasing its total length. -/
private theorem walk_shorten {i : MaximumCoverageLocationInstance} {u v : Fin i.1}
    (W : (Graph i).Walk u v) :
    ∃ W' : (Graph i).Walk u v, W'.length < i.1 ∧ walkLength i W' ≤ walkLength i W := by
  have hnodup : ∀ {a b : Fin i.1} (W : (Graph i).Walk a b),
      ∃ W' : (Graph i).Walk a b, W'.support.Nodup ∧ walkLength i W' ≤ walkLength i W := by
    intro a b W
    induction W with
    | nil => exact ⟨.nil, by simp, le_rfl⟩
    | @cons a b c hadj W ih =>
      obtain ⟨W₁, hnd, hlen⟩ := ih
      by_cases ha : a ∈ W₁.support
      · let W₂ := W₁.dropUntil a ha
        have hspec := SimpleGraph.Walk.take_spec W₁ ha
        have hsup : W₁.support = (W₁.takeUntil a ha).support ++ W₂.support.tail := by
          rw [← SimpleGraph.Walk.support_append, hspec]
        have hnd₂ : W₂.support.Nodup := by
          have hsub : W₂.support.Sublist W₁.support := by
            cases hW₂ : W₂.support with
            | nil => exact absurd hW₂ (SimpleGraph.Walk.support_ne_nil W₂)
            | cons x xs =>
              have hhead : x = a := by
                have := SimpleGraph.Walk.head_support W₂
                simpa [hW₂] using this
              rcases hhead with rfl
              rw [hsup, hW₂]
              simp only [List.tail_cons]
              have hmem_take : x ∈ (W₁.takeUntil x ha).support :=
                SimpleGraph.Walk.end_mem_support _
              obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem_take
              rw [hl, List.append_assoc, List.cons_append]
              exact (List.Sublist.cons_cons x (List.sublist_append_right l₂ xs)).trans
                (List.sublist_append_right l₁ _)
          exact hnd.sublist hsub
        have hle₂ : walkLength i W₂ ≤ walkLength i (.cons hadj W) := by
          have hw1 : walkLength i W₁ = walkLength i (W₁.takeUntil a ha) + walkLength i W₂ := by
            rw [← walkLength_append, hspec]
          have hwcons : walkLength i (.cons hadj W) =
              edgeLength i s(a, b) + walkLength i W := by
            simp [walkLength]
          omega
        exact ⟨W₂, hnd₂, hle₂⟩
      · refine ⟨.cons hadj W₁, ?_, ?_⟩
        · simpa [SimpleGraph.Walk.support_cons, ha] using hnd
        · simp only [walkLength, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
          change edgeLength i s(a, b) + walkLength i W₁ ≤ edgeLength i s(a, b) + walkLength i W
          omega
  obtain ⟨W', hnd, hle⟩ := hnodup W
  have hcard : W'.support.length ≤ i.1 := by
    simpa [Fintype.card_fin] using hnd.length_le_card
  have hlen := SimpleGraph.Walk.length_support W'
  exact ⟨W', by omega, hle⟩

/-! ### Soundness of the decoded check -/

/-- Convert a valid facility certificate to a point of `Fin i.1 × Fin i.1 × ℝ`. -/
private noncomputable def facPoint (i : MaximumCoverageLocationInstance) (f : FacCert)
    (ha : f.1 < i.1) (hb : f.2.1 < i.1) : Fin i.1 × Fin i.1 × ℝ :=
  (⟨f.1, ha⟩, ⟨f.2.1, hb⟩, (f.2.2.2.1 : ℝ) / (f.2.2.2.2 : ℝ))

private theorem facOk_bounds {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    {f : FacCert} (hf : facOk i.1 i.2.1 f = true) :
    f.1 < i.1 ∧ f.2.1 < i.1 ∧ 0 < f.2.2.2.2 ∧
      ((f.1 = f.2.1 ∧ f.2.2.1 = 0 ∧ f.2.2.2.1 = 0) ∨
        ((f.1, f.2.1, f.2.2.1) ∈ i.2.1 ∨ (f.2.1, f.1, f.2.2.1) ∈ i.2.1) ∧
          f.2.2.2.1 ≤ f.2.2.2.2 * f.2.2.1) := by
  obtain ⟨fa, fb, d, num, den⟩ := f
  simp only [facOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, hasEdge_iff] at hf
  obtain ⟨hden, hcase⟩ := hf
  have hden' : 0 < den := Nat.pos_of_ne_zero hden
  rcases hcase with ⟨⟨⟨hfa, hab⟩, hd⟩, hnum⟩ | ⟨hmem, hle⟩
  · subst hab
    exact ⟨hfa, hfa, hden', Or.inl ⟨rfl, hd, hnum⟩⟩
  · have ⟨hfa, hfb⟩ : fa < i.1 ∧ fb < i.1 := by
      rcases hmem with hm | hm
      · exact ⟨(hw.1.2 _ hm).1, (hw.1.2 _ hm).2.1⟩
      · exact ⟨(hw.1.2 _ hm).2.1, (hw.1.2 _ hm).1⟩
    exact ⟨hfa, hfb, hden', Or.inr ⟨hmem, Nat.le_of_not_lt hle⟩⟩

private theorem facPoint_onGraph {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    {f : FacCert} (hf : facOk i.1 i.2.1 f = true) :
    let hb := facOk_bounds hw hf
    OnGraph i (facPoint i f hb.1 hb.2.1) ∧
      edgeLength i s(⟨f.1, hb.1⟩, ⟨f.2.1, hb.2.1⟩) = f.2.2.1 := by
  intro hb
  obtain ⟨hfa, hfb, hden, hcase⟩ := hb
  rcases hcase with ⟨hab, hd, hnum⟩ | ⟨hmem, hle⟩
  · refine ⟨Or.inl ⟨Fin.ext hab, ?_⟩, ?_⟩
    · simp [facPoint, hnum]
    · have hfeq : (⟨f.1, hfa⟩ : Fin i.1) = ⟨f.2.1, hfb⟩ := Fin.ext hab
      rw [hfeq, edgeLength_self hw, hd]
  · have hel : edgeLength i s(⟨f.1, hfa⟩, ⟨f.2.1, hfb⟩) = f.2.2.1 :=
      edgeLength_eq_of_mem hw hmem
    refine ⟨Or.inr ⟨adj_of_mem_edges hw hmem, ?_, ?_⟩, hel⟩
    · simp only [facPoint]
      positivity
    · simp only [facPoint, hel]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hden)]
      exact_mod_cast (show f.2.2.2.1 ≤ f.2.2.1 * f.2.2.2.2 by rw [mul_comm]; exact hle)

private theorem coveredGain_eq_sum {n : ℕ} {cs : List (ℕ × ℕ × ℕ)} {rs : List CovCert}
    (hcs : cs.length = n) (hrs : cs.length = rs.length) :
    coveredGain cs rs =
      ∑ v : Fin n, if (rs.get ⟨v.val, by omega⟩).2.1 then (cs.get ⟨v.val, by omega⟩).1 else 0 := by
  subst hcs
  induction cs generalizing rs with
  | nil =>
    cases rs with
    | nil => simp [coveredGain]
    | cons _ _ => simp at hrs
  | cons c cs ih =>
    cases rs with
    | nil => simp at hrs
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hrs
      rw [coveredGain, ih hrs]
      simp only [List.length_cons, Fin.sum_univ_succ]
      rfl

/-- **Soundness.** A passing certificate witnesses well-formedness and feasibility. -/
private theorem check_sound {i : MaximumCoverageLocationInstance} {cert : Certificate}
    (h : check i cert = true) : WellFormed i ∧ MaximumCoverageLocationFeasible i := by
  classical
  obtain ⟨F, covs⟩ := cert
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hwfB, hpF⟩, hFok⟩, hlen⟩, hseq⟩, hcov⟩, hgain⟩ := h
  have hw : WellFormed i := (wellFormedBool_iff i).mp hwfB
  have hclen : i.2.2.1.length = i.1 := hw.2.1
  have hFcard : F.length ≤ i.2.2.2.1 := Nat.le_of_not_lt hpF
  have hWle : i.2.2.2.2 ≤ coveredGain i.2.2.1 covs := Nat.le_of_not_lt hgain
  have hseq' := (seqFrom_iff 0 covs).mp hseq
  -- Build the finite set `P` of points on `G` from `F`.
  let ptOf : Fin F.length → Fin i.1 × Fin i.1 × ℝ := fun j =>
    let hb := facOk_bounds hw (hFok (F[j]) (List.getElem_mem j.isLt))
    facPoint i (F[j]) hb.1 hb.2.1
  let P : Finset (Fin i.1 × Fin i.1 × ℝ) := Finset.univ.image ptOf
  refine ⟨hw, P, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simpa using hFcard)
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact (facPoint_onGraph hw (hFok (F[j]) (List.getElem_mem j.isLt))).1
  · have hcov_imp : ∀ v : Fin i.1,
        (covs.get ⟨v.val, by omega⟩).2.1 = true →
        ∃ x ∈ P, DistLT i v x (radius i v) := by
      intro v hv
      have hv_cust : v.val < i.2.2.1.length := by omega
      have hv_cov : v.val < covs.length := by omega
      have hzip : (i.2.2.1[v.val], covs[v.val]) ∈ i.2.2.1.zip covs := by
        rw [List.mem_iff_getElem]
        exact ⟨v.val, by simp [hv_cust, hv_cov], by simp⟩
      have hc := hcov _ hzip
      have hv_id : covs[v.val].1 = v.val := by simpa using hseq' v.val hv_cov
      rcases hrv : covs[v.val] with ⟨r_v, r_cov, j, side, walk⟩
      simp only [List.get_eq_getElem, hrv] at hv
      rw [hrv] at hv_id hc
      dsimp only at hv_id hv hc
      subst hv_id
      simp only [covOk, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hc
      obtain ⟨hj, ⟨hch, hsteps⟩, hineq⟩ := hc
      let f := F[j]
      have hfok := hFok f (List.getElem_mem hj)
      have hfb := facOk_bounds hw hfok
      have hfg := facPoint_onGraph hw hfok
      have hgetF : F.getD j (0, 0, 0, 0, 1) = f := List.getD_eq_getElem _ _ hj
      rw [hgetF] at hch hineq
      have hcb := hw.2.2 (i.2.2.1[v.val]) (List.getElem_mem hv_cust)
      have hrad : radius i v =
          ((i.2.2.1[v.val]).2.1 : ℝ) / ((i.2.2.1[v.val]).2.2 : ℝ) := by
        simp [radius, List.getElem?_eq_getElem hv_cust]
      refine ⟨ptOf ⟨j, hj⟩, Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hrad]
      have hden_pos : (0 : ℝ) < (f.2.2.2.2 : ℝ) := Nat.cast_pos.mpr hfb.2.2.1
      have hbv_pos : (0 : ℝ) < ((i.2.2.1[v.val]).2.2 : ℝ) := Nat.cast_pos.mpr hcb.2
      have hfe : F[(⟨j, hj⟩ : Fin F.length)] = f := rfl
      cases side with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hch hineq
        obtain ⟨he, W, hW⟩ := walk_of_chain hw walk v.val f.1 v.isLt hch hsteps
        refine Or.inl ⟨W, ?_⟩
        simp only [ptOf, facPoint, hW, hfe]
        have hmul : (((stepsLen walk : ℝ) * f.2.2.2.2 + f.2.2.2.1) * (i.2.2.1[v.val]).2.2) <
            ((i.2.2.1[v.val]).2.1 : ℝ) * f.2.2.2.2 := by
          exact_mod_cast hineq
        have hprod_pos : (0 : ℝ) < (f.2.2.2.2 : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ) :=
          mul_pos hden_pos hbv_pos
        rw [← sub_pos] at hmul ⊢
        have heq : ((i.2.2.1[v.val]).2.1 : ℝ) / ((i.2.2.1[v.val]).2.2 : ℝ) -
            ((stepsLen walk : ℝ) + (f.2.2.2.1 : ℝ) / (f.2.2.2.2 : ℝ)) =
            (((i.2.2.1[v.val]).2.1 : ℝ) * f.2.2.2.2 -
              ((stepsLen walk : ℝ) * f.2.2.2.2 + f.2.2.2.1) * (i.2.2.1[v.val]).2.2) /
            ((f.2.2.2.2 : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) := by
          field_simp
        rw [heq]
        exact div_pos hmul hprod_pos
      | true =>
        simp only [↓reduceIte, decide_eq_true_eq] at hch hineq
        obtain ⟨he, W, hW⟩ := walk_of_chain hw walk v.val f.2.1 v.isLt hch hsteps
        refine Or.inr ⟨W, ?_⟩
        simp only [ptOf, facPoint, hW, hfe]
        rw [hfg.2]
        have hmul : (((stepsLen walk : ℝ) + f.2.2.1) * f.2.2.2.2 * (i.2.2.1[v.val]).2.2) <
            ((i.2.2.1[v.val]).2.1 : ℝ) * f.2.2.2.2 + (f.2.2.2.1 : ℝ) * (i.2.2.1[v.val]).2.2 := by
          exact_mod_cast hineq
        have hprod_pos : (0 : ℝ) < (f.2.2.2.2 : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ) :=
          mul_pos hden_pos hbv_pos
        rw [← sub_pos] at hmul ⊢
        have heq : ((i.2.2.1[v.val]).2.1 : ℝ) / ((i.2.2.1[v.val]).2.2 : ℝ) -
            ((stepsLen walk : ℝ) + ((f.2.2.1 : ℝ) - (f.2.2.2.1 : ℝ) / (f.2.2.2.2 : ℝ))) =
            (((i.2.2.1[v.val]).2.1 : ℝ) * f.2.2.2.2 + (f.2.2.2.1 : ℝ) * (i.2.2.1[v.val]).2.2 -
              ((stepsLen walk : ℝ) + f.2.2.1) * f.2.2.2.2 * (i.2.2.1[v.val]).2.2) /
            ((f.2.2.2.2 : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) := by
          field_simp; ring
        rw [heq]
        exact div_pos hmul hprod_pos
    calc i.2.2.2.2 ≤ coveredGain i.2.2.1 covs := hWle
      _ = ∑ v : Fin i.1,
            if (covs.get ⟨v.val, by omega⟩).2.1 then
              (i.2.2.1.get ⟨v.val, by omega⟩).1
            else 0 := coveredGain_eq_sum hclen hlen
      _ ≤ ∑ v with ∃ x ∈ P, DistLT i v x (radius i v), gain i v := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun v _ => ?_
        have hv_cust : v.val < i.2.2.1.length := by omega
        have hgv : gain i v = (i.2.2.1.get ⟨v.val, hv_cust⟩).1 := by
          simp [gain, List.getElem?_eq_getElem hv_cust]
        by_cases hc : (covs.get ⟨v.val, by omega⟩).2.1 = true
        · rw [ite_eq_left hc, ite_eq_left (hcov_imp v hc), hgv]
        · rw [ite_eq_right hc]; exact Nat.zero_le _

/-! ### Rationalization of facility locations and completeness -/

/-- Convert a walk in `Graph i` to a list of edge steps. -/
private def walkToSteps (i : MaximumCoverageLocationInstance) :
    ∀ {u v : Fin i.1}, (Graph i).Walk u v → List WalkStep
  | _, _, .nil => []
  | u, _, .cons (v := w) _ rest => (u.val, w.val, edgeLength i s(u, w)) :: walkToSteps i rest

private theorem walkToSteps_length (i : MaximumCoverageLocationInstance) {u v : Fin i.1}
    (W : (Graph i).Walk u v) : (walkToSteps i W).length = W.length := by
  induction W with
  | nil => rfl
  | cons _ _ ih => simp [walkToSteps, ih]

private theorem stepsLen_walkToSteps (i : MaximumCoverageLocationInstance) {u v : Fin i.1}
    (W : (Graph i).Walk u v) : stepsLen (walkToSteps i W) = walkLength i W := by
  induction W with
  | nil => simp [walkToSteps, stepsLen, walkLength]
  | cons _ _ ih =>
    simp only [walkToSteps, stepsLen, List.map_cons, List.sum_cons, walkLength,
      SimpleGraph.Walk.edges_cons] at ih ⊢
    omega

private theorem chainOk_walkToSteps (i : MaximumCoverageLocationInstance) {u v : Fin i.1}
    (W : (Graph i).Walk u v) : chainOk u.val v.val (walkToSteps i W) = true := by
  induction W with
  | nil => simp [walkToSteps, chainOk]
  | cons _ _ ih => simp [walkToSteps, chainOk, ih]

private theorem hasEdge_walkToSteps {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    {u v : Fin i.1} (W : (Graph i).Walk u v) :
    ∀ s ∈ walkToSteps i W, hasEdge i.2.1 s.1 s.2.1 s.2.2 = true := by
  induction W with
  | nil => simp [walkToSteps]
  | cons hadj _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hasEdge_iff.mpr (mem_edges_of_adj hw hadj)
    · exact ih s hs

/-- Any point `x` on `G` can be replaced by a rational facility certificate `f` covering every
customer `x` covers, with `den = 1` or `den = 2 * b₁ * b₂` for two customer denominators `b₁` and
`b₂`. -/
private theorem rational_facility {i : MaximumCoverageLocationInstance} (hw : WellFormed i)
    {x : Fin i.1 × Fin i.1 × ℝ} (hx : OnGraph i x) :
    ∃ f : FacCert, facOk i.1 i.2.1 f = true ∧
      (f.2.2.2.2 = 1 ∨ ∃ c₁ ∈ i.2.2.1, ∃ c₂ ∈ i.2.2.1, f.2.2.2.2 = 2 * c₁.2.2 * c₂.2.2) ∧
      (f.2.2.1 = 0 ∨ ∃ e ∈ i.2.1, f.2.2.1 = e.2.2) ∧
      f.2.2.2.1 ≤ f.2.2.2.2 * f.2.2.1 ∧
      ∀ v : Fin i.1, DistLT i v x (radius i v) →
        ∃ (side : Bool) (walk : List WalkStep),
          walk.length < i.1 ∧
          chainOk v.val (if side then f.2.1 else f.1) walk = true ∧
          walk.all (fun s => hasEdge i.2.1 s.1 s.2.1 s.2.2) = true ∧
          (let c := i.2.2.1.getD v.val (0, 0, 1)
           if side then
             (stepsLen walk + f.2.2.1) * f.2.2.2.2 * c.2.2 < c.2.1 * f.2.2.2.2 + f.2.2.2.1 * c.2.2
           else
             (stepsLen walk * f.2.2.2.2 + f.2.2.2.1) * c.2.2 < c.2.1 * f.2.2.2.2) := by
  classical
  obtain ⟨a, b, t⟩ := x
  dsimp only [OnGraph] at hx
  rcases hx with ⟨hab, ht⟩ | ⟨hadj, ht0, htd⟩
  · subst hab ht
    refine ⟨(a.val, a.val, 0, 0, 1), ?_, Or.inl rfl, Or.inl rfl, by simp, fun v hv => ?_⟩
    · simp [facOk, a.isLt]
    · have hwlk : ∃ W : (Graph i).Walk v a, (walkLength i W : ℝ) < radius i v := by
        rcases hv with ⟨W, hW⟩ | ⟨W, hW⟩
        · exact ⟨W, by simpa using hW⟩
        · exact ⟨W, by simpa [edgeLength_self hw] using hW⟩
      obtain ⟨W₀, hW₀⟩ := hwlk
      obtain ⟨W, hWlen, hWle⟩ := walk_shorten W₀
      have hWlt : (walkLength i W : ℝ) < radius i v :=
        lt_of_le_of_lt (Nat.cast_le.mpr hWle) hW₀
      have hv_cust : v.val < i.2.2.1.length := by rw [hw.2.1]; exact v.isLt
      have hcb := hw.2.2 (i.2.2.1[v.val]) (List.getElem_mem hv_cust)
      have hc_eq : i.2.2.1.getD v.val (0, 0, 1) = i.2.2.1[v.val] :=
        List.getD_eq_getElem _ _ hv_cust
      refine ⟨false, walkToSteps i W, by rwa [walkToSteps_length],
        chainOk_walkToSteps i W, List.all_eq_true.mpr (hasEdge_walkToSteps hw W), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, stepsLen_walkToSteps, mul_one, add_zero, hc_eq]
      have hbv_pos : (0 : ℝ) < ((i.2.2.1[v.val]).2.2 : ℝ) := Nat.cast_pos.mpr hcb.2
      simp only [radius, hc_eq] at hWlt
      rw [lt_div_iff₀ hbv_pos] at hWlt
      exact_mod_cast hWlt
  · -- Edge point `(a, b, t)` with `0 ≤ t ≤ d = edgeLength i s(a, b)`.
    set d := edgeLength i s(a, b)
    have hmem_e := mem_edges_of_adj hw hadj
    have hd_mem : ∃ e ∈ i.2.1, d = e.2.2 := by
      rcases hmem_e with hm | hm
      · exact ⟨(a.val, b.val, d), hm, rfl⟩
      · exact ⟨(b.val, a.val, d), hm, rfl⟩
    -- Partition covered vertices into left-covered `L` and right-covered `R`.
    let L : Finset (Fin i.1) :=
      Finset.univ.filter fun v => ∃ W : (Graph i).Walk v a, (walkLength i W : ℝ) + t < radius i v
    let R : Finset (Fin i.1) :=
      Finset.univ.filter fun v =>
        ∃ W : (Graph i).Walk v b, (walkLength i W : ℝ) + ((d : ℝ) - t) < radius i v
    have hWL : ∀ v ∈ L, ∃ W : (Graph i).Walk v a,
        W.length < i.1 ∧ (walkLength i W : ℝ) + t < radius i v := by
      intro v hv
      obtain ⟨W₀, hW₀⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨W, hlen, hle⟩ := walk_shorten W₀
      have hcast : (walkLength i W : ℝ) ≤ walkLength i W₀ := Nat.cast_le.mpr hle
      exact ⟨W, hlen, by linarith⟩
    have hWR : ∀ v ∈ R, ∃ W : (Graph i).Walk v b,
        W.length < i.1 ∧ (walkLength i W : ℝ) + ((d : ℝ) - t) < radius i v := by
      intro v hv
      obtain ⟨W₀, hW₀⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨W, hlen, hle⟩ := walk_shorten W₀
      have hcast : (walkLength i W : ℝ) ≤ walkLength i W₀ := Nat.cast_le.mpr hle
      exact ⟨W, hlen, by linarith⟩
    let kL : Fin i.1 → ℕ := fun v =>
      if hv : v ∈ L then walkLength i (Classical.choose (hWL v hv)) else 0
    let kR : Fin i.1 → ℕ := fun v =>
      if hv : v ∈ R then walkLength i (Classical.choose (hWR v hv)) else 0
    let U : Fin i.1 → ℝ := fun v => radius i v - (kL v : ℝ)
    let Lo : Fin i.1 → ℝ := fun v => (d : ℝ) + (kR v : ℝ) - radius i v
    have ht_lt_U : ∀ v ∈ L, t < U v := by
      intro v hv
      have hspec := (Classical.choose_spec (hWL v hv)).2
      simp only [U, kL, dite_eq_left hv]
      linarith
    have hLo_lt_t : ∀ v ∈ R, Lo v < t := by
      intro v hv
      have hspec := (Classical.choose_spec (hWR v hv)).2
      simp only [Lo, kR, dite_eq_left hv]
      linarith
    -- Helper: once we pick `num, den` with `0 < den`, `num ≤ den * d`, and `t' = num / den`
    -- satisfying `∀ v ∈ L, t' < U v` and `∀ v ∈ R, Lo v < t'`, we get the conclusion.
    have finish : ∀ (num den : ℕ), 0 < den → num ≤ den * d →
        (den = 1 ∨ ∃ c₁ ∈ i.2.2.1, ∃ c₂ ∈ i.2.2.1, den = 2 * c₁.2.2 * c₂.2.2) →
        (∀ v ∈ L, (num : ℝ) / (den : ℝ) < U v) →
        (∀ v ∈ R, Lo v < (num : ℝ) / (den : ℝ)) →
        ∃ f : FacCert, facOk i.1 i.2.1 f = true ∧
          (f.2.2.2.2 = 1 ∨ ∃ c₁ ∈ i.2.2.1, ∃ c₂ ∈ i.2.2.1, f.2.2.2.2 = 2 * c₁.2.2 * c₂.2.2) ∧
          (f.2.2.1 = 0 ∨ ∃ e ∈ i.2.1, f.2.2.1 = e.2.2) ∧
          f.2.2.2.1 ≤ f.2.2.2.2 * f.2.2.1 ∧
          ∀ v : Fin i.1, DistLT i v (a, b, t) (radius i v) →
            ∃ (side : Bool) (walk : List WalkStep),
              walk.length < i.1 ∧
              chainOk v.val (if side then f.2.1 else f.1) walk = true ∧
              walk.all (fun s => hasEdge i.2.1 s.1 s.2.1 s.2.2) = true ∧
              (let c := i.2.2.1.getD v.val (0, 0, 1)
               if side then
                 (stepsLen walk + f.2.2.1) * f.2.2.2.2 * c.2.2 <
                   c.2.1 * f.2.2.2.2 + f.2.2.2.1 * c.2.2
               else
                 (stepsLen walk * f.2.2.2.2 + f.2.2.2.1) * c.2.2 < c.2.1 * f.2.2.2.2) := by
      intro num den hden hle hden_form hU hLo
      refine ⟨(a.val, b.val, d, num, den), ?_, hden_form, Or.inr hd_mem, hle, fun v hv => ?_⟩
      · simp only [facOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, hasEdge_iff]
        exact ⟨hden.ne', Or.inr ⟨hmem_e, not_lt.mpr hle⟩⟩
      · have hv_cust : v.val < i.2.2.1.length := by rw [hw.2.1]; exact v.isLt
        have hcb := hw.2.2 (i.2.2.1[v.val]) (List.getElem_mem hv_cust)
        have hc_eq : i.2.2.1.getD v.val (0, 0, 1) = i.2.2.1[v.val] :=
          List.getD_eq_getElem _ _ hv_cust
        have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
        have hbv_pos : (0 : ℝ) < ((i.2.2.1[v.val]).2.2 : ℝ) := Nat.cast_pos.mpr hcb.2
        rcases hv with hL_ex | hR_ex
        · have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_ex⟩
          let W := Classical.choose (hWL v hvL)
          have hWlen := (Classical.choose_spec (hWL v hvL)).1
          have hlt := hU v hvL
          have hkL : kL v = walkLength i W := by simp [kL, dite_eq_left hvL, W]
          simp only [U, hkL, radius, hc_eq] at hlt
          refine ⟨false, walkToSteps i W, by rwa [walkToSteps_length],
            chainOk_walkToSteps i W, List.all_eq_true.mpr (hasEdge_walkToSteps hw W), ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, stepsLen_walkToSteps, hc_eq]
          have h1 : ((walkLength i W : ℝ) + (num : ℝ) / (den : ℝ)) *
              ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) <
              (((i.2.2.1[v.val]).2.1 : ℝ) / ((i.2.2.1[v.val]).2.2 : ℝ)) *
              ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) :=
            mul_lt_mul_of_pos_right (by linarith) (mul_pos hden_pos hbv_pos)
          have h2 : (((walkLength i W : ℝ) * den + num) * (i.2.2.1[v.val]).2.2) <
              ((i.2.2.1[v.val]).2.1 : ℝ) * den := by
            have hlhs : ((walkLength i W : ℝ) + (num : ℝ) / (den : ℝ)) *
                ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) =
                ((walkLength i W : ℝ) * den + num) * (i.2.2.1[v.val]).2.2 := by
              field_simp
            have hrhs : (((i.2.2.1[v.val]).2.1 : ℝ) / ((i.2.2.1[v.val]).2.2 : ℝ)) *
                ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) =
                ((i.2.2.1[v.val]).2.1 : ℝ) * den := by
              field_simp
            linarith
          exact_mod_cast h2
        · have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_ex⟩
          let W := Classical.choose (hWR v hvR)
          have hWlen := (Classical.choose_spec (hWR v hvR)).1
          have hlt := hLo v hvR
          have hkR : kR v = walkLength i W := by simp [kR, dite_eq_left hvR, W]
          simp only [Lo, hkR, radius, hc_eq] at hlt
          refine ⟨true, walkToSteps i W, by rwa [walkToSteps_length],
            chainOk_walkToSteps i W, List.all_eq_true.mpr (hasEdge_walkToSteps hw W), ?_⟩
          simp only [↓reduceIte, stepsLen_walkToSteps, hc_eq]
          have h1 : ((walkLength i W : ℝ) + (d : ℝ)) *
              ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) <
              (((i.2.2.1[v.val]).2.1 : ℝ) / ((i.2.2.1[v.val]).2.2 : ℝ) +
                (num : ℝ) / (den : ℝ)) *
              ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) :=
            mul_lt_mul_of_pos_right (by linarith) (mul_pos hden_pos hbv_pos)
          have h2 : (((walkLength i W : ℝ) + d) * den * (i.2.2.1[v.val]).2.2) <
              ((i.2.2.1[v.val]).2.1 : ℝ) * den + (num : ℝ) * (i.2.2.1[v.val]).2.2 := by
            have hlhs : ((walkLength i W : ℝ) + (d : ℝ)) *
                ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) =
                ((walkLength i W : ℝ) + d) * den * (i.2.2.1[v.val]).2.2 := by
              ring
            have hrhs : (((i.2.2.1[v.val]).2.1 : ℝ) / ((i.2.2.1[v.val]).2.2 : ℝ) +
                (num : ℝ) / (den : ℝ)) *
                ((den : ℝ) * ((i.2.2.1[v.val]).2.2 : ℝ)) =
                ((i.2.2.1[v.val]).2.1 : ℝ) * den + (num : ℝ) * (i.2.2.1[v.val]).2.2 := by
              field_simp
            linarith
          exact_mod_cast h2
    -- Three geometric cases for the open interval `(max Lo, min U) ∩ [0, d]`.
    by_cases hA : ∀ v ∈ R, Lo v < 0
    · exact finish 0 1 Nat.one_pos (Nat.zero_le _) (Or.inl rfl)
        (fun v hv => by simp; linarith [ht_lt_U v hv])
        (fun v hv => by simpa using hA v hv)
    · by_cases hB : ∀ v ∈ L, (d : ℝ) < U v
      · exact finish d 1 Nat.one_pos (by simp) (Or.inl rfl)
          (fun v hv => by simpa using hB v hv)
          (fun v hv => by simp; linarith [hLo_lt_t v hv])
      · push Not at hA hB
        obtain ⟨vR₀, hvR₀, hlo0⟩ := hA
        obtain ⟨vL₀, hvL₀, hhi0⟩ := hB
        obtain ⟨vR, hvR, hmax⟩ := Finset.exists_max_image R Lo ⟨vR₀, hvR₀⟩
        obtain ⟨vL, hvL, hmin⟩ := Finset.exists_min_image L U ⟨vL₀, hvL₀⟩
        have hLo_nn : 0 ≤ Lo vR := le_trans hlo0 (hmax vR₀ hvR₀)
        have hU_le_d : U vL ≤ (d : ℝ) := le_trans (hmin vL₀ hvL₀) hhi0
        have hLo_lt_U : Lo vR < U vL := lt_trans (hLo_lt_t vR hvR) (ht_lt_U vL hvL)
        have hvR_cust : vR.val < i.2.2.1.length := by rw [hw.2.1]; exact vR.isLt
        have hvL_cust : vL.val < i.2.2.1.length := by rw [hw.2.1]; exact vL.isLt
        let cR := i.2.2.1[vR.val]
        let cL := i.2.2.1[vL.val]
        have hcR_mem : cR ∈ i.2.2.1 := List.getElem_mem hvR_cust
        have hcL_mem : cL ∈ i.2.2.1 := List.getElem_mem hvL_cust
        have hcR_pos := hw.2.2 cR hcR_mem
        have hcL_pos := hw.2.2 cL hcL_mem
        have hbR_pos : (0 : ℝ) < (cR.2.2 : ℝ) := Nat.cast_pos.mpr hcR_pos.2
        have hbL_pos : (0 : ℝ) < (cL.2.2 : ℝ) := Nat.cast_pos.mpr hcL_pos.2
        have hradR : radius i vR = (cR.2.1 : ℝ) / (cR.2.2 : ℝ) := by
          simp [radius, cR, List.getElem?_eq_getElem hvR_cust]
        have hradL : radius i vL = (cL.2.1 : ℝ) / (cL.2.2 : ℝ) := by
          simp [radius, cL, List.getElem?_eq_getElem hvL_cust]
        have hsubR : cR.2.1 ≤ (d + kR vR) * cR.2.2 := by
          have h1 : (cR.2.1 : ℝ) / (cR.2.2 : ℝ) ≤ (d : ℝ) + (kR vR : ℝ) := by
            simp only [Lo, hradR] at hLo_nn; linarith
          rw [div_le_iff₀ hbR_pos] at h1
          exact_mod_cast h1
        have hsubL : kL vL * cL.2.2 ≤ cL.2.1 := by
          have h1 : (kL vL : ℝ) ≤ (cL.2.1 : ℝ) / (cL.2.2 : ℝ) := by
            simp only [U, hradL] at hLo_lt_U; linarith
          rw [le_div_iff₀ hbL_pos] at h1
          exact_mod_cast h1
        let pR : ℕ := (d + kR vR) * cR.2.2 - cR.2.1
        let pL : ℕ := cL.2.1 - kL vL * cL.2.2
        let den : ℕ := 2 * cR.2.2 * cL.2.2
        let num : ℕ := pR * cL.2.2 + pL * cR.2.2
        have hden_pos : 0 < den := by positivity [hcR_pos.2, hcL_pos.2]
        have hmid : (num : ℝ) / (den : ℝ) = (Lo vR + U vL) / 2 := by
          have hpR : (pR : ℝ) = ((d : ℝ) + (kR vR : ℝ)) * (cR.2.2 : ℝ) - (cR.2.1 : ℝ) := by
            dsimp only [pR]
            rw [Nat.cast_sub hsubR]
            push_cast
            ring
          have hpL : (pL : ℝ) = (cL.2.1 : ℝ) - (kL vL : ℝ) * (cL.2.2 : ℝ) := by
            dsimp only [pL]
            rw [Nat.cast_sub hsubL]
            push_cast
            ring
          simp only [num, den, Lo, U, hradR, hradL]
          push_cast
          rw [hpR, hpL]
          field_simp
        have hle_d : num ≤ den * d := by
          have h1 : (num : ℝ) / (den : ℝ) ≤ (d : ℝ) := by rw [hmid]; linarith
          rw [div_le_iff₀ (Nat.cast_pos.mpr hden_pos)] at h1
          exact_mod_cast (show (num : ℝ) ≤ (den : ℝ) * (d : ℝ) by linarith)
        exact finish num den hden_pos hle_d
          (Or.inr ⟨cR, hcR_mem, cL, hcL_mem, rfl⟩)
          (fun v hv => by rw [hmid]; linarith [hmin v hv])
          (fun v hv => by rw [hmid]; linarith [hmax v hv])

/-! ### Binary arithmetic and frame-list loops in polynomial time -/

/-- Finite-state scan computing `SSVerify.incB true`. -/
private def incStep : Bool → Bool → Bool × List Bool
  | true, false => (false, [true])
  | true, true => (true, [false])
  | false, b => (false, [b])

private def incFin : Bool → List Bool
  | true => [true]
  | false => []

private theorem scan_incStep : ∀ (c : Bool) (p : List Bool),
    scan incStep incFin c p = SSVerify.incB c p
  | c, [] => by cases c <;> rfl
  | c, a :: p => by
    cases c <;> cases a <;> simp [scan, incStep, SSVerify.incB, scan_incStep]

private theorem polyIncB : IsPolyTime (SSVerify.incB true) := by
  have h := polyScan incStep incFin true
  rwa [show scan incStep incFin true = SSVerify.incB true from funext (scan_incStep true)] at h

private theorem length_addB_max : ∀ (c : Bool) (u p : List Bool),
    (SSVerify.addB c u p).length ≤ max u.length p.length + 1
  | c, u, [] => by
    have := SSVerify.length_incB c u
    simp only [SSVerify.addB, List.length_nil]
    omega
  | c, u, b :: p => by
    have ih := length_addB_max (SSVerify.carry (u.headD false) b c) u.tail p
    simp only [SSVerify.addB, List.length_cons, List.length_tail] at ih ⊢
    omega

/-- Addition of two binary payloads, returning the canonical encoding of their sum. -/
private def natAdd (a b : List Bool) : List Bool :=
  SSVerify.addB false (normalizeNat a) (normalizeNat b)

private theorem natAdd_eq (a b : List Bool) :
    natAdd a b = encodeNat (decodeNat a + decodeNat b) := by
  simp [natAdd, normalizeNat_eq_encode_decode, SSVerify.addB_encodeNat]

private theorem length_natAdd_le (a b : List Bool) :
    (natAdd a b).length ≤ max a.length b.length + 2 := by
  have h₁ := length_addB_max false (normalizeNat a) (normalizeNat b)
  have h₂ := length_normalizeNat_le a
  have h₃ := length_normalizeNat_le b
  dsimp only [natAdd]
  omega

private def stAdd (a b : List Bool) (c : Bool) (out : List Bool) : List Bool :=
  delimit a ++ (delimit b ++ (delimit [c] ++ out))

private def stepAdd (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := (firstFrame (afterFrame (afterFrame s))).headD false
  let out := afterFrame (afterFrame (afterFrame s))
  if a.isEmpty && b.isEmpty then
    if c then stAdd [] [] false (out ++ [true]) else stAdd [] [] false out
  else
    let x := a.headD false
    let y := b.headD false
    stAdd a.tail b.tail (SSVerify.carry x y c) (out ++ [x ^^ y ^^ c])

private theorem addB_step {c : Bool} {a b : List Bool} (h : a ≠ [] ∨ b ≠ []) :
    SSVerify.addB c a b =
      (a.headD false ^^ b.headD false ^^ c) ::
        SSVerify.addB (SSVerify.carry (a.headD false) (b.headD false) c) a.tail b.tail := by
  cases b with
  | nil =>
    cases a with
    | nil => simp at h
    | cons x a =>
      simp only [SSVerify.addB, SSVerify.incB, List.headD_cons, List.headD_nil, List.tail_cons,
        List.tail_nil]
      cases x <;> cases c <;> rfl
  | cons y b =>
    simp [SSVerify.addB]

private theorem stepAdd_iterate : ∀ (k : ℕ) (a b : List Bool) (c : Bool) (out : List Bool),
    max a.length b.length + 1 ≤ k →
    stepAdd^[k] (stAdd a b c out) = stAdd [] [] false (out ++ SSVerify.addB c a b)
  | 0, _, _, _, _, hk => by omega
  | k + 1, a, b, c, out, hk => by
    rw [Function.iterate_succ_apply]
    by_cases hab : a = [] ∧ b = []
    · obtain ⟨rfl, rfl⟩ := hab
      have hfix (o : List Bool) : stepAdd (stAdd [] [] false o) = stAdd [] [] false o := by
        simp [stepAdd, stAdd]
      cases c with
      | false =>
        rw [hfix, Function.iterate_fixed (hfix out)]
        simp [SSVerify.addB, SSVerify.incB]
      | true =>
        have h1 : stepAdd (stAdd [] [] true out) = stAdd [] [] false (out ++ [true]) := by
          simp [stepAdd, stAdd]
        rw [h1, Function.iterate_fixed (hfix _)]
        simp [SSVerify.addB, SSVerify.incB]
    · have hne : a ≠ [] ∨ b ≠ [] := by tauto
      have hbe : (a.isEmpty && b.isEmpty) = false := by
        cases a <;> cases b <;> simp_all
      have h1 : stepAdd (stAdd a b c out) =
          stAdd a.tail b.tail (SSVerify.carry (a.headD false) (b.headD false) c)
            (out ++ [a.headD false ^^ b.headD false ^^ c]) := by
        simp [stepAdd, stAdd, hbe]
      rw [h1, stepAdd_iterate k _ _ _ _ (by cases a <;> cases b <;> simp_all),
        addB_step hne, List.append_assoc, List.singleton_append]

private theorem length_stepAdd (s : List Bool) : (stepAdd s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  unfold stepAdd
  dsimp only
  split_ifs <;>
    simp only [stAdd, List.length_append, length_delimit, List.length_nil, List.length_cons,
      List.length_tail] <;> omega

private theorem polyStepAdd : IsPolyTime stepAdd := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF
  have hb := hA.comp hF
  have hc := polyHead ((hA.comp hA).comp hF)
  have hout := (hA.comp hA).comp hA
  have hx := polyHead ha
  have hy := polyHead hb
  have hxy := combine Bool.xor hx hy
  have hsum := combine Bool.xor hxy hc
  have hcar := combine Bool.or (combine Bool.and hx hy) (combine Bool.and hc hxy)
  have hnil := polyConst ([] : List Bool)
  have hfalse := polyConst [false]
  have hbase := polyPack hnil (polyPack hnil (polyPack hfalse hout))
  have hbase1 :=
    polyPack hnil (polyPack hnil (polyPack hfalse (polyAppend hout (polyConst [true]))))
  have hstep := polyPack (ha.comp polyTail) (polyPack (hb.comp polyTail)
    (polyPack (hcar.comp isPolyTime_singleton) (polyAppend hout (hsum.comp isPolyTime_singleton))))
  have h := polyIte (combine Bool.and (ha.comp polyIsEmpty) (hb.comp polyIsEmpty))
    (polyIte hc hbase1 hbase) hstep
  convert h using 2 with s
  simp only [stepAdd, stAdd, Function.comp_apply, SSVerify.carry]

private theorem polyNatAddRaw :
    IsPolyTime (fun s => natAdd (firstFrame s) (afterFrame s)) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  let init (s : List Bool) :=
    stAdd (normalizeNat (firstFrame s)) (normalizeNat (afterFrame s)) false []
  have hinit : IsPolyTime init :=
    polyPack (polyFirstFrame.comp hN)
      (polyPack (polyAfterFrame.comp hN) (polyPack (polyConst [false]) (polyConst [])))
  have hiter := IsPolyTime.iterate polyStepAdd 18 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepAdd t
    omega
  have h := (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  convert h using 2 with s
  simp only [Function.comp_apply, init]
  rw [stepAdd_iterate]
  · simp [stAdd, natAdd]
  · rw [length_bitEncode_bits]
    simp only [stAdd, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

private theorem polyNatAdd {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => natAdd (a s) (b s)) := by
  have h := (polyPack ha hb).comp polyNatAddRaw
  simpa [Function.comp_def] using h

/-- Reversing a raw bit string is polynomial-time. -/
private def stepRev (s : List Bool) : List Bool :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ ((firstFrame s).headD false :: afterFrame s)

private theorem stepRev_iterate : ∀ (k : ℕ) (xs acc : List Bool), xs.length ≤ k →
    stepRev^[k] (delimit xs ++ acc) = delimit [] ++ (xs.reverse ++ acc)
  | 0, [], acc, _ => by simp
  | 0, _ :: _, _, hk => by simp at hk
  | k + 1, [], acc, _ => by
    have hfix : stepRev (delimit [] ++ acc) = delimit [] ++ acc := by simp [stepRev]
    rw [Function.iterate_fixed hfix]; simp
  | k + 1, b :: xs, acc, hk => by
    rw [Function.iterate_succ_apply]
    have h1 : stepRev (delimit (b :: xs) ++ acc) = delimit xs ++ (b :: acc) := by
      simp [stepRev]
    rw [h1, stepRev_iterate k xs (b :: acc) (by simpa using hk)]
    simp [List.reverse_cons]

private theorem length_stepRev (s : List Bool) : (stepRev s).length ≤ s.length := by
  have h := length_frames s
  unfold stepRev
  cases hf : firstFrame s with
  | nil => simp
  | cons b xs =>
    rw [hf] at h
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
      List.length_append, length_delimit, List.length_cons] at h ⊢
    omega

private theorem polyReverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have hid : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hstep : IsPolyTime stepRev :=
    polyIte (polyFirstFrame.comp polyIsEmpty) hid
      (polyPack (polyFirstFrame.comp polyTail)
        (polyAppend ((polyHead polyFirstFrame).comp isPolyTime_singleton) polyAfterFrame))
  have hinit : IsPolyTime (fun x : List Bool => delimit x ++ []) :=
    polyPack hid (polyConst [])
  have hiter := IsPolyTime.iterate hstep 0 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepRev t
    omega
  have h := (hinit.comp hiter).comp polyAfterFrame
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  rw [stepRev_iterate]
  · simp [afterFrame_delimit]
  · rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit, List.length_nil]
    omega

/-- Multiplication of two binary payloads, returning the canonical encoding of their product. -/
private def natMul (a b : List Bool) : List Bool :=
  encodeNat (decodeNat a * decodeNat b)

private def horner : ℕ → List Bool → ℕ
  | k, [] => k
  | k, b :: bs => horner (2 * k + b.toNat) bs

private theorem horner_append (k : ℕ) : ∀ u v : List Bool,
    horner k (u ++ v) = horner (horner k u) v
  | [], _ => rfl
  | b :: u, v => horner_append (2 * k + b.toNat) u v

private theorem horner_reverse (k : ℕ) : ∀ a : List Bool,
    horner k a.reverse = MetaMathlibExt.TM2Recursive.bitsVal a + 2 ^ a.length * k
  | [] => by simp [horner, MetaMathlibExt.TM2Recursive.bitsVal]
  | b :: a => by
    rw [List.reverse_cons, horner_append, horner_reverse k a]
    simp only [horner, List.length_cons, pow_succ, MetaMathlibExt.TM2Recursive.bitsVal]
    cases b <;> simp <;> ring

private def stepMulRaw (s : List Bool) : List Bool :=
  let rem := firstFrame s
  let b := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if rem.isEmpty then s
  else
    let acc2 := if acc.isEmpty then [] else false :: acc
    let acc' := if rem.headD false then natAdd acc2 b else acc2
    delimit rem.tail ++ (delimit b ++ acc')

private def stepMul (s : List Bool) : List Bool :=
  if decide ((stepMulRaw s).length ≤ s.length) then stepMulRaw s else s

private theorem length_stepMul (s : List Bool) : (stepMul s).length ≤ s.length := by
  unfold stepMul
  split_ifs with h
  · exact decide_eq_true_eq.mp h
  · exact le_rfl

private theorem polyStepMul : IsPolyTime stepMul := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hrem := hF
  have hb := hA.comp hF
  have hacc := hA.comp hA
  have hacc2 : IsPolyTime (fun s => if (afterFrame (afterFrame s)).isEmpty then []
      else false :: afterFrame (afterFrame s)) :=
    polyIte (hacc.comp polyIsEmpty) (polyConst []) (polyAppend (polyConst [false]) hacc)
  have hacc' := polyIte (polyHead hrem) (polyNatAdd hacc2 hb) hacc2
  have hid : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hraw : IsPolyTime stepMulRaw :=
    polyIte (hrem.comp polyIsEmpty) hid (polyPack (hrem.comp polyTail) (polyPack hb hacc'))
  have hguard : IsPolyTime (fun s => decide ((stepMulRaw s).length ≤ s.length)) :=
    (polyPair hid hraw).comp polyLengthLe
  exact polyIte hguard hraw hid

private theorem stepMul_iterate : ∀ (k : ℕ) (r : List Bool) (m n : ℕ),
    0 < m → 0 < n → r.length ≤ k →
    stepMul^[k] (delimit r ++ (delimit (encodeNat n) ++ encodeNat (m * n))) =
      delimit [] ++ (delimit (encodeNat n) ++ encodeNat (horner m r * n))
  | 0, [], _, _, _, _, _ => by simp [horner]
  | 0, _ :: _, _, _, _, _, hk => by simp at hk
  | k + 1, [], m, n, _, _, _ => by
    have hfix : stepMul (delimit [] ++ (delimit (encodeNat n) ++ encodeNat (m * n))) =
        delimit [] ++ (delimit (encodeNat n) ++ encodeNat (m * n)) := by
      simp [stepMul, stepMulRaw]
    rw [Function.iterate_fixed hfix]; simp [horner]
  | k + 1, c :: r, m, n, hm, hn, hk => by
    rw [Function.iterate_succ_apply]
    have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
    have hmn_ne : encodeNat (m * n) ≠ [] := by
      intro h
      have := decode_encodeNat (m * n)
      rw [h] at this
      exact hmn_pos.ne' this.symm
    have hacc2 : (if (encodeNat (m * n)).isEmpty then [] else false :: encodeNat (m * n)) =
        encodeNat (2 * (m * n)) := by
      have hem : (encodeNat (m * n)).isEmpty = false := by
        cases h : encodeNat (m * n) with
        | nil => exact absurd h hmn_ne
        | cons _ _ => rfl
      simp only [hem, Bool.false_eq_true, ↓reduceIte]
      rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (n := 2 * (m * n)) (by omega)]
      simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hacc' : (if c then natAdd (encodeNat (2 * (m * n))) (encodeNat n)
        else encodeNat (2 * (m * n))) = encodeNat ((2 * m + c.toNat) * n) := by
      cases c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
        ring_nf
      | true =>
        simp only [↓reduceIte, natAdd_eq, decode_encodeNat, Bool.toNat_true]
        ring_nf
    have hraw : stepMulRaw (delimit (c :: r) ++ (delimit (encodeNat n) ++ encodeNat (m * n))) =
        delimit r ++ (delimit (encodeNat n) ++ encodeNat ((2 * m + c.toNat) * n)) := by
      simp only [stepMulRaw, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hacc2, hacc']
    have hsz : (encodeNat ((2 * m + c.toNat) * n)).length ≤ (encodeNat (m * n)).length + 2 := by
      rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat, Nat.size_le]
      have hlt : m * n < 2 ^ (m * n).size := Nat.lt_size_self (m * n)
      have hbound : (2 * m + c.toNat) * n ≤ 4 * (m * n) := by
        cases c <;> simp <;> nlinarith
      calc (2 * m + c.toNat) * n ≤ 4 * (m * n) := hbound
        _ < 4 * 2 ^ (m * n).size := by omega
        _ = 2 ^ ((m * n).size + 2) := by ring
    have hlen : (stepMulRaw (delimit (c :: r) ++
        (delimit (encodeNat n) ++ encodeNat (m * n)))).length ≤
        (delimit (c :: r) ++ (delimit (encodeNat n) ++ encodeNat (m * n))).length := by
      rw [hraw]
      simp only [List.length_append, length_delimit, List.length_cons]
      omega
    have hstep : stepMul (delimit (c :: r) ++ (delimit (encodeNat n) ++ encodeNat (m * n))) =
        delimit r ++ (delimit (encodeNat n) ++ encodeNat ((2 * m + c.toNat) * n)) := by
      rw [stepMul, ite_eq_left (decide_eq_true hlen), hraw]
    rw [hstep, stepMul_iterate k r (2 * m + c.toNat) n (by omega) hn (by simpa using hk)]
    rfl

private theorem polyNatMulRaw :
    IsPolyTime (fun s => natMul (firstFrame s) (afterFrame s)) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have ha := polyFirstFrame.comp hN
  have hb := polyAfterFrame.comp hN
  let init (s : List Bool) :=
    delimit (normalizeNat (firstFrame s)).reverse.tail ++
      (delimit (normalizeNat (afterFrame s)) ++ normalizeNat (afterFrame s))
  have hinit : IsPolyTime init :=
    polyPack ((ha.comp polyReverse).comp polyTail) (polyPack hb hb)
  have hiter := IsPolyTime.iterate polyStepMul 0 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepMul t
    omega
  have hnz := (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)
  have h := polyIte (combine Bool.or (ha.comp polyIsEmpty) (hb.comp polyIsEmpty))
    (polyConst []) hnz
  convert h using 2 with s
  simp only [Function.comp_apply, natMul]
  set m := decodeNat (firstFrame s)
  set n := decodeNat (afterFrame s)
  have ha_eq : normalizeNat (firstFrame s) = encodeNat m := normalizeNat_eq_encode_decode _
  have hb_eq : normalizeNat (afterFrame s) = encodeNat n := normalizeNat_eq_encode_decode _
  by_cases hm : m = 0
  · have he : normalizeNat (firstFrame s) = [] := by rw [ha_eq, hm]; rfl
    simp [hm, he]; rfl
  · by_cases hn : n = 0
    · have he : normalizeNat (afterFrame s) = [] := by rw [hb_eq, hn]; rfl
      simp [hn, he]; rfl
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hane : (encodeNat m).isEmpty = false := by
        cases h : encodeNat m with
        | nil =>
          have := decode_encodeNat m; rw [h] at this; exact absurd this.symm hm
        | cons _ _ => rfl
      have hbne : (encodeNat n).isEmpty = false := by
        cases h : encodeNat n with
        | nil =>
          have := decode_encodeNat n; rw [h] at this; exact absurd this.symm hn
        | cons _ _ => rfl
      have hlast : (encodeNat m).getLast? = some true := by
        have := (SSVerify.lastF_eq_false_iff false (encodeNat m)).mp (SSVerify.lastF_encodeNat m)
        rcases this with ⟨hnil, _⟩ | hlast
        · simp [hnil] at hane
        · exact hlast
      have hrev : (encodeNat m).reverse = true :: (encodeNat m).reverse.tail := by
        rw [List.getLast?_eq_head?_reverse] at hlast
        cases hr : (encodeNat m).reverse with
        | nil => simp [hr] at hlast
        | cons b bs =>
          simp only [hr, List.head?_cons, Option.some.injEq] at hlast
          subst hlast; rfl
      have hhorner : horner 1 (encodeNat m).reverse.tail = m := by
        have h0 : horner 0 (encodeNat m).reverse = m := by
          rw [horner_reverse, mul_zero, add_zero, MetaMathlibExt.TM2Recursive.bitsVal_encodeNat]
        rw [hrev] at h0
        simpa [horner] using h0
      simp only [ha_eq, hb_eq, hane, hbne, Bool.false_or, Bool.false_eq_true, ↓reduceIte, init]
      have h1n : encodeNat n = encodeNat (1 * n) := by simp
      rw [h1n]
      have hiter_eq := stepMul_iterate ((bitEncode (delimit (encodeNat m).reverse.tail ++
        (delimit (encodeNat n) ++ encodeNat (1 * n)))).length + 1)
        (encodeNat m).reverse.tail 1 n Nat.one_pos hn_pos (by
          rw [length_bitEncode_bits]
          simp only [List.length_append, length_delimit]
          omega)
      rw [h1n] at hiter_eq
      rw [hiter_eq, afterFrame_delimit, afterFrame_delimit, hhorner]

private theorem polyNatMul {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => natMul (a s) (b s)) := by
  have h := (polyPack ha hb).comp polyNatMulRaw
  simpa [Function.comp_def] using h

/-- Pairwise check over a raw list of frames. -/
private def pairwiseF (P : List Bool → List Bool → Bool) (xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => listPairwiseBool P bs
  | none => false

private def stepPW (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let xs := afterFrame s
  if xs.isEmpty then delimit [v] ++ []
  else delimit [v && allF P (firstFrame xs) (afterFrame xs)] ++ afterFrame xs

private theorem stepPW_iterate (P : List Bool → List Bool → Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (v : Bool), bs.length ≤ k →
      (stepPW P)^[k] (delimit [v] ++ (bs.map delimit).flatten) =
        delimit [v && listPairwiseBool P bs] ++ []
  | 0, [], v, _ => by simp [listPairwiseBool]
  | 0, _ :: _, _, hk => by simp at hk
  | k + 1, [], v, _ => by
    have hfix : stepPW P (delimit [v] ++ []) = delimit [v] ++ [] := by
      simp only [stepPW, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ↓reduceIte,
        List.headD_cons]
    simp only [List.map_nil, List.flatten_nil]
    rw [Function.iterate_fixed hfix]; simp [listPairwiseBool]
  | k + 1, b :: bs, v, hk => by
    rw [Function.iterate_succ_apply]
    have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    have h1 : stepPW P (delimit [v] ++ ((b :: bs).map delimit).flatten) =
        delimit [v && bs.all (P b)] ++ (bs.map delimit).flatten := by
      simp [stepPW, hne, allF, undelimitBlocks_flatten_delimit]
    rw [h1, stepPW_iterate P k bs (v && bs.all (P b)) (by simpa using hk)]
    simp [listPairwiseBool, Bool.and_assoc]

private theorem length_stepPW (P : List Bool → List Bool → Bool) (s : List Bool) :
    (stepPW P s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_afterFrame_le (afterFrame s)
  unfold stepPW
  dsimp only
  split_ifs <;>
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] <;> omega

private theorem polyPairwiseF {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {xs : List Bool → List Bool} (hxs : IsPolyTime xs) :
    IsPolyTime fun s => pairwiseF P (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hstep : IsPolyTime (stepPW P) :=
    polyIte (hA.comp polyIsEmpty)
      (polyPack ((polyHead hF).comp isPolyTime_singleton) (polyConst []))
      (polyPack ((combine Bool.and (polyHead hF)
        (polyAllF hP (hA.comp hF) (hA.comp hA))).comp isPolyTime_singleton) (hA.comp hA))
  have hinit : IsPolyTime (fun x : List Bool => delimit [true] ++ x) :=
    polyPack (polyConst [true]) ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hiter := IsPolyTime.iterate hstep 9 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepPW P t
    omega
  have hraw := combine Bool.and polyUndelimitBlocksIsSome
    ((hinit.comp hiter).comp (polyHead hF))
  have h := hxs.comp hraw
  convert h using 2 with s
  simp only [Function.comp_apply]
  cases hb : undelimitBlocks (xs s) with
  | none => simp [pairwiseF, hb]
  | some bs =>
    have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
    have hlen : bs.length ≤ (bitEncode (delimit [true] ++ xs s)).length + 1 := by
      have hbl := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
      rw [length_bitEncode_bits]
      simp only [List.length_append, length_delimit]
      omega
    simp only [pairwiseF, hb, Option.isSome_some, Bool.true_and]
    conv_rhs => rw [ex]
    rw [stepPW_iterate P _ bs true (by rw [← ex]; exact hlen)]
    rw [firstFrame_delimit]
    rfl

private theorem pairwiseF_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → α → Bool} {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b₁ b₂ a₁ a₂, bitDecode (α := α) b₁ = some a₁ → bitDecode (α := α) b₂ = some a₂ →
      P b₁ b₂ = Q a₁ a₂) :
    pairwiseF P x = listPairwiseBool Q as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [pairwiseF, hb]
  clear h hb hm
  induction hfa with
  | nil => rfl
  | @cons b a bs as hba hrest ih =>
    simp only [listPairwiseBool, ih]
    congr 1
    clear ih
    induction hrest with
    | nil => rfl
    | cons h₂ _ ih₂ => simp [hPQ _ _ _ _ hba h₂, ih₂]

/-! ### Completeness of the decoded check -/

private theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

private theorem size_of_decoded_triple_list {x : List Bool} {ls : List (ℕ × ℕ × ℕ)}
    (h : bitDecode x = some ls) :
    ∀ t ∈ ls, t.1.size ≤ x.length + 1 ∧ t.2.1.size ≤ x.length + 1 ∧ t.2.2.size ≤ x.length + 1 := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some ls at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hfa with
  | nil => intro _ ht; cases ht
  | @cons b t bs ts hbt _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · obtain ⟨p1, r1, rfl, hp1, hr1⟩ :=
        Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hbt
      obtain ⟨p2, p3, rfl, hp2, hp3⟩ :=
        Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr1
      have e1 : decodeNat p1 = u.1 := Option.some.inj hp1
      have e2 : decodeNat p2 = u.2.1 := Option.some.inj hp2
      have e3 : decodeNat p3 = u.2.2 := Option.some.inj hp3
      have s1 := size_decodeNat_le p1
      have s2 := size_decodeNat_le p2
      have s3 := size_decodeNat_le p3
      rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega
    · have := ih u hu
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega

/-- **Completeness with bounds.** Every well-formed feasible instance has a passing certificate
whose components satisfy the size bounds needed for a cubic bit-length bound. -/
private theorem check_complete_bounded {i : MaximumCoverageLocationInstance}
    (hw : WellFormed i) (hf : MaximumCoverageLocationFeasible i) :
    ∃ cert : Certificate, check i cert = true ∧
      cert.1.length ≤ i.1 ∧
      (∀ f ∈ cert.1, f.1 < i.1 ∧ f.2.1 < i.1 ∧
        (f.2.2.1 = 0 ∨ ∃ e ∈ i.2.1, f.2.2.1 = e.2.2) ∧
        (f.2.2.2.2 = 1 ∨ ∃ c₁ ∈ i.2.2.1, ∃ c₂ ∈ i.2.2.1, f.2.2.2.2 = 2 * c₁.2.2 * c₂.2.2) ∧
        f.2.2.2.1 ≤ f.2.2.2.2 * f.2.2.1) ∧
      cert.2.length = i.1 ∧
      (∀ r ∈ cert.2, r.1 < i.1 ∧ r.2.2.1 < max 1 cert.1.length ∧ r.2.2.2.2.length ≤ i.1 ∧
        ∀ s ∈ r.2.2.2.2, s.1 < i.1 ∧ s.2.1 < i.1 ∧ ∃ e ∈ i.2.1, s.2.2 = e.2.2) := by
  classical
  obtain ⟨P, hPcard, hPon, hPW⟩ := hf
  let covSet : Finset (Fin i.1) := Finset.univ.filter fun v => ∃ x ∈ P, DistLT i v x (radius i v)
  have hpick : ∀ v ∈ covSet, ∃ x ∈ P, DistLT i v x (radius i v) :=
    fun v hv => (Finset.mem_filter.mp hv).2
  let pick : ↥covSet → Fin i.1 × Fin i.1 × ℝ := fun v => Classical.choose (hpick v.1 v.2)
  let P' : Finset (Fin i.1 × Fin i.1 × ℝ) := Finset.univ.image pick
  have hP'sub : P' ⊆ P := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
    exact (Classical.choose_spec (hpick v.1 v.2)).1
  have hP'card_p : P'.card ≤ i.2.2.2.1 := (Finset.card_le_card hP'sub).trans hPcard
  have hP'card_n : P'.card ≤ i.1 := by
    calc P'.card ≤ (Finset.univ : Finset ↥covSet).card := Finset.card_image_le
      _ = covSet.card := by simp
      _ ≤ (Finset.univ : Finset (Fin i.1)).card := Finset.card_le_univ _
      _ = i.1 := by simp
  let ps : List (Fin i.1 × Fin i.1 × ℝ) := P'.toList
  have hps_len_p : ps.length ≤ i.2.2.2.1 := by simpa [ps] using hP'card_p
  have hps_len_n : ps.length ≤ i.1 := by simpa [ps] using hP'card_n
  have hrat : ∀ x ∈ ps, ∃ f : FacCert, facOk i.1 i.2.1 f = true ∧
      (f.2.2.2.2 = 1 ∨ ∃ c₁ ∈ i.2.2.1, ∃ c₂ ∈ i.2.2.1, f.2.2.2.2 = 2 * c₁.2.2 * c₂.2.2) ∧
      (f.2.2.1 = 0 ∨ ∃ e ∈ i.2.1, f.2.2.1 = e.2.2) ∧
      f.2.2.2.1 ≤ f.2.2.2.2 * f.2.2.1 ∧
      ∀ v : Fin i.1, DistLT i v x (radius i v) →
        ∃ (side : Bool) (walk : List WalkStep),
          walk.length < i.1 ∧
          chainOk v.val (if side then f.2.1 else f.1) walk = true ∧
          walk.all (fun s => hasEdge i.2.1 s.1 s.2.1 s.2.2) = true ∧
          (let c := i.2.2.1.getD v.val (0, 0, 1)
           if side then
             (stepsLen walk + f.2.2.1) * f.2.2.2.2 * c.2.2 < c.2.1 * f.2.2.2.2 + f.2.2.2.1 * c.2.2
           else
             (stepsLen walk * f.2.2.2.2 + f.2.2.2.1) * c.2.2 < c.2.1 * f.2.2.2.2) :=
    fun x hx => rational_facility hw (hPon x (hP'sub (Finset.mem_toList.mp hx)))
  let facOf : Fin ps.length → FacCert :=
    fun j => Classical.choose (hrat ps[j] (List.getElem_mem j.isLt))
  let F : List FacCert := List.ofFn facOf
  have hF_len : F.length = ps.length := List.length_ofFn
  have hF_spec : ∀ (j : Fin ps.length), facOk i.1 i.2.1 (facOf j) = true ∧
      ((facOf j).2.2.2.2 = 1 ∨
        ∃ c₁ ∈ i.2.2.1, ∃ c₂ ∈ i.2.2.1, (facOf j).2.2.2.2 = 2 * c₁.2.2 * c₂.2.2) ∧
      ((facOf j).2.2.1 = 0 ∨ ∃ e ∈ i.2.1, (facOf j).2.2.1 = e.2.2) ∧
      (facOf j).2.2.2.1 ≤ (facOf j).2.2.2.2 * (facOf j).2.2.1 ∧
      ∀ v : Fin i.1, DistLT i v ps[j] (radius i v) →
        ∃ (side : Bool) (walk : List WalkStep),
          walk.length < i.1 ∧
          chainOk v.val (if side then (facOf j).2.1 else (facOf j).1) walk = true ∧
          walk.all (fun s => hasEdge i.2.1 s.1 s.2.1 s.2.2) = true ∧
          (let c := i.2.2.1.getD v.val (0, 0, 1)
           if side then
             (stepsLen walk + (facOf j).2.2.1) * (facOf j).2.2.2.2 * c.2.2 <
               c.2.1 * (facOf j).2.2.2.2 + (facOf j).2.2.2.1 * c.2.2
           else
             (stepsLen walk * (facOf j).2.2.2.2 + (facOf j).2.2.2.1) * c.2.2 <
               c.2.1 * (facOf j).2.2.2.2) :=
    fun j => Classical.choose_spec (hrat ps[j] (List.getElem_mem j.isLt))
  have hcov_wit : ∀ v : Fin i.1, v ∈ covSet →
      ∃ (j : Fin ps.length) (side : Bool) (walk : List WalkStep),
        walk.length < i.1 ∧
        chainOk v.val (if side then (facOf j).2.1 else (facOf j).1) walk = true ∧
        walk.all (fun s => hasEdge i.2.1 s.1 s.2.1 s.2.2) = true ∧
        (let c := i.2.2.1.getD v.val (0, 0, 1)
         if side then
           (stepsLen walk + (facOf j).2.2.1) * (facOf j).2.2.2.2 * c.2.2 <
             c.2.1 * (facOf j).2.2.2.2 + (facOf j).2.2.2.1 * c.2.2
         else
           (stepsLen walk * (facOf j).2.2.2.2 + (facOf j).2.2.2.1) * c.2.2 <
             c.2.1 * (facOf j).2.2.2.2) := by
    intro v hv
    have hxmem : pick ⟨v, hv⟩ ∈ ps :=
      Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxmem
    have hdist : DistLT i v ps[j] (radius i v) := by
      rw [hjeq]; exact (Classical.choose_spec (hpick v hv)).2
    obtain ⟨side, walk, hw1, hw2, hw3, hw4⟩ := (hF_spec ⟨j, hj⟩).2.2.2.2 v hdist
    exact ⟨⟨j, hj⟩, side, walk, hw1, hw2, hw3, hw4⟩
  let covOf : Fin i.1 → CovCert := fun v =>
    if hv : v ∈ covSet then
      let j := Classical.choose (hcov_wit v hv)
      let side := Classical.choose (Classical.choose_spec (hcov_wit v hv))
      let walk := Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov_wit v hv)))
      (v.val, true, j.val, side, walk)
    else (v.val, false, 0, false, [])
  let covs : List CovCert := List.ofFn covOf
  have hcovs_len : covs.length = i.1 := List.length_ofFn
  have hF_all : F.all (facOk i.1 i.2.1) = true := by
    rw [List.all_eq_true]
    intro f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
    exact (hF_spec j).1
  have hseq : seqFrom 0 covs = true := by
    rw [seqFrom_iff]
    intro m hm
    have hm' : m < i.1 := by omega
    simp only [covs, List.getElem_ofFn, covOf, Nat.zero_add]
    split_ifs <;> rfl
  have hclen : i.2.2.1.length = i.1 := hw.2.1
  have hlen_eq : i.2.2.1.length = covs.length := by omega
  have hcov_all : (i.2.2.1.zip covs).all (fun p => covOk i.2.1 F p.1 p.2) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨m, hm, hpeq⟩ := List.mem_iff_getElem.mp hp
    have hm_c : m < i.2.2.1.length := by simp at hm; omega
    have hm_n : m < i.1 := by omega
    have hm_r : m < covs.length := by omega
    have hp' : p = (i.2.2.1[m], covOf ⟨m, hm_n⟩) := by
      rw [← hpeq]; simp [covs]
    rw [hp']
    dsimp only [covOf]
    by_cases hv : (⟨m, hm_n⟩ : Fin i.1) ∈ covSet
    · rw [dite_eq_left hv]
      let j := Classical.choose (hcov_wit ⟨m, hm_n⟩ hv)
      let side := Classical.choose (Classical.choose_spec (hcov_wit ⟨m, hm_n⟩ hv))
      let walk := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (hcov_wit ⟨m, hm_n⟩ hv)))
      have hspec := Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hcov_wit ⟨m, hm_n⟩ hv)))
      have hjF : j.val < F.length := by rw [hF_len]; exact j.isLt
      have hgetF : F.getD j.val (0, 0, 0, 0, 1) = facOf j := by
        rw [List.getD_eq_getElem _ _ hjF]; simp [F]
      have hgetC : i.2.2.1.getD m (0, 0, 1) = i.2.2.1[m] := List.getD_eq_getElem _ _ hm_c
      change covOk i.2.1 F i.2.2.1[m] (m, true, j.val, side, walk) = true
      simp only [covOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, hjF, true_and, hgetF]
      refine ⟨⟨hspec.2.1, hspec.2.2.1⟩, ?_⟩
      have h4 : (if side then
          (stepsLen walk + (facOf j).2.2.1) * (facOf j).2.2.2.2 * (i.2.2.1.getD m (0, 0, 1)).2.2 <
            (i.2.2.1.getD m (0, 0, 1)).2.1 * (facOf j).2.2.2.2 +
              (facOf j).2.2.2.1 * (i.2.2.1.getD m (0, 0, 1)).2.2
        else
          (stepsLen walk * (facOf j).2.2.2.2 + (facOf j).2.2.2.1) *
              (i.2.2.1.getD m (0, 0, 1)).2.2 <
            (i.2.2.1.getD m (0, 0, 1)).2.1 * (facOf j).2.2.2.2) := hspec.2.2.2
      rw [hgetC] at h4
      by_cases hside : side = true
      · simp only [hside, ↓reduceIte, decide_eq_true_eq] at h4 ⊢
        exact h4
      · have hside' : side = false := Bool.eq_false_iff.mpr hside
        simp only [hside', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h4 ⊢
        exact h4
    · rw [dite_eq_right hv]; rfl
  have hgain : i.2.2.2.2 ≤ coveredGain i.2.2.1 covs := by
    rw [coveredGain_eq_sum hclen hlen_eq]
    calc i.2.2.2.2 ≤ ∑ v ∈ covSet, gain i v := hPW
      _ = ∑ v : Fin i.1, if v ∈ covSet then gain i v else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [covSet]
      _ = ∑ v : Fin i.1,
            if (covs.get ⟨v.val, by omega⟩).2.1 then (i.2.2.1.get ⟨v.val, by omega⟩).1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hv_c : v.val < i.2.2.1.length := by omega
        have hgv : gain i v = (i.2.2.1.get ⟨v.val, hv_c⟩).1 := by
          simp [gain, List.getElem?_eq_getElem hv_c]
        have hrc : (covs.get ⟨v.val, by omega⟩) = covOf v := by simp [covs]
        rw [hrc, hgv]
        by_cases hv : v ∈ covSet
        · simp [covOf, dite_eq_left hv, hv]
        · simp [covOf, dite_eq_right hv, hv]
  refine ⟨(F, covs), ?_, by dsimp only; omega, ?_, hcovs_len, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨⟨(wellFormedBool_iff i).mpr hw, not_lt.mpr (by omega)⟩, hF_all⟩,
      hlen_eq⟩, hseq⟩, hcov_all⟩, not_lt.mpr hgain⟩
  · intro f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
    have hs := hF_spec j
    have hb := facOk_bounds hw hs.1
    exact ⟨hb.1, hb.2.1, hs.2.2.1, hs.2.1, hs.2.2.2.1⟩
  · intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    dsimp only [covOf]
    by_cases hv : v ∈ covSet
    · rw [dite_eq_left hv]
      let j := Classical.choose (hcov_wit v hv)
      let side := Classical.choose (Classical.choose_spec (hcov_wit v hv))
      let walk := Classical.choose
        (Classical.choose_spec (Classical.choose_spec (hcov_wit v hv)))
      have hspec :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcov_wit v hv)))
      have hjF : j.val < F.length := by rw [hF_len]; exact j.isLt
      refine ⟨v.isLt, by dsimp only; omega, hspec.1.le, fun s hs => ?_⟩
      have hedge := hasEdge_iff.mp ((List.all_eq_true.mp hspec.2.2.1) s hs)
      rcases hedge with hm | hm
      · exact ⟨(hw.1.2 _ hm).1, (hw.1.2 _ hm).2.1, _, hm, rfl⟩
      · exact ⟨(hw.1.2 _ hm).2.1, (hw.1.2 _ hm).1, _, hm, rfl⟩
    · rw [dite_eq_right hv]
      exact ⟨v.isLt, by dsimp only; omega, Nat.zero_le _, fun _ hs => by cases hs⟩

/-! ### Raw verifier and equivalence with the decoded check -/

private def f0 (s : List Bool) : List Bool := firstFrame s
private def f1 (s : List Bool) : List Bool := firstFrame (afterFrame s)
private def f2 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame s))
private def f3 (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame s)))
private def a1 (s : List Bool) : List Bool := afterFrame s
private def a2 (s : List Bool) : List Bool := afterFrame (afterFrame s)
private def a3 (s : List Bool) : List Bool := afterFrame (afterFrame (afterFrame s))
private def a4 (s : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame s)))

private theorem polyF0 : IsPolyTime f0 := polyFirstFrame
private theorem polyA1 : IsPolyTime a1 := polyAfterFrame
private theorem polyF1 : IsPolyTime f1 := polyA1.comp polyF0
private theorem polyA2 : IsPolyTime a2 := polyA1.comp polyA1
private theorem polyF2 : IsPolyTime f2 := polyA2.comp polyF0
private theorem polyA3 : IsPolyTime a3 := polyA2.comp polyA1
private theorem polyF3 : IsPolyTime f3 := polyA3.comp polyF0
private theorem polyA4 : IsPolyTime a4 := polyA3.comp polyA1

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem decode_triple_fields {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {x : List Bool} {a : α} {b : β} {c : γ}
    (h : bitDecode x = some (a, b, c)) :
    bitDecode (α := α) (f0 x) = some a ∧ bitDecode (α := β) (f1 x) = some b ∧
      bitDecode (α := γ) (a2 x) = some c := by
  obtain ⟨h1, hr⟩ := decode_pair_fields h
  obtain ⟨h2, h3⟩ := decode_pair_fields hr
  exact ⟨h1, h2, h3⟩

private theorem decode_five_fields {α β γ δ ε : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ] [BitstringEncoding ε] {x : List Bool}
    {a : α} {b : β} {c : γ} {d : δ} {e : ε} (h : bitDecode x = some (a, b, c, d, e)) :
    bitDecode (α := α) (f0 x) = some a ∧ bitDecode (α := β) (f1 x) = some b ∧
      bitDecode (α := γ) (f2 x) = some c ∧ bitDecode (α := δ) (f3 x) = some d ∧
      bitDecode (α := ε) (a4 x) = some e := by
  obtain ⟨h1, r1⟩ := decode_pair_fields h
  obtain ⟨h2, r2⟩ := decode_pair_fields r1
  obtain ⟨h3, r3⟩ := decode_pair_fields r2
  obtain ⟨h4, h5⟩ := decode_pair_fields r3
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Checking that a list of frames has first fields decoding to `0, 1, …`. -/
private def stepSeq (s : List Bool) : List Bool :=
  let ok := (f0 s).headD false
  let cur := f1 s
  let xs := a2 s
  if xs.isEmpty then delimit [ok] ++ (delimit cur ++ [])
  else
    delimit [ok && decide (decodeNat (f0 (f0 xs)) = decodeNat cur)] ++
      (delimit (SSVerify.incB true cur) ++ a1 xs)

private theorem length_stepSeq (s : List Bool) : (stepSeq s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_afterFrame_le (afterFrame (afterFrame s))
  have h₄ := SSVerify.length_incB true (firstFrame (afterFrame s))
  unfold stepSeq
  dsimp only [f0, f1, a1, a2]
  split_ifs <;>
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] <;> omega

private theorem polyStepSeq : IsPolyTime stepSeq := by
  have hok := polyHead polyF0
  have hcur := polyF1
  have hxs := polyA2
  have hmatch := polyNatEq ((hxs.comp polyF0).comp polyF0) hcur
  exact polyIte (hxs.comp polyIsEmpty)
    (polyPack (hok.comp isPolyTime_singleton) (polyPack hcur (polyConst [])))
    (polyPack ((combine Bool.and hok hmatch).comp isPolyTime_singleton)
      (polyPack (hcur.comp polyIncB) (hxs.comp polyA1)))

private def seqRawAux : ℕ → List (List Bool) → Bool
  | _, [] => true
  | m, b :: bs => decide (decodeNat (f0 b) = m) && seqRawAux (m + 1) bs

private theorem stepSeq_iterate : ∀ (k m : ℕ) (bs : List (List Bool)) (ok : Bool), bs.length ≤ k →
    stepSeq^[k] (delimit [ok] ++ (delimit (encodeNat m) ++ (bs.map delimit).flatten)) =
      delimit [ok && seqRawAux m bs] ++ (delimit (encodeNat (m + bs.length)) ++ [])
  | 0, m, [], ok, _ => by simp [seqRawAux]
  | 0, _, _ :: _, _, hk => by simp at hk
  | k + 1, m, [], ok, _ => by
    have hfix : stepSeq (delimit [ok] ++ (delimit (encodeNat m) ++ [])) =
        delimit [ok] ++ (delimit (encodeNat m) ++ []) := by
      simp only [stepSeq, f0, f1, a2, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        ↓reduceIte, List.headD_cons]
    simp only [List.map_nil, List.flatten_nil, List.length_nil, add_zero, seqRawAux, Bool.and_true]
    exact Function.iterate_fixed hfix (k + 1)
  | k + 1, m, b :: bs, ok, hk => by
    rw [Function.iterate_succ_apply]
    have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    have hinc : SSVerify.incB true (encodeNat m) = encodeNat (m + 1) :=
      SSVerify.incB_encodeNat true m
    have h1 : stepSeq (delimit [ok] ++ (delimit (encodeNat m) ++ ((b :: bs).map delimit).flatten)) =
        delimit [ok && decide (decodeNat (f0 b) = m)] ++
          (delimit (encodeNat (m + 1)) ++ (bs.map delimit).flatten) := by
      simp only [stepSeq, f0, f1, a1, a2, List.map_cons, List.flatten_cons, firstFrame_delimit,
        afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte, List.headD_cons, decode_encodeNat,
        hinc]
      rfl
    rw [h1, stepSeq_iterate k (m + 1) bs (ok && decide (decodeNat (f0 b) = m))
      (by simp only [List.length_cons] at hk; omega)]
    simp only [seqRawAux, List.length_cons, Bool.and_assoc]
    have hadd : m + 1 + bs.length = m + (bs.length + 1) := by omega
    rw [hadd]

private def seqZeroRaw (xs : List Bool) : Bool :=
  (undelimitBlocks xs).isSome &&
    let t := delimit [true] ++ (delimit [] ++ xs)
    (f0 (stepSeq^[(bitEncode t).length + 1] t)).headD false

private theorem polySeqZeroRaw {xs : List Bool → List Bool} (hxs : IsPolyTime xs) :
    IsPolyTime (fun s => seqZeroRaw (xs s)) := by
  have hinit : IsPolyTime (fun x : List Bool => delimit [true] ++ (delimit [] ++ x)) :=
    polyPack (polyConst [true]) (polyPack (polyConst []) ⟨Turing.idComputableInPolyTime bitEncode⟩)
  have hiter := IsPolyTime.iterate polyStepSeq 18 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepSeq t
    omega
  have hraw :=
    combine Bool.and polyUndelimitBlocksIsSome ((hinit.comp hiter).comp (polyHead polyF0))
  exact hxs.comp hraw

private theorem seqZeroRaw_decode {x : List Bool} {rs : List CovCert}
    (h : bitDecode (α := List CovCert) x = some rs) :
    seqZeroRaw x = seqFrom 0 rs := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hlen : bs.length ≤ (bitEncode (delimit [true] ++ (delimit [] ++ x))).length + 1 := by
    have hbl := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega
  have h0 : ([] : List Bool) = encodeNat 0 := rfl
  simp only [seqZeroRaw, hb, Option.isSome_some, Bool.true_and]
  have hstep : stepSeq^[(bitEncode (delimit [true] ++ (delimit [] ++ x))).length + 1]
      (delimit [true] ++ (delimit [] ++ x)) =
      delimit [true && seqRawAux 0 bs] ++ (delimit (encodeNat (0 + bs.length)) ++ []) := by
    conv_lhs => rw [ex, h0]
    exact stepSeq_iterate _ 0 bs true (by rw [← ex, ← h0]; exact hlen)
  rw [hstep]
  simp only [f0, firstFrame_delimit, List.headD_cons, Bool.true_and]
  clear h hb hm ex hlen hstep h0
  suffices ∀ m, seqRawAux m bs = seqFrom m rs from this 0
  induction hfa with
  | nil => intro _; rfl
  | @cons b r bs rs hbr _ ih =>
    intro m
    obtain ⟨h1, -, -, -, -⟩ := decode_five_fields hbr
    simp only [seqRawAux, seqFrom, decodeNat_eq_of_decode h1, ih (m + 1)]

/-- Walking a raw list of walk steps: checks chaining and computes the endpoint and total length. -/
private def walkFold : Bool → ℕ → ℕ → List WalkStep → Bool × ℕ × ℕ
  | ok, cur, acc, [] => (ok, cur, acc)
  | ok, cur, acc, (u, w, l) :: rest => walkFold (ok && decide (cur = u)) w (acc + l) rest

private theorem walkFold_eq : ∀ (walk : List WalkStep) (ok : Bool) (cur acc target : ℕ),
    ((walkFold ok cur acc walk).1 && decide ((walkFold ok cur acc walk).2.1 = target)) =
      (ok && chainOk cur target walk) ∧
    (walkFold ok cur acc walk).2.2 = acc + stepsLen walk
  | [], ok, cur, acc, target => ⟨rfl, by simp [walkFold, stepsLen]⟩
  | (u, w, l) :: rest, ok, cur, acc, target => by
    obtain ⟨h1, h2⟩ := walkFold_eq rest (ok && decide (cur = u)) w (acc + l) target
    refine ⟨?_, ?_⟩
    · change ((walkFold (ok && decide (cur = u)) w (acc + l) rest).1 &&
          decide ((walkFold (ok && decide (cur = u)) w (acc + l) rest).2.1 = target)) =
        (ok && (decide (cur = u) && chainOk w target rest))
      rw [h1, Bool.and_assoc]
    · change (walkFold (ok && decide (cur = u)) w (acc + l) rest).2.2 = acc + (l + stepsLen rest)
      rw [h2]
      omega

private def stWalk (ok : Bool) (cur acc walk : List Bool) : List Bool :=
  delimit [ok] ++ (delimit cur ++ (delimit acc ++ walk))

private def stepWalk (s : List Bool) : List Bool :=
  let ok := (f0 s).headD false
  let cur := f1 s
  let acc := f2 s
  let walk := a3 s
  if walk.isEmpty then stWalk ok cur acc []
  else
    let st := f0 walk
    stWalk (ok && decide (decodeNat cur = decodeNat (f0 st))) (f1 st) (natAdd acc (a2 st)) (a1 walk)

private theorem length_stepWalk (s : List Bool) : (stepWalk s).length ≤ s.length + 9 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_frames (a3 s)
  have h₅ := length_frames (f0 (a3 s))
  have h₆ := length_frames (afterFrame (f0 (a3 s)))
  have h₇ := length_natAdd_le (f2 s) (a2 (f0 (a3 s)))
  unfold stepWalk
  dsimp only [stWalk, f0, f1, f2, a1, a2, a3] at h₄ h₅ h₆ h₇ ⊢
  split_ifs <;>
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] <;> omega

private theorem polyStepWalk : IsPolyTime stepWalk := by
  have hok := polyHead polyF0
  have hcur := polyF1
  have hacc := polyF2
  have hwalk := polyA3
  have hst := hwalk.comp polyF0
  have hmatch := polyNatEq hcur (hst.comp polyF0)
  have hok' := combine Bool.and hok hmatch
  have hacc' := polyNatAdd hacc (hst.comp polyA2)
  exact polyIte (hwalk.comp polyIsEmpty)
    (polyPack (hok.comp isPolyTime_singleton) (polyPack hcur (polyPack hacc (polyConst []))))
    (polyPack (hok'.comp isPolyTime_singleton)
      (polyPack (hst.comp polyF1) (polyPack hacc' (hwalk.comp polyA1))))

private theorem stepWalk_iterate :
    ∀ (k : ℕ) (bs : List (List Bool)) (ws : List WalkStep) (ok : Bool) (cur : List Bool) (acc : ℕ),
      List.Forall₂ (fun b s => bitDecode (α := WalkStep) b = some s) bs ws →
      bs.length ≤ k →
      ∃ cur', decodeNat cur' = (walkFold ok (decodeNat cur) acc ws).2.1 ∧
        stepWalk^[k] (stWalk ok cur (encodeNat acc) (bs.map delimit).flatten) =
          stWalk (walkFold ok (decodeNat cur) acc ws).1 cur'
            (encodeNat (walkFold ok (decodeNat cur) acc ws).2.2) []
  | 0, [], [], ok, cur, acc, .nil, _ => ⟨cur, rfl, by simp [walkFold, stWalk]⟩
  | 0, _ :: _, _, _, _, _, _, hk => by simp at hk
  | k + 1, [], [], ok, cur, acc, .nil, _ => by
    have hfix : stepWalk (stWalk ok cur (encodeNat acc) []) =
        stWalk ok cur (encodeNat acc) [] := by
      simp only [stepWalk, stWalk, f0, f1, f2, a3, firstFrame_delimit, afterFrame_delimit,
        List.isEmpty_nil, ↓reduceIte, List.headD_cons]
    refine ⟨cur, rfl, ?_⟩
    simp only [List.map_nil, List.flatten_nil, walkFold]
    exact Function.iterate_fixed hfix (k + 1)
  | k + 1, b :: bs, (u, w, l) :: ws, ok, cur, acc, .cons hb hrest, hk => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hu, hw, hl⟩ := decode_triple_fields hb
    have eu := decodeNat_eq_of_decode hu
    have ew := decodeNat_eq_of_decode hw
    have el := decodeNat_eq_of_decode hl
    have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    have h1 : stepWalk (stWalk ok cur (encodeNat acc) ((b :: bs).map delimit).flatten) =
        stWalk (ok && decide (decodeNat cur = u)) (f1 b) (encodeNat (acc + l))
          (bs.map delimit).flatten := by
      simp only [stepWalk, stWalk, f0, f1, f2, a1, a2, a3, List.map_cons, List.flatten_cons,
        firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, natAdd_eq, decode_encodeNat]
      change stWalk (ok && decide (decodeNat cur = decodeNat (f0 b))) (f1 b)
        (encodeNat (acc + decodeNat (a2 b))) _ = _
      rw [eu, el]
      rfl
    rw [h1]
    obtain ⟨cur', hcur', hiter⟩ :=
      stepWalk_iterate k bs ws (ok && decide (decodeNat cur = u)) (f1 b) (acc + l) hrest
        (by simp only [List.length_cons] at hk; omega)
    rw [ew] at hcur' hiter
    exact ⟨cur', hcur', hiter⟩

private def walkRunRaw (v walk : List Bool) : List Bool :=
  let t := stWalk true v [] walk
  stepWalk^[(bitEncode t).length + 1] t

private theorem polyWalkRunRaw {v walk : List Bool → List Bool} (hv : IsPolyTime v)
    (hwalk : IsPolyTime walk) : IsPolyTime (fun s => walkRunRaw (v s) (walk s)) := by
  have hinit : IsPolyTime (fun s => stWalk true (v s) [] (walk s)) :=
    polyPack (polyConst [true]) (polyPack hv (polyPack (polyConst []) hwalk))
  have hiter := IsPolyTime.iterate polyStepWalk 27 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepWalk t
    omega
  convert hinit.comp hiter using 1
  funext s
  rfl

/-- Summing gains of covered customers in lockstep over raw lists. -/
private def stepGain (s : List Bool) : List Bool :=
  let acc := f0 s
  let cs := f1 s
  let rs := a2 s
  if cs.isEmpty || rs.isEmpty then delimit acc ++ (delimit [] ++ [])
  else
    let c := f0 cs
    let r := f0 rs
    let acc' := if (f1 r).headD false then natAdd acc (f0 c) else acc
    delimit acc' ++ (delimit (a1 cs) ++ a1 rs)

private theorem length_stepGain (s : List Bool) : (stepGain s).length ≤ s.length + 6 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (f1 s)
  have h₄ := length_frames (f0 (f1 s))
  have h₅ := length_afterFrame_le (a2 s)
  have h₆ := length_natAdd_le (f0 s) (f0 (f0 (f1 s)))
  unfold stepGain
  dsimp only
  split_ifs
  · simp only [List.length_append, length_delimit, List.length_nil]
    dsimp only [f0] at h₁ ⊢
    omega
  · simp only [List.length_append, length_delimit]
    dsimp only [f0, f1, a1, a2] at h₃ h₄ h₅ h₆ ⊢
    omega
  · simp only [List.length_append, length_delimit]
    dsimp only [f0, f1, a1, a2] at h₃ h₅ ⊢
    omega

private theorem polyStepGain : IsPolyTime stepGain := by
  have hacc := polyF0
  have hcs := polyF1
  have hrs := polyA2
  have hc := hcs.comp polyF0
  have hr := hrs.comp polyF0
  have hcov := polyHead (hr.comp polyF1)
  have hacc' := polyIte hcov (polyNatAdd hacc (hc.comp polyF0)) hacc
  exact polyIte (combine Bool.or (hcs.comp polyIsEmpty) (hrs.comp polyIsEmpty))
    (polyPack hacc (polyPack (polyConst []) (polyConst [])))
    (polyPack hacc' (polyPack (hcs.comp polyA1) (hrs.comp polyA1)))

private theorem stepGain_iterate :
    ∀ (k : ℕ) (cb rb : List (List Bool)) (cs : List (ℕ × ℕ × ℕ)) (rs : List CovCert) (acc : ℕ),
      List.Forall₂ (fun b c => bitDecode (α := ℕ × ℕ × ℕ) b = some c) cb cs →
      List.Forall₂ (fun b r => bitDecode (α := CovCert) b = some r) rb rs →
      cb.length + 1 ≤ k →
      stepGain^[k] (delimit (encodeNat acc) ++
          (delimit (cb.map delimit).flatten ++ (rb.map delimit).flatten)) =
        delimit (encodeNat (acc + coveredGain cs rs)) ++ (delimit [] ++ [])
  | 0, _, _, _, _, _, _, _, hk => by omega
  | k + 1, [], rb, [], _, acc, .nil, _, _ => by
    have hfix : stepGain (delimit (encodeNat acc) ++ (delimit [] ++ [])) =
        delimit (encodeNat acc) ++ (delimit [] ++ []) := by
      simp only [stepGain, f0, f1, a2, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        Bool.true_or, ↓reduceIte]
    have h1 : stepGain (delimit (encodeNat acc) ++ (delimit [] ++ (rb.map delimit).flatten)) =
        delimit (encodeNat acc) ++ (delimit [] ++ []) := by
      simp only [stepGain, f0, f1, a2, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        Bool.true_or, ↓reduceIte]
    rw [Function.iterate_succ_apply, List.map_nil, List.flatten_nil, h1,
      Function.iterate_fixed hfix k]
    simp [coveredGain]
  | k + 1, c :: cb, [], _ :: _, [], acc, .cons _ _, .nil, _ => by
    have hfix : stepGain (delimit (encodeNat acc) ++ (delimit [] ++ [])) =
        delimit (encodeNat acc) ++ (delimit [] ++ []) := by
      simp only [stepGain, f0, f1, a2, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        Bool.true_or, ↓reduceIte]
    have h1 : stepGain (delimit (encodeNat acc) ++
        (delimit ((c :: cb).map delimit).flatten ++ [])) =
        delimit (encodeNat acc) ++ (delimit [] ++ []) := by
      simp only [stepGain, f0, f1, a2, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        Bool.or_true, ↓reduceIte]
    rw [Function.iterate_succ_apply, List.map_nil, List.flatten_nil, h1,
      Function.iterate_fixed hfix k]
    simp [coveredGain]
  | k + 1, cb₀ :: cb, rb₀ :: rb, c :: cs, r :: rs, acc, .cons hc hcs, .cons hr hrs, hk => by
    rw [Function.iterate_succ_apply]
    obtain ⟨hw, -, -⟩ := decode_triple_fields hc
    obtain ⟨-, hcov, -, -, -⟩ := decode_five_fields hr
    have ew := decodeNat_eq_of_decode hw
    have ecov := bool_eq_of_decode hcov
    have hne1 : (delimit cb₀ ++ (cb.map delimit).flatten).isEmpty = false := by
      cases cb₀ <;> simp [delimit]
    have hne2 : (delimit rb₀ ++ (rb.map delimit).flatten).isEmpty = false := by
      cases rb₀ <;> simp [delimit]
    have h1 : stepGain (delimit (encodeNat acc) ++
        (delimit ((cb₀ :: cb).map delimit).flatten ++ ((rb₀ :: rb).map delimit).flatten)) =
        delimit (encodeNat (acc + if r.2.1 then c.1 else 0)) ++
          (delimit (cb.map delimit).flatten ++ (rb.map delimit).flatten) := by
      simp only [stepGain, f0, f1, a1, a2, List.map_cons, List.flatten_cons, firstFrame_delimit,
        afterFrame_delimit, hne1, hne2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      change delimit (if (f1 rb₀).headD false = true then natAdd (encodeNat acc) (f0 cb₀)
        else encodeNat acc) ++ _ = _
      rw [ecov]
      cases r.2.1 with
      | false => simp
      | true => simp [natAdd_eq, decode_encodeNat, ew]
    rw [h1, stepGain_iterate k cb rb cs rs (acc + if r.2.1 then c.1 else 0) hcs hrs
      (by simp only [List.length_cons] at hk; omega)]
    simp only [coveredGain, Nat.add_assoc]

private def sumGainRaw (cs rs : List Bool) : List Bool :=
  let t := delimit [] ++ (delimit cs ++ rs)
  f0 (stepGain^[(bitEncode t).length + 1] t)

private theorem polySumGainRaw {cs rs : List Bool → List Bool} (hcs : IsPolyTime cs)
    (hrs : IsPolyTime rs) : IsPolyTime (fun s => sumGainRaw (cs s) (rs s)) := by
  have hinit : IsPolyTime (fun s => delimit [] ++ (delimit (cs s) ++ rs s)) :=
    polyPack (polyConst []) (polyPack hcs hrs)
  have hiter := IsPolyTime.iterate polyStepGain 18 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepGain t
    omega
  exact (hinit.comp hiter).comp polyF0

private theorem sumGainRaw_decode {cx rx : List Bool} {cs : List (ℕ × ℕ × ℕ)} {rs : List CovCert}
    (hc : bitDecode (α := List (ℕ × ℕ × ℕ)) cx = some cs)
    (hr : bitDecode (α := List CovCert) rx = some rs) :
    sumGainRaw cx rx = encodeNat (coveredGain cs rs) := by
  change (undelimitBlocks cx).bind (List.mapM bitDecode) = some cs at hc
  change (undelimitBlocks rx).bind (List.mapM bitDecode) = some rs at hr
  obtain ⟨cb, hcb, hcm⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨rb, hrb, hrm⟩ := Option.bind_eq_some_iff.mp hr
  have hfc := List.mapM_eq_some_iff_forall₂.mp hcm
  have hfr := List.mapM_eq_some_iff_forall₂.mp hrm
  have exc := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hcb
  have exr := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hrb
  have hlen : cb.length + 1 ≤ (bitEncode (delimit [] ++ (delimit cx ++ rx))).length + 1 := by
    have hbl := Cslib.Complexity.PolynomialEncoding.blocks_length_le hcb
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega
  have h0 : ([] : List Bool) = encodeNat 0 := rfl
  simp only [sumGainRaw]
  have hstep : stepGain^[(bitEncode (delimit [] ++ (delimit cx ++ rx))).length + 1]
      (delimit [] ++ (delimit cx ++ rx)) =
      delimit (encodeNat (0 + coveredGain cs rs)) ++ (delimit [] ++ []) := by
    conv_lhs => rw [exc, exr, h0]
    exact stepGain_iterate _ cb rb cs rs 0 hfc hfr (by rw [← exc, ← exr, ← h0]; exact hlen)
  rw [hstep]
  simp [f0]

/-- Raw edge membership test, read on `delimit (delimit u ++ delimit w ++ l) ++ e`. -/
private def edgeMatchRaw (k e : List Bool) : Bool :=
  let u := f0 k
  let w := f1 k
  let l := a2 k
  ((decide (decodeNat (f0 e) = decodeNat u) && decide (decodeNat (f1 e) = decodeNat w)) ||
    (decide (decodeNat (f0 e) = decodeNat w) && decide (decodeNat (f1 e) = decodeNat u))) &&
    decide (decodeNat (a2 e) = decodeNat l)

private def hasEdgeRaw (edges u w l : List Bool) : Bool :=
  anyF edgeMatchRaw (delimit u ++ (delimit w ++ l)) edges

private def edgesDisjointRaw (e₁ e₂ : List Bool) : Bool :=
  !(decide (decodeNat (f0 e₁) = decodeNat (f0 e₂)) &&
      decide (decodeNat (f1 e₁) = decodeNat (f1 e₂))) &&
    !(decide (decodeNat (f0 e₁) = decodeNat (f1 e₂)) &&
      decide (decodeNat (f1 e₁) = decodeNat (f0 e₂)))

private def edgeBoundsRaw (N e : List Bool) : Bool :=
  decide (decodeNat (f0 e) < decodeNat N) && decide (decodeNat (f1 e) < decodeNat N) &&
    !decide (decodeNat (f0 e) = decodeNat (f1 e))

private def custPosRaw (_ c : List Bool) : Bool :=
  !(f1 c).isEmpty && !(a2 c).isEmpty

private def wellFormedRaw (x : List Bool) : Bool :=
  pairwiseF edgesDisjointRaw (f1 x) &&
    allF edgeBoundsRaw (f0 x) (f1 x) &&
    frameCountEq (f0 x) (f2 x) &&
    allF custPosRaw [] (f2 x)

/-- Facility check on raw `delimit N ++ E` and raw facility `f`. -/
private def facOkRaw (ctx f : List Bool) : Bool :=
  let N := f0 ctx
  let E := a1 ctx
  let fa := f0 f
  let fb := f1 f
  let d := f2 f
  let num := f3 f
  let den := a4 f
  !den.isEmpty &&
    ((decide (decodeNat fa < decodeNat N) && decide (decodeNat fa = decodeNat fb) &&
        d.isEmpty && num.isEmpty) ||
      (hasEdgeRaw E fa fb d && !decide (decodeNat (natMul den d) < decodeNat num)))

/-- Coverage check on raw `delimit E ++ F`, raw customer `c`, and raw record `r`. -/
private def covOkRaw (ctx c r : List Bool) : Bool :=
  let E := f0 ctx
  let F := a1 ctx
  let v := f0 r
  let cov := (f1 r).headD false
  let j := f2 r
  let side := (f3 r).headD false
  let walk := a4 r
  if !cov then true
  else
    frameLt j F &&
      let fac := frameAt j F
      let fa := f0 fac
      let fb := f1 fac
      let d := f2 fac
      let num := f3 fac
      let den := a4 fac
      let endpt := if side then fb else fa
      let wr := walkRunRaw v walk
      let L := f2 wr
      ((f0 wr).headD false && decide (decodeNat (f1 wr) = decodeNat endpt)) &&
        allF (fun E' s => hasEdgeRaw E' (f0 s) (f1 s) (a2 s)) E walk &&
        if side then
          decide (decodeNat (natMul (natMul (natAdd L d) den) (a2 c)) <
            decodeNat (natAdd (natMul (f1 c) den) (natMul num (a2 c))))
        else
          decide (decodeNat (natMul (natAdd (natMul L den) num) (a2 c)) <
            decodeNat (natMul (f1 c) den))

/-- The full check on raw bit strings `x` and `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  wellFormedRaw x && !frameLt (f3 x) (f0 w) &&
    allF facOkRaw (delimit (f0 x) ++ f1 x) (f0 w) &&
    seqZeroRaw (a1 w) &&
    all2 covOkRaw (delimit (f1 x) ++ f0 w) (f2 x) (a1 w) &&
    !decide (decodeNat (sumGainRaw (f2 x) (a1 w)) < decodeNat (a4 x))

/-- **The verifier.** Both instance and certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumCoverageLocationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### Equivalence between raw and decoded checks -/

private theorem hasEdgeRaw_eq {E u w l : List Bool} {edges : List (ℕ × ℕ × ℕ)}
    (hE : bitDecode E = some edges) :
    hasEdgeRaw E u w l = hasEdge edges (decodeNat u) (decodeNat w) (decodeNat l) := by
  simp only [hasEdgeRaw, hasEdge]
  rw [anyF_decode hE]
  intro e ep he
  obtain ⟨h1, h2, h3⟩ := decode_triple_fields he
  have hk0 : f0 (delimit u ++ (delimit w ++ l)) = u := firstFrame_delimit _ _
  have hk1 : f1 (delimit u ++ (delimit w ++ l)) = w := by simp [f1]
  have hk2 : a2 (delimit u ++ (delimit w ++ l)) = l := by simp [a2]
  simp only [edgeMatchRaw, hk0, hk1, hk2, decodeNat_eq_of_decode h1, decodeNat_eq_of_decode h2,
    decodeNat_eq_of_decode h3]

private theorem wellFormedRaw_eq {x : List Bool} {i : MaximumCoverageLocationInstance}
    (hx : bitDecode x = some i) : wellFormedRaw x = wellFormedBool i := by
  obtain ⟨n, edges, customers, p, W⟩ := i
  obtain ⟨hN, hE, hC, -, -⟩ := decode_five_fields hx
  have en := decodeNat_eq_of_decode hN
  simp only [wellFormedRaw, wellFormedBool]
  have h1 : pairwiseF edgesDisjointRaw (f1 x) = listPairwiseBool edgesDisjoint edges := by
    rw [pairwiseF_decode hE]
    intro b₁ b₂ e₁ e₂ hb₁ hb₂
    obtain ⟨h1a, h1b, -⟩ := decode_triple_fields hb₁
    obtain ⟨h2a, h2b, -⟩ := decode_triple_fields hb₂
    simp only [edgesDisjointRaw, edgesDisjoint, decodeNat_eq_of_decode h1a,
      decodeNat_eq_of_decode h1b, decodeNat_eq_of_decode h2a, decodeNat_eq_of_decode h2b]
  have h2 : allF edgeBoundsRaw (f0 x) (f1 x) =
      edges.all fun e => decide (e.1 < n) && decide (e.2.1 < n) && !decide (e.1 = e.2.1) := by
    rw [allF_decode hE]
    intro b e hb
    obtain ⟨ha, hc, -⟩ := decode_triple_fields hb
    simp only [edgeBoundsRaw, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hc, en]
  have h3 : frameCountEq (f0 x) (f2 x) = decide (customers.length = n) := by
    rw [frameCountEq_decode hC, en]
  have h4 : allF custPosRaw [] (f2 x) =
      customers.all fun c => !decide (c.2.1 = 0) && !decide (c.2.2 = 0) := by
    rw [allF_decode hC]
    intro b c hb
    obtain ⟨-, ha, hc⟩ := decode_triple_fields hb
    have ea := decodeNat_eq_of_decode ha
    have ec := decodeNat_eq_of_decode hc
    simp only [custPosRaw, ← ea, ← ec, decodeNat_eq_zero_iff]
    cases f1 b <;> cases a2 b <;> rfl
  rw [h1, h2, h3, h4]

private theorem facOkRaw_eq {N E f : List Bool} {edges : List (ℕ × ℕ × ℕ)} {fc : FacCert}
    (hE : bitDecode E = some edges) (hf : bitDecode f = some fc) :
    facOkRaw (delimit N ++ E) f = facOk (decodeNat N) edges fc := by
  obtain ⟨fa, fb, d, num, den⟩ := fc
  obtain ⟨h1, h2, h3, h4, h5⟩ := decode_five_fields hf
  have e1 := decodeNat_eq_of_decode h1
  have e2 := decodeNat_eq_of_decode h2
  have e3 := decodeNat_eq_of_decode h3
  have e4 := decodeNat_eq_of_decode h4
  have e5 := decodeNat_eq_of_decode h5
  have hctx0 : f0 (delimit N ++ E) = N := firstFrame_delimit N E
  have hctx1 : a1 (delimit N ++ E) = E := afterFrame_delimit N E
  simp only [facOkRaw, facOk, hctx0, hctx1]
  rw [hasEdgeRaw_eq hE, natMul, decode_encodeNat, e1, e2, e3, e4, e5]
  have hd0 : (f2 f).isEmpty = decide (d = 0) := by
    simp only [← e3, decodeNat_eq_zero_iff]; cases f2 f <;> rfl
  have hnum0 : (f3 f).isEmpty = decide (num = 0) := by
    simp only [← e4, decodeNat_eq_zero_iff]; cases f3 f <;> rfl
  have hden0 : (a4 f).isEmpty = decide (den = 0) := by
    simp only [← e5, decodeNat_eq_zero_iff]; cases a4 f <;> rfl
  rw [hd0, hnum0, hden0]

private theorem covOkRaw_eq {E F c r : List Bool} {edges : List (ℕ × ℕ × ℕ)} {fs : List FacCert}
    {cust : ℕ × ℕ × ℕ} {rec : CovCert}
    (hE : bitDecode E = some edges) (hF : bitDecode F = some fs)
    (hc : bitDecode c = some cust) (hr : bitDecode r = some rec) :
    covOkRaw (delimit E ++ F) c r = covOk edges fs cust rec := by
  obtain ⟨w, a, b⟩ := cust
  obtain ⟨v, cov, j, side, walk⟩ := rec
  obtain ⟨hcw, hca, hcb⟩ := decode_triple_fields hc
  obtain ⟨hrv, hrcov, hrj, hrside, hrwalk⟩ := decode_five_fields hr
  have ev := decodeNat_eq_of_decode hrv
  have ecov := bool_eq_of_decode hrcov
  have ej := decodeNat_eq_of_decode hrj
  have eside := bool_eq_of_decode hrside
  have ea := decodeNat_eq_of_decode hca
  have eb := decodeNat_eq_of_decode hcb
  simp only [covOkRaw, covOk]
  have hctx0 : f0 (delimit E ++ F) = E := firstFrame_delimit E F
  have hctx1 : a1 (delimit E ++ F) = F := afterFrame_delimit E F
  rw [hctx0, hctx1, ecov, List.headD_cons]
  cases cov with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, frameLt_decode hF, ej]
    by_cases hj : j < fs.length
    · simp only [hj, decide_true, Bool.true_and]
      have hfac := frameAt_decode hF (by rw [ej]; exact hj)
      simp only [ej] at hfac
      rw [List.getD_eq_getElem _ _ hj]
      generalize fs[j] = fac at hfac ⊢
      obtain ⟨fa, fb, d, num, den⟩ := fac
      obtain ⟨hfa, hfb, hd, hnum, hden⟩ := decode_five_fields hfac
      have efa := decodeNat_eq_of_decode hfa
      have efb := decodeNat_eq_of_decode hfb
      have ed := decodeNat_eq_of_decode hd
      have enum := decodeNat_eq_of_decode hnum
      have eden := decodeNat_eq_of_decode hden
      -- Evaluate `walkRunRaw (f0 r) (a4 r)`.
      have hwalk' := hrwalk
      change (undelimitBlocks (a4 r)).bind (List.mapM bitDecode) = some walk at hwalk'
      obtain ⟨wb, hwb, hwm⟩ := Option.bind_eq_some_iff.mp hwalk'
      have hfw := List.mapM_eq_some_iff_forall₂.mp hwm
      have exw := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hwb
      have hwlen : wb.length ≤ (bitEncode (stWalk true (f0 r) [] (a4 r))).length + 1 := by
        have hbl := Cslib.Complexity.PolynomialEncoding.blocks_length_le hwb
        rw [length_bitEncode_bits]
        simp only [stWalk, List.length_append, length_delimit]
        omega
      have h0 : ([] : List Bool) = encodeNat 0 := rfl
      obtain ⟨cur', hcur', hwr⟩ :=
        stepWalk_iterate ((bitEncode (stWalk true (f0 r) [] (a4 r))).length + 1)
          wb walk true (f0 r) 0 hfw hwlen
      have hwr_eq : walkRunRaw (f0 r) (a4 r) =
          stWalk (walkFold true v 0 walk).1 cur' (encodeNat (walkFold true v 0 walk).2.2) [] := by
        simp only [walkRunRaw]
        conv_lhs => arg 3; rw [exw, h0]
        rw [ev] at hwr
        exact hwr
      rw [ev] at hcur'
      have hall_steps : allF (fun E' s => hasEdgeRaw E' (f0 s) (f1 s) (a2 s)) E (a4 r) =
          walk.all (fun s => hasEdge edges s.1 s.2.1 s.2.2) := by
        rw [allF_decode hrwalk]
        intro sb step hsb
        obtain ⟨hs1, hs2, hs3⟩ := decode_triple_fields hsb
        rw [hasEdgeRaw_eq hE, decodeNat_eq_of_decode hs1, decodeNat_eq_of_decode hs2,
          decodeNat_eq_of_decode hs3]
      rw [hwr_eq, hall_steps, eside, List.headD_cons]
      have hwf0 : (f0 (stWalk (walkFold true v 0 walk).1 cur'
          (encodeNat (walkFold true v 0 walk).2.2) [])).headD false =
          (walkFold true v 0 walk).1 := by
        simp [stWalk, f0]
      have hwf1 : f1 (stWalk (walkFold true v 0 walk).1 cur'
          (encodeNat (walkFold true v 0 walk).2.2) []) = cur' := by
        simp [stWalk, f1]
      have hwf2 : f2 (stWalk (walkFold true v 0 walk).1 cur'
          (encodeNat (walkFold true v 0 walk).2.2) []) =
          encodeNat (walkFold true v 0 walk).2.2 := by
        simp only [stWalk, f2, afterFrame_delimit, firstFrame_delimit]
      rw [hwf0, hwf1, hwf2]
      cases side with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hch, hsl⟩ := walkFold_eq walk true v 0 fa
        simp only [Bool.true_and, Nat.zero_add] at hch hsl
        rw [hcur', efa, hch, natMul, natAdd_eq, natMul, natMul, decode_encodeNat,
          decode_encodeNat, decode_encodeNat, decode_encodeNat, decode_encodeNat, hsl, eden,
          enum, eb, ea]
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hch, hsl⟩ := walkFold_eq walk true v 0 fb
        simp only [Bool.true_and, Nat.zero_add] at hch hsl
        rw [hcur', efb, hch, natAdd_eq, natMul, natMul, natAdd_eq, natMul, natMul,
          decode_encodeNat, decode_encodeNat, decode_encodeNat, decode_encodeNat, decode_encodeNat,
          decode_encodeNat, decode_encodeNat, hsl, ed, eden, eb, ea, enum]
    · simp [hj]

private theorem checkRaw_eq {x w : List Bool} {i : MaximumCoverageLocationInstance}
    {cert : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    checkRaw x w = check i cert := by
  obtain ⟨n, edges, customers, p, W⟩ := i
  obtain ⟨F, covs⟩ := cert
  obtain ⟨hN, hE, hC, hP, hW⟩ := decode_five_fields hx
  obtain ⟨hF, hR⟩ := decode_pair_fields hw
  have hF' : bitDecode (f0 w) = some F := hF
  have hR' : bitDecode (a1 w) = some covs := hR
  have en := decodeNat_eq_of_decode hN
  have ep := decodeNat_eq_of_decode hP
  have eW := decodeNat_eq_of_decode hW
  simp only [checkRaw, check, wellFormedRaw_eq hx, frameLt_decode hF', ep,
    allF_decode hF' (fun b f hb => facOkRaw_eq hE hb), en, seqZeroRaw_decode hR',
    all2_decode hC hR' (fun c r cu rc hc hr => covOkRaw_eq hE hF' hc hr),
    sumGainRaw_decode hC hR', decode_encodeNat, eW]
  cases wellFormedBool (n, edges, customers, p, W) <;>
    cases decide (p < F.length) <;>
    cases F.all (facOk n edges) <;>
    cases seqFrom 0 covs <;>
    cases decide (customers.length = covs.length) <;>
    cases (customers.zip covs).all (fun p => covOk edges F p.1 p.2) <;>
    cases decide (coveredGain customers covs < W) <;> rfl

private theorem verify_of_decode {x w : List Bool} {i : MaximumCoverageLocationInstance}
    {cert : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    verify (x, w) = check i cert := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyEdgeMatchRaw :
    IsPolyTime (fun s => edgeMatchRaw (firstFrame s) (afterFrame s)) := by
  have hk := polyF0
  have he := polyA1
  have hu := hk.comp polyF0
  have hw := hk.comp polyF1
  have hl := hk.comp polyA2
  have he0 := he.comp polyF0
  have he1 := he.comp polyF1
  have he2 := he.comp polyA2
  exact combine Bool.and
    (combine Bool.or
      (combine Bool.and (polyNatEq he0 hu) (polyNatEq he1 hw))
      (combine Bool.and (polyNatEq he0 hw) (polyNatEq he1 hu)))
    (polyNatEq he2 hl)

private theorem polyHasEdgeRaw {edges u w l : List Bool → List Bool} (hE : IsPolyTime edges)
    (hu : IsPolyTime u) (hw : IsPolyTime w) (hl : IsPolyTime l) :
    IsPolyTime (fun s => hasEdgeRaw (edges s) (u s) (w s) (l s)) :=
  polyAnyF polyEdgeMatchRaw (polyPack hu (polyPack hw hl)) hE

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime (fun s => checkRaw (X s) (W s)) := by
  have hDisj : IsPolyTime (fun s => edgesDisjointRaw (firstFrame s) (afterFrame s)) :=
    combine Bool.and
      (polyNotB (combine Bool.and (polyNatEq (polyF0.comp polyF0) (polyA1.comp polyF0))
        (polyNatEq (polyF0.comp polyF1) (polyA1.comp polyF1))))
      (polyNotB (combine Bool.and (polyNatEq (polyF0.comp polyF0) (polyA1.comp polyF1))
        (polyNatEq (polyF0.comp polyF1) (polyA1.comp polyF0))))
  have hEB : IsPolyTime (fun s => edgeBoundsRaw (firstFrame s) (afterFrame s)) :=
    combine Bool.and
      (combine Bool.and (polyNatLt (polyA1.comp polyF0) polyF0)
        (polyNatLt (polyA1.comp polyF1) polyF0))
      (polyNotB (polyNatEq (polyA1.comp polyF0) (polyA1.comp polyF1)))
  have hCP : IsPolyTime (fun s => custPosRaw (firstFrame s) (afterFrame s)) :=
    combine Bool.and (polyNotB ((polyA1.comp polyF1).comp polyIsEmpty))
      (polyNotB ((polyA1.comp polyA2).comp polyIsEmpty))
  have hWF : IsPolyTime (fun s => wellFormedRaw (X s)) :=
    combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyPairwiseF hDisj (hX.comp polyF1))
          (polyAllF hEB (hX.comp polyF0) (hX.comp polyF1)))
        (polyFrameCountEq (hX.comp polyF0) (hX.comp polyF2)))
      (polyAllF hCP (polyConst []) (hX.comp polyF2))
  have hFacOk : IsPolyTime (fun s => facOkRaw (firstFrame s) (afterFrame s)) := by
    have hN := polyF0.comp polyF0
    have hE := polyF0.comp polyA1
    have hf := polyA1
    have hfa := hf.comp polyF0
    have hfb := hf.comp polyF1
    have hd := hf.comp polyF2
    have hnum := hf.comp polyF3
    have hden := hf.comp polyA4
    exact combine Bool.and (polyNotB (hden.comp polyIsEmpty))
      (combine Bool.or
        (combine Bool.and
          (combine Bool.and (combine Bool.and (polyNatLt hfa hN) (polyNatEq hfa hfb))
            (hd.comp polyIsEmpty))
          (hnum.comp polyIsEmpty))
        (combine Bool.and (polyHasEdgeRaw hE hfa hfb hd)
          (polyNotB (polyNatLt (polyNatMul hden hd) hnum))))
  have hStepInE : IsPolyTime (fun s =>
      hasEdgeRaw (firstFrame s) (f0 (afterFrame s)) (f1 (afterFrame s)) (a2 (afterFrame s))) :=
    polyHasEdgeRaw polyF0 (polyA1.comp polyF0) (polyA1.comp polyF1) (polyA1.comp polyA2)
  have hCovOk : IsPolyTime (fun s =>
      covOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s))) := by
    have hctx := polyF0
    have hE := hctx.comp polyF0
    have hF := hctx.comp polyA1
    have hc := polyF1
    have hr := polyA2
    have hv := hr.comp polyF0
    have hcov := polyHead (hr.comp polyF1)
    have hj := hr.comp polyF2
    have hside := polyHead (hr.comp polyF3)
    have hwalk := hr.comp polyA4
    have hfac := polyFrameAt hj hF
    have hfa := hfac.comp polyF0
    have hfb := hfac.comp polyF1
    have hd := hfac.comp polyF2
    have hnum := hfac.comp polyF3
    have hden := hfac.comp polyA4
    have hendpt := polyIte hside hfb hfa
    have hwr := polyWalkRunRaw hv hwalk
    have hL := hwr.comp polyF2
    have hchain := combine Bool.and (polyHead (hwr.comp polyF0))
      (polyNatEq (hwr.comp polyF1) hendpt)
    have hsteps := polyAllF (P := fun E' s => hasEdgeRaw E' (f0 s) (f1 s) (a2 s)) hStepInE hE hwalk
    have ha := hc.comp polyF1
    have hb := hc.comp polyA2
    have hineqT := polyNatLt (polyNatMul (polyNatMul (polyNatAdd hL hd) hden) hb)
      (polyNatAdd (polyNatMul ha hden) (polyNatMul hnum hb))
    have hineqF := polyNatLt (polyNatMul (polyNatAdd (polyNatMul hL hden) hnum) hb)
      (polyNatMul ha hden)
    have hineq := polyIteB hside hineqT hineqF
    have hbody := combine Bool.and (polyFrameLt hj hF)
      (combine Bool.and (combine Bool.and hchain hsteps) hineq)
    exact polyIteB (polyNotB hcov) (polyHead (polyConst [true])) hbody
  have hX0 := hX.comp polyF0
  have hX1 := hX.comp polyF1
  have hX2 := hX.comp polyF2
  have hX3 := hX.comp polyF3
  have hX4 := hX.comp polyA4
  have hW0 := hW.comp polyF0
  have hW1 := hW.comp polyA1
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and hWF (polyNotB (polyFrameLt hX3 hW0)))
          (polyAllF hFacOk (polyPack hX0 hX1) hW0))
        (polySeqZeroRaw hW1))
      (polyAll2 hCovOk (polyPack hX1 hW0) hX2 hW1))
    (polyNotB (polyNatLt (polySumGainRaw hX2 hW1) hX4))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hnat3 : PolyDecodable (ℕ × ℕ × ℕ) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hinst : PolyDecodable MaximumCoverageLocationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hnat3)
        (polyDecodable_prod (polyDecodable_list hnat3)
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hfac : PolyDecodable FacCert :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcov : PolyDecodable CovCert :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_bool
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_bool (polyDecodable_list hnat3))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hfac) (polyDecodable_list hcov)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Polynomial certificate length bound -/

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (as : List α) (B : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ B) :
    (bitEncode as).length ≤ as.length * (2 * B + 1) := by
  induction as with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a (by simp)
    have hrest := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_bitEncode_five {α β γ δ ε : Type} [BitstringEncoding α]
    [BitstringEncoding β] [BitstringEncoding γ] [BitstringEncoding δ] [BitstringEncoding ε]
    (a : α) (b : β) (c : γ) (d : δ) (e : ε) :
    (bitEncode (a, b, c, d, e)).length =
      2 * (bitEncode a).length + 2 * (bitEncode b).length + 2 * (bitEncode c).length +
        2 * (bitEncode d).length + (bitEncode e).length + 4 := by
  change (delimit (bitEncode a) ++
    (delimit (bitEncode b) ++
      (delimit (bitEncode c) ++ (delimit (bitEncode d) ++ bitEncode e)))).length = _
  simp only [List.length_append, length_delimit]
  omega

private theorem length_bitEncode_triple_nat (s : ℕ × ℕ × ℕ) :
    (bitEncode s).length = 2 * s.1.size + 2 * s.2.1.size + s.2.2.size + 2 := by
  change (delimit (bitEncode s.1) ++ (delimit (bitEncode s.2.1) ++ bitEncode s.2.2)).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem length_certificate_le_of_decode {x : List Bool}
    {i : MaximumCoverageLocationInstance} {cert : Certificate}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hFlen : cert.1.length ≤ i.1)
    (hF : ∀ f ∈ cert.1, f.1 < i.1 ∧ f.2.1 < i.1 ∧
      (f.2.2.1 = 0 ∨ ∃ e ∈ i.2.1, f.2.2.1 = e.2.2) ∧
      (f.2.2.2.2 = 1 ∨ ∃ c₁ ∈ i.2.2.1, ∃ c₂ ∈ i.2.2.1, f.2.2.2.2 = 2 * c₁.2.2 * c₂.2.2) ∧
      f.2.2.2.1 ≤ f.2.2.2.2 * f.2.2.1)
    (hRlen : cert.2.length = i.1)
    (hR : ∀ r ∈ cert.2, r.1 < i.1 ∧ r.2.2.1 < max 1 cert.1.length ∧ r.2.2.2.2.length ≤ i.1 ∧
      ∀ s ∈ r.2.2.2.2, s.1 < i.1 ∧ s.2.1 < i.1 ∧ ∃ e ∈ i.2.1, s.2.2 = e.2.2) :
    (bitEncode cert).length ≤ 120 * (x.length + 1) ^ 3 := by
  obtain ⟨n, edges, customers, p, W⟩ := i
  obtain ⟨Np, r1, rfl, hNp, hr1⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, r2, rfl, hEp, hr2⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr1
  obtain ⟨Cp, r3, rfl, hCp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr2
  set X := (delimit Np ++ (delimit Ep ++ (delimit Cp ++ r3))).length
  have hNp_le : Np.length ≤ X := by
    simp only [X, List.length_append, length_delimit]; omega
  have hEp_le : Ep.length ≤ X := by
    simp only [X, List.length_append, length_delimit]; omega
  have hCp_le : Cp.length ≤ X := by
    simp only [X, List.length_append, length_delimit]; omega
  have hn_le : n ≤ X := by
    have hcl : customers.length ≤ Cp.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hCp
    have hcn : customers.length = n := hw.2.1
    omega
  have hnsz : n.size ≤ X + 1 := by
    have h := size_decodeNat_le Np
    rw [decodeNat_eq_of_decode hNp] at h
    omega
  have hedge_sz : ∀ e ∈ edges, e.2.2.size ≤ X + 1 := fun e he =>
    (size_of_decoded_triple_list hEp e he).2.2.trans (by omega)
  have hcust_sz : ∀ c ∈ customers, c.2.2.size ≤ X + 1 := fun c hc =>
    (size_of_decoded_triple_list hCp c hc).2.2.trans (by omega)
  have hF_item : ∀ f ∈ cert.1, (bitEncode f).length ≤ 14 * X + 24 := by
    intro f hf
    obtain ⟨hfa, hfb, hd, hden, hnum⟩ := hF f hf
    have sfa : f.1.size ≤ X + 1 := (Nat.size_le_size hfa.le).trans hnsz
    have sfb : f.2.1.size ≤ X + 1 := (Nat.size_le_size hfb.le).trans hnsz
    have sd : f.2.2.1.size ≤ X + 1 := by
      rcases hd with h0 | ⟨e, he, h0⟩
      · rw [h0]; simp
      · rw [h0]; exact hedge_sz e he
    have sden : f.2.2.2.2.size ≤ 2 * X + 4 := by
      rcases hden with h1 | ⟨c₁, hc₁, c₂, hc₂, h1⟩
      · rw [h1]; simp
      · rw [h1]
        have s1 := hcust_sz c₁ hc₁
        have s2 := hcust_sz c₂ hc₂
        calc (2 * c₁.2.2 * c₂.2.2).size ≤ (2 * c₁.2.2).size + c₂.2.2.size := size_mul_le _ _
          _ ≤ (2 : ℕ).size + c₁.2.2.size + c₂.2.2.size :=
            Nat.add_le_add_right (size_mul_le 2 c₁.2.2) _
          _ ≤ 2 * X + 4 := by simp only [show (2 : ℕ).size = 2 by decide]; omega
    have snum : f.2.2.2.1.size ≤ 3 * X + 5 :=
      (Nat.size_le_size hnum).trans ((size_mul_le _ _).trans (by omega))
    rw [length_bitEncode_five f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2]
    simp only [BinaryNatEncoding.length_bitEncode]
    omega
  have hF_len_bits : (bitEncode cert.1).length ≤ X * (28 * X + 49) :=
    (length_bitEncode_list_le cert.1 (14 * X + 24) hF_item).trans
      (Nat.mul_le_mul (hFlen.trans hn_le) (by omega))
  have hR_item : ∀ r ∈ cert.2, (bitEncode r).length ≤ 10 * X ^ 2 + 19 * X + 12 := by
    intro r hr
    obtain ⟨hrv, hrj, hrwlen, hrsteps⟩ := hR r hr
    have sv : r.1.size ≤ X + 1 := (Nat.size_le_size hrv.le).trans hnsz
    have sj : r.2.2.1.size ≤ X + 1 := by
      have : r.2.2.1 ≤ max 1 n := by omega
      rcases le_total 1 n with h1n | hn1
      · rw [max_eq_right h1n] at this; exact (Nat.size_le_size this).trans hnsz
      · rw [max_eq_left hn1] at this
        exact (Nat.size_le_size this).trans (by simp [show (1 : ℕ).size = 1 by decide])
    have hstep_bits : ∀ s ∈ r.2.2.2.2, (bitEncode s).length ≤ 5 * X + 7 := by
      intro s hs
      obtain ⟨hs1, hs2, e, he, hse⟩ := hrsteps s hs
      have s1 : s.1.size ≤ X + 1 := (Nat.size_le_size hs1.le).trans hnsz
      have s2 : s.2.1.size ≤ X + 1 := (Nat.size_le_size hs2.le).trans hnsz
      have s3 : s.2.2.size ≤ X + 1 := hse ▸ hedge_sz e he
      rw [length_bitEncode_triple_nat]
      omega
    have hwalk_bits : (bitEncode r.2.2.2.2).length ≤ X * (10 * X + 15) :=
      (length_bitEncode_list_le r.2.2.2.2 (5 * X + 7) hstep_bits).trans
        (Nat.mul_le_mul (hrwlen.trans hn_le) (by omega))
    rw [length_bitEncode_five r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2]
    have hb1 : (bitEncode r.2.1).length = 1 := by cases r.2.1 <;> rfl
    have hb2 : (bitEncode r.2.2.2.1).length = 1 := by cases r.2.2.2.1 <;> rfl
    simp only [BinaryNatEncoding.length_bitEncode, hb1, hb2]
    nlinarith
  have hR_len_bits : (bitEncode cert.2).length ≤ X * (20 * X ^ 2 + 38 * X + 25) :=
    (length_bitEncode_list_le cert.2 (10 * X ^ 2 + 19 * X + 12) hR_item).trans
      (Nat.mul_le_mul (by omega) (by omega))
  change (delimit (bitEncode cert.1) ++ bitEncode cert.2).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### Main theorem -/

/-- **MAXIMUM COVERAGE LOCATION ON A NETWORK belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumCoverageLocation_mem_NP :
    maximumCoverageLocationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 120 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumCoverageLocationInstance) x with
  | none =>
    simp [maximumCoverageLocationDec, verify, hx]
  | some i =>
    simp only [maximumCoverageLocationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cert, hok, hFlen, hF, hRlen, hR⟩ := check_complete_bounded hw hf
      refine ⟨bitEncode cert, ?_, ?_⟩
      · simpa using length_certificate_le_of_decode hx hw hFlen hF hRlen hR
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hok
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation
