/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumCoverageLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MAXIMUM COVERAGE LOCATION ON A NETWORK belongs to NP

The verifier checks a decoded instance `(n, edges, customers, p, W)` for well-formedness
and checks two lists:
* a list `F` of at most `p` rational facility locations `(a, b, d, num, den)`, each either a vertex
  `(a, a, 0, 0, den)` with `a < n` and `0 < den`, or a point on an edge `{a, b}` of length `d` at
  distance `num / den` from `a` with `0 < den` and `num ≤ den * d`;
* one coverage record `(v, cov, facIdx, side, walk)` per customer `v = 0, …, n - 1`: when
  `cov = true`, `facIdx` names a facility in `F`, `side` selects endpoint `a` (`false`) or `b`
  (`true`), `walk` is a list of edge steps `(u, w, l)` from `v` to that endpoint, and the cleared
  strict inequality holds for the customer's radius `a_v / b_v`.

The customers marked covered must have total gain at least `W`.

For a well-formed feasible instance, choose one serving facility per covered customer and
keep the set of chosen facilities. Each edge point can be moved to an endpoint or to the
midpoint of the tightest lower and upper coverage bounds without losing any customer it
covers. The resulting offset has denominator `1` or twice the product of two customer
radius denominators. Shortening the witness walks to simple paths gives a passing
certificate of encoded length at most `120 (X + 1)³`, where `X` is the length of the
canonical instance encoding.

The polynomial-time proof uses `mem_NP_of_polyRaw` to handle decoding and canonicalization.

Source: derived here for the decision problem defined in
`CSLibExt.Complexity.NPComplete.MaximumCoverageLocationDefs`; for the underlying problem, see
N. Megiddo, E. Zemel, and S. L. Hakimi, "The maximum coverage location problem", SIAM Journal on
Algebraic and Discrete Methods 4 (1983), 253-261, doi:10.1137/0604028 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-- Decidable well-formedness check on a decoded instance. -/
private def wellFormedBool (i : MaximumCoverageLocationInstance) : Bool :=
  let pairs := i.2.1.map fun e => (e.1, e.2.1)
  (decide (pairs.dedup = pairs) &&
    i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1) &&
      !decide (e.1 = e.2.1) && !decide ((e.2.1, e.1) ∈ pairs)) &&
    decide (i.2.2.1.length = i.1) &&
    (i.2.2.1.all fun c => decide (0 < c.2.1) && decide (0 < c.2.2))

private theorem wellFormedBool_iff (i : MaximumCoverageLocationInstance) :
    wellFormedBool i = true ↔ WellFormed i := by
  simp only [wellFormedBool, WellFormed, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.dedup_eq_self, and_assoc]

/-- Facility check: either a vertex point `(a, a, 0, 0, den)` with `a < n` and `0 < den`, or an
edge point `(a, b, d, num, den)` on an edge `{a, b}` of length `d` with `0 < den` and
`num ≤ den * d`. -/
private def facOk (n : ℕ) (edges : List (ℕ × ℕ × ℕ)) (f : FacCert) : Bool :=
  let (fa, fb, d, num, den) := f
  !decide (den = 0) &&
    ((decide (fa < n) && decide (fa = fb) && decide (d = 0) && decide (num = 0)) ||
      (hasEdge edges fa fb d && !decide (den * d < num)))

/-- Walk chain check: starts at `cur`, steps connect end-to-end, ends at `target`. -/
private def chainOk (cur target : ℕ) (walk : List WalkStep) : Bool :=
  decide (cur :: walk.map (·.2.1) = walk.map (·.1) ++ [target])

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

/-- Total gain of customers marked covered in lockstep lists. -/
private def coveredGain (cs : List (ℕ × ℕ × ℕ)) (rs : List CovCert) : ℕ :=
  ((cs.zip rs).map fun p => if p.2.2.1 then p.1.1 else 0).sum

/-- Full decoded certificate check. -/
private def check (i : MaximumCoverageLocationInstance) (cert : Certificate) : Bool :=
  let (F, covs) := cert
  wellFormedBool i && !decide (i.2.2.2.1 < F.length) &&
    F.all (fun f => facOk i.1 i.2.1 f) &&
    decide (i.2.2.1.length = covs.length) &&
    decide (covs.map Prod.fst = List.range covs.length) &&
    (i.2.2.1.zip covs).all (fun p => covOk i.2.1 F p.1 p.2) &&
    !decide (coveredGain i.2.2.1 covs < i.2.2.2.2)

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : MaximumCoverageLocationInstance × Certificate => check z.1 z.2) := by
  simp only [check, wellFormedBool, facOk, covOk, hasEdge, chainOk, stepsLen, coveredGain]
  fun_prop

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
    have : u = endpt := by simpa [chainOk] using hch
    subst endpt
    exact ⟨hu, .nil, by simp [walkLength, stepsLen]⟩
  | (a, b, l) :: rest, u, endpt, hu, hch, hed => by
    simp only [chainOk, decide_eq_true_eq, List.map_cons, List.cons_append, List.cons.injEq] at hch
    simp only [List.all_cons, Bool.and_eq_true] at hed
    obtain ⟨rfl, hch'⟩ := hch
    have hmem := hasEdge_iff.mp hed.1
    have hb : b < i.1 := by
      rcases hmem with hm | hm
      · exact (hw.1.2 _ hm).2.1
      · exact (hw.1.2 _ hm).1
    obtain ⟨he, W, hW⟩ := walk_of_chain hw rest b endpt hb (decide_eq_true hch') hed.2
    have hadj : (Graph i).Adj ⟨u, hu⟩ ⟨b, hb⟩ := adj_of_mem_edges hw hmem
    refine ⟨he, .cons hadj W, ?_⟩
    simp only [walkLength, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      edgeLength_eq_of_mem (u := ⟨u, hu⟩) (v := ⟨b, hb⟩) hw hmem, stepsLen]
    rw [← walkLength, hW]; rfl

/-- Shorten any walk to a simple path of length `< i.1` without increasing its total length. -/
private theorem walk_shorten {i : MaximumCoverageLocationInstance} {u v : Fin i.1}
    (W : (Graph i).Walk u v) :
    ∃ W' : (Graph i).Walk u v, W'.length < i.1 ∧ walkLength i W' ≤ walkLength i W :=
  ⟨W.bypass, by simpa using W.bypass_isPath.length_lt,
    (W.edges_bypass_sublist_edges.map _).sum_le_sum fun _ _ => Nat.zero_le _⟩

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
  unfold coveredGain
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [← hrs, hcs]
  · intro j hj hj'
    simp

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
      have hv_id : covs[v.val].1 = v.val := by
        have h := List.getElem_of_eq hseq (i := v.val) (by simpa using hv_cov)
        rw [List.getElem_map, List.getElem_range] at h
        exact h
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
  | cons _ _ ih => simpa [walkToSteps, chainOk] using ih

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
    -- Cover the vertices served by this facility by the possibly overlapping sets `L` (through `a`)
    -- and `R` (through `b`).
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

/-! ### Completeness of the decoded check -/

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
  have hseq : covs.map Prod.fst = List.range covs.length := by
    apply List.ext_getElem (by simp)
    intro m hm _
    simp only [List.getElem_map, List.getElem_range, covs, List.getElem_ofFn, covOf]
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

/-! ### Polynomial certificate length bound -/

private theorem check_complete {i : MaximumCoverageLocationInstance}
    (hw : WellFormed i) (hf : MaximumCoverageLocationFeasible i) :
    ∃ cert : Certificate, check i cert = true ∧
      (bitEncode cert).length ≤ 120 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨n, edges, customers, p, W⟩ := i
  obtain ⟨cert, hok, hFlen, hF, hRlen, hR⟩ := check_complete_bounded hw hf
  refine ⟨cert, hok, ?_⟩
  set X := (bitEncode (n, edges, customers, p, W)).length
  have hparts : n.size ≤ X ∧ (bitEncode edges).length ≤ X ∧ (bitEncode customers).length ≤ X := by
    simp only [X, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hn_le : n ≤ X := by
    have hcn : customers.length = n := hw.2.1
    exact hcn ▸ (PolyRaw.length_le_encode_list customers).trans hparts.2.2
  have hsize {l : List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} (ht : t ∈ l)
      (hl : (bitEncode l).length ≤ X) : t.2.2.size ≤ X := by
    have h := (PolyRaw.length_encode_mem_le ht).trans hl
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at h
    omega
  have hF_item : ∀ f ∈ cert.1, (bitEncode f).length ≤ 14 * X + 10 := by
    intro f hf
    obtain ⟨hfa, hfb, hd, hden, hnum⟩ := hF f hf
    have sfa := (Nat.size_le_size hfa.le).trans hparts.1
    have sfb := (Nat.size_le_size hfb.le).trans hparts.1
    have sd : f.2.2.1.size ≤ X := by
      rcases hd with h0 | ⟨e, he, h0⟩
      · simp [h0]
      · rw [h0]; exact hsize he hparts.2.1
    have sden : f.2.2.2.2.size ≤ 2 * X + 2 := by
      rcases hden with h1 | ⟨c₁, hc₁, c₂, hc₂, h1⟩
      · simp [h1]
      · rw [h1]
        have s1 := hsize hc₁ hparts.2.2
        have s2 := hsize hc₂ hparts.2.2
        have h := (size_mul_le (2 * c₁.2.2) c₂.2.2).trans
          (Nat.add_le_add_right (size_mul_le 2 c₁.2.2) _)
        rw [show (2 : ℕ).size = 2 by decide] at h
        omega
    have snum := (Nat.size_le_size hnum).trans (size_mul_le _ _)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hF_bits : (bitEncode cert.1).length ≤ X * (28 * X + 21) :=
    (PolyRaw.length_encode_list_le _ _ hF_item).trans
      (Nat.mul_le_mul (hFlen.trans hn_le) (by omega))
  have hR_item : ∀ r ∈ cert.2, (bitEncode r).length ≤ 10 * X ^ 2 + 9 * X + 8 := by
    intro r hr
    obtain ⟨hrv, hrj, hrwlen, hrsteps⟩ := hR r hr
    have sv := (Nat.size_le_size hrv.le).trans hparts.1
    have sj := (Nat.size_le_size (show r.2.2.1 ≤ n by omega)).trans hparts.1
    have hstep_bits : ∀ s ∈ r.2.2.2.2, (bitEncode s).length ≤ 5 * X + 2 := by
      intro s hs
      obtain ⟨hs1, hs2, e, he, hse⟩ := hrsteps s hs
      have s1 := (Nat.size_le_size hs1.le).trans hparts.1
      have s2 := (Nat.size_le_size hs2.le).trans hparts.1
      have s3 := hsize he hparts.2.1
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, hse]
      omega
    have hwalk_bits : (bitEncode r.2.2.2.2).length ≤ X * (10 * X + 5) :=
      (PolyRaw.length_encode_list_le _ _ hstep_bits).trans
        (Nat.mul_le_mul (hrwlen.trans hn_le) (by omega))
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_bool,
      List.length_cons, List.length_nil]
    nlinarith
  have hR_bits : (bitEncode cert.2).length ≤ X * (20 * X ^ 2 + 18 * X + 17) :=
    (PolyRaw.length_encode_list_le _ _ hR_item).trans
      (Nat.mul_le_mul (by omega) (by omega))
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-! ### Main theorem -/

/-- **MAXIMUM COVERAGE LOCATION ON A NETWORK belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumCoverageLocation_mem_NP :
    maximumCoverageLocationDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaximumCoverageLocationFeasible i)
    ?_ ?_ ?_ ?_ ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 120 * (Polynomial.X + 1) ^ 3) ?_
  · apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat]
  · apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  · apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat, polyCanonical_bool]
  · apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat, polyDecodable_bool]
  · intro x
    cases hx : bitDecode (α := MaximumCoverageLocationInstance) x <;>
      simp [maximumCoverageLocationDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation
