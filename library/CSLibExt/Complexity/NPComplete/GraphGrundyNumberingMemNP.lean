/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import MathlibExt.Computability.TuringMachine.Composition

/-!
# GRAPH GRUNDY NUMBERING belongs to NP

A certificate for an instance `(n, A)` lists, for each arc `(u, v)` of `A` in order, the record
`(u, v, a, b)` of that arc with the values `a = f(u)` and `b = f(v)` of a Grundy numbering `f`.
The check `check i R` asks that the instance is well formed, that the records name the arcs of
`A` in order and give equal values to equal vertices, and that each record `(u, v, a, b)` has
`a ≠ b` and satisfies the following:

* `a = 0`, or some record with tail `u` has head value `a - 1`;
* `a ≤ b`, `b = 0`, or some record with tail `u` has head value `b - 1`;
* `b = 0`, or `v` is the tail of some record.

Going down from `a - 1`, the first two conditions give every value below `a` to an out-neighbour
of `u`, and `a ≠ b` keeps `a` off the out-neighbours; the third condition gives the value `0` to
every vertex without out-arcs, and a vertex on no arc gets `0` as well. Vertices are only
compared, never enumerated, so the certificate stays short when `n` is large, and a value is at
most the number of arcs.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  Grundy numbering, and a well-formed instance with a Grundy numbering passes the certificate of
  that numbering, which has at most `14 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `checkPoly`: the decoded tests check distinctness of arcs, compare arcs with records in
  lockstep, and search the records for the required predecessors by adding one to a head value.
* `graphGrundyNumbering_mem_NP`: GRAPH GRUNDY NUMBERING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

/-! ### The check on decoded instances -/

/-- A record `(u, v, a, b)`: an arc `u → v`, the value `a` at its tail and the value `b` at its
head. -/
private abbrev ArcRecord := ℕ × ℕ × ℕ × ℕ

/-- The certificate: one record per arc. -/
private abbrev Certificate := List ArcRecord

/-- An arc has both ends below `n` and is no loop. -/
private def arcOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- The record `r` names the arc `e`. -/
private def sameArc (e : ℕ × ℕ) (r : ArcRecord) : Bool :=
  decide (e.1 = r.1) && decide (e.2 = r.2.1)

/-- Two records give equal values to equal vertices. -/
private def consistent (r s : ArcRecord) : Bool :=
  (!decide (r.1 = s.1) || decide (r.2.2.1 = s.2.2.1)) &&
    (!decide (r.1 = s.2.1) || decide (r.2.2.1 = s.2.2.2)) &&
    (!decide (r.2.1 = s.2.1) || decide (r.2.2.2 = s.2.2.2))

/-- `t = 0`, or some record with tail `u` has head value `t - 1`. -/
private def hasPred (R : Certificate) (u t : ℕ) : Bool :=
  decide (t = 0) || R.any fun s => decide (s.1 = u) && decide (s.2.2.2 + 1 = t)

/-- The conditions on one record `(u, v, a, b)`. -/
private def recordOk (R : Certificate) (r : ArcRecord) : Bool :=
  !decide (r.2.2.1 = r.2.2.2) && hasPred R r.1 r.2.2.1 &&
    (decide (r.2.2.1 ≤ r.2.2.2) || hasPred R r.1 r.2.2.2) &&
    (decide (r.2.2.2 = 0) || R.any fun s => decide (s.1 = r.2.1))

/-- The check of a certificate against a decoded instance. -/
private def check (i : GraphGrundyNumberingInstance) (R : Certificate) : Bool :=
  i.2.all (arcOk i.1) && decide i.2.Nodup &&
    (decide (i.2.length = R.length) && (i.2.zip R).all fun p => sameArc p.1 p.2) &&
    R.all (fun r => R.all (consistent r)) && R.all (recordOk R)

private theorem consistent_iff (r s : ArcRecord) :
    consistent r s = true ↔ (r.1 = s.1 → r.2.2.1 = s.2.2.1) ∧
      (r.1 = s.2.1 → r.2.2.1 = s.2.2.2) ∧ (r.2.1 = s.2.1 → r.2.2.2 = s.2.2.2) := by
  simp only [consistent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, imp_iff_not_or, and_assoc]

private theorem hasPred_iff (R : Certificate) (u t : ℕ) :
    hasPred R u t = true ↔ t = 0 ∨ ∃ s ∈ R, s.1 = u ∧ s.2.2.2 + 1 = t := by
  simp only [hasPred, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]

private theorem recordOk_iff (R : Certificate) (r : ArcRecord) :
    recordOk R r = true ↔ r.2.2.1 ≠ r.2.2.2 ∧ hasPred R r.1 r.2.2.1 = true ∧
      (r.2.2.1 ≤ r.2.2.2 ∨ hasPred R r.1 r.2.2.2 = true) ∧
      (r.2.2.2 = 0 ∨ ∃ s ∈ R, s.1 = r.2.1) := by
  simp only [recordOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, and_assoc]

/-- The records name the arcs in order. -/
private theorem eq_map_of_zip :
    ∀ (A : List (ℕ × ℕ)) (R : Certificate), A.length = R.length →
      (∀ p ∈ A.zip R, sameArc p.1 p.2 = true) → A = R.map fun r => (r.1, r.2.1)
  | [], [], _, _ => rfl
  | e :: A, r :: R, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    have he := h.1
    simp only [sameArc, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [List.map_cons, eq_map_of_zip A R hl h.2]
    exact congrArg (· :: _) (Prod.ext he.1 he.2)

/-- The value of a vertex `x`: the tail value of the first record with tail `x`, else the head
value of the first record with head `x`, else `0`. -/
private def value (R : Certificate) (x : ℕ) : ℕ :=
  match R.find? (fun r => decide (r.1 = x)) with
  | some r => r.2.2.1
  | none =>
    match R.find? (fun r => decide (r.2.1 = x)) with
    | some r => r.2.2.2
    | none => 0

private theorem value_tail {R : Certificate}
    (hc : ∀ r ∈ R, ∀ s ∈ R, consistent r s = true) {r : ArcRecord} (hr : r ∈ R) :
    value R r.1 = r.2.2.1 := by
  cases h : R.find? (fun s => decide (s.1 = r.1)) with
  | none => exact absurd (List.find?_eq_none.mp h r hr) (by simp)
  | some s =>
    have hs := List.mem_of_find?_eq_some h
    have he : s.1 = r.1 := by simpa using List.find?_some h
    simp only [value, h]
    exact ((consistent_iff s r).mp (hc s hs r hr)).1 he

private theorem value_head {R : Certificate}
    (hc : ∀ r ∈ R, ∀ s ∈ R, consistent r s = true) {r : ArcRecord} (hr : r ∈ R) :
    value R r.2.1 = r.2.2.2 := by
  cases h : R.find? (fun s => decide (s.1 = r.2.1)) with
  | some s =>
    have hs := List.mem_of_find?_eq_some h
    have he : s.1 = r.2.1 := by simpa using List.find?_some h
    simp only [value, h]
    exact ((consistent_iff s r).mp (hc s hs r hr)).2.1 he
  | none =>
    cases h' : R.find? (fun s => decide (s.2.1 = r.2.1)) with
    | none => exact absurd (List.find?_eq_none.mp h' r hr) (by simp)
    | some s =>
      have hs := List.mem_of_find?_eq_some h'
      have he : s.2.1 = r.2.1 := by simpa using List.find?_some h'
      simp only [value, h, h']
      exact ((consistent_iff s r).mp (hc s hs r hr)).2.2 he

/-- A vertex that is the tail of no record has the value `0`. -/
private theorem value_eq_zero {R : Certificate} (hok : ∀ r ∈ R, recordOk R r = true) {x : ℕ}
    (hx : ∀ r ∈ R, r.1 ≠ x) : value R x = 0 := by
  have h : R.find? (fun s => decide (s.1 = x)) = none :=
    List.find?_eq_none.mpr fun r hr => by simpa using hx r hr
  cases h' : R.find? (fun s => decide (s.2.1 = x)) with
  | none => simp only [value, h, h']
  | some s =>
    have hs := List.mem_of_find?_eq_some h'
    have he : s.2.1 = x := by simpa using List.find?_some h'
    simp only [value, h, h']
    rcases ((recordOk_iff R s).mp (hok s hs)).2.2.2 with h0 | ⟨t, ht, hte⟩
    · exact h0
    · exact absurd (hte.trans he) (hx t ht)

/-- Every value below the tail value of a record with tail `u` is the head value of a record
with tail `u`. -/
private theorem exists_head_value {R : Certificate}
    (hc : ∀ r ∈ R, ∀ s ∈ R, consistent r s = true) (hok : ∀ r ∈ R, recordOk R r = true)
    {r : ArcRecord} (hr : r ∈ R) : ∀ k < r.2.2.1, ∃ s ∈ R, s.1 = r.1 ∧ s.2.2.2 = k := by
  have key : ∀ j k, k + j + 1 = r.2.2.1 → ∃ s ∈ R, s.1 = r.1 ∧ s.2.2.2 = k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      rcases (hasPred_iff R _ _).mp ((recordOk_iff R r).mp (hok r hr)).2.1 with
        h0 | ⟨s, hs, h1, h2⟩
      · omega
      · exact ⟨s, hs, h1, by omega⟩
    | succ j ih =>
      intro k hk
      obtain ⟨s, hs, h1, h2⟩ := ih (k + 1) (by omega)
      have hsa : s.2.2.1 = r.2.2.1 := by
        rw [← value_tail hc hs, ← value_tail hc hr, h1]
      rcases ((recordOk_iff R s).mp (hok s hs)).2.2.1 with hle | hp
      · omega
      · rcases (hasPred_iff R _ _).mp hp with h0 | ⟨s', hs', h1', h2'⟩
        · omega
        · exact ⟨s', hs', h1'.trans h1, by omega⟩
  intro k hk
  exact key (r.2.2.1 - k - 1) k (by omega)

/-- **Soundness.** A passing certificate gives a well-formed instance with a Grundy
numbering. -/
private theorem check_sound {i : GraphGrundyNumberingInstance} {R : Certificate}
    (h : check i R = true) : WellFormed i ∧ GraphGrundyNumberingFeasible i := by
  obtain ⟨n, A⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨harcs, hnd⟩, hlen, hsame⟩, hc⟩, hok⟩ := h
  have hA := eq_map_of_zip A R hlen hsame
  have harc : ∀ e ∈ A, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    have := harcs e he
    simp only [arcOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hrec : ∀ r ∈ R, (r.1, r.2.1) ∈ A := fun r hr => hA ▸ List.mem_map_of_mem hr
  refine ⟨⟨hnd, harc⟩, fun v => value R v, fun v => ⟨?_, fun k hk => ?_⟩⟩
  · rintro ⟨u, hu, hvu⟩
    change ((v : ℕ), (u : ℕ)) ∈ A at hu
    rw [hA] at hu
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp hu
    simp only [Prod.mk.injEq] at hre
    apply ((recordOk_iff R r).mp (hok r hr)).1
    rw [← value_tail hc hr, ← value_head hc hr, hre.1, hre.2]
    exact hvu.symm
  · by_contra hlt
    rw [not_le] at hlt
    by_cases hv : ∃ r ∈ R, r.1 = v
    · obtain ⟨r, hr, hrv⟩ := hv
      simp only [← hrv, value_tail hc hr] at hlt
      obtain ⟨s, hs, hs1, hs2⟩ := exists_head_value hc hok hr k hlt
      have hsA := hrec s hs
      refine hk ⟨⟨s.2.1, (harc _ hsA).2.1⟩, ?_, ?_⟩
      · change ((v : ℕ), s.2.1) ∈ A
        rw [← hrv, ← hs1]
        exact hsA
      · change value R s.2.1 = k
        rw [value_head hc hs, hs2]
    · push Not at hv
      simp only [value_eq_zero hok hv] at hlt
      omega

/-- The records of the arcs of `A` for the values `g`. -/
private def certificateOf (A : List (ℕ × ℕ)) (g : ℕ → ℕ) : Certificate :=
  A.map fun e => (e.1, e.2, g e.1, g e.2)

/-- Every value below that of a vertex `u` is the value of an out-neighbour of `u`. -/
private theorem lt_image {n : ℕ} {G : Digraph (Fin n)} {f : Fin n → ℕ} {u : Fin n}
    (h : IsLeast (f '' {w | G.Adj u w})ᶜ (f u)) {k : ℕ} (hk : k < f u) :
    ∃ w, G.Adj u w ∧ f w = k := by
  by_contra hne
  have := h.2 (show k ∈ (f '' {w | G.Adj u w})ᶜ from fun ⟨w, hw, he⟩ => hne ⟨w, hw, he⟩)
  omega

/-- **Completeness.** A well-formed instance with a Grundy numbering `f` passes the certificate
of `f`, given by any `g` that agrees with `f` on the vertices. -/
private theorem check_complete {i : GraphGrundyNumberingInstance} (hw : WellFormed i)
    {f : Fin i.1 → ℕ} (hf : ∀ v, IsLeast (f '' {u | (Graph i).Adj v u})ᶜ (f v)) {g : ℕ → ℕ}
    (hg : ∀ v : Fin i.1, g v = f v) : check i (certificateOf i.2 g) = true := by
  obtain ⟨n, A⟩ := i
  obtain ⟨hnd, harc⟩ := hw
  dsimp only at hf hnd harc hg ⊢
  have hmem : ∀ e ∈ A, (e.1, e.2, g e.1, g e.2) ∈ certificateOf A g :=
    fun e he => List.mem_map_of_mem (f := fun e => (e.1, e.2, g e.1, g e.2)) he
  -- the out-neighbours of a vertex give every value below its own
  have hlow : ∀ e ∈ A, ∀ k < g e.1, ∃ s ∈ certificateOf A g, s.1 = e.1 ∧ s.2.2.2 = k := by
    intro e he k hk
    have h1 := (harc e he).1
    have hu : g e.1 = f ⟨e.1, h1⟩ := hg ⟨e.1, h1⟩
    rw [hu] at hk
    obtain ⟨w, hw, rfl⟩ := lt_image (hf ⟨e.1, h1⟩) hk
    exact ⟨_, hmem (e.1, w) hw, rfl, hg w⟩
  have hpred : ∀ e ∈ A, ∀ t ≤ g e.1, hasPred (certificateOf A g) e.1 t = true := by
    intro e he t hle
    rw [hasPred_iff]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · exact Or.inl h0
    · obtain ⟨s, hs, h1, h2⟩ := hlow e he (t - 1) (by omega)
      exact Or.inr ⟨s, hs, h1, by omega⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨fun e he => ?_, hnd⟩, ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := harc e he
    simp [arcOk, h1, h2, h3]
  · simp [certificateOf]
  · intro p hp
    have hz : A.zip (certificateOf A g) = A.map fun e => (e, (e.1, e.2, g e.1, g e.2)) := by
      simpa [certificateOf] using
        List.zip_map' (f := id) (g := fun e => (e.1, e.2, g e.1, g e.2)) (l := A)
    rw [hz] at hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    simp [sameArc]
  · intro r hr s hs
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hs
    exact (consistent_iff _ _).mpr ⟨congrArg g, congrArg g, congrArg g⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, -⟩ := harc e he
    have hu : g e.1 = f ⟨e.1, h1⟩ := hg ⟨e.1, h1⟩
    have hv : g e.2 = f ⟨e.2, h2⟩ := hg ⟨e.2, h2⟩
    rw [recordOk_iff]
    dsimp only
    refine ⟨?_, hpred e he _ le_rfl, ?_, ?_⟩
    · intro heq
      apply (hf ⟨e.1, h1⟩).1
      exact ⟨⟨e.2, h2⟩, (show ((e.1, e.2) : ℕ × ℕ) ∈ A from he), by rw [← hu, ← hv, heq]⟩
    · by_cases hle : g e.1 ≤ g e.2
      · exact Or.inl hle
      · exact Or.inr (hpred e he _ (by omega))
    · by_cases hout : ∃ e' ∈ A, e'.1 = e.2
      · obtain ⟨e', he', he'1⟩ := hout
        exact Or.inr ⟨_, hmem e' he', he'1⟩
      · push Not at hout
        refine Or.inl ?_
        rw [hv]
        by_contra hne
        obtain ⟨w, hw, -⟩ := lt_image (hf ⟨e.2, h2⟩) (Nat.pos_of_ne_zero hne)
        exact hout _ hw rfl

/-! ### The certificate is short -/

/-- The value of a vertex is at most the number of arcs. -/
private theorem le_length {n : ℕ} {A : List (ℕ × ℕ)} {f : Fin n → ℕ}
    (hf : ∀ v, IsLeast (f '' {u | (Graph (n, A)).Adj v u})ᶜ (f v)) (v : Fin n) :
    f v ≤ A.length := by
  let g : ℕ → ℕ := Function.extend Fin.val f 0
  have hsub : Finset.range (f v) ⊆ (A.map fun e => g e.2).toFinset := by
    intro k hk
    obtain ⟨w, hw, rfl⟩ := lt_image (hf v) (Finset.mem_range.mp hk)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨((v : ℕ), (w : ℕ)), hw, Fin.val_injective.extend_apply f 0 w⟩)
  have h := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  simpa using h

/-- **The certificate is short.** The certificate of a Grundy numbering of a well-formed instance
is at most `14 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : GraphGrundyNumberingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {f : Fin i.1 → ℕ}
    (hf : ∀ v, IsLeast (f '' {u | (Graph i).Adj v u})ᶜ (f v)) {g : ℕ → ℕ}
    (hg : ∀ v : Fin i.1, g v = f v) :
    (bitEncode (certificateOf i.2 g)).length ≤ 14 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A⟩ := i
  obtain ⟨Np, Ap, rfl, hNp, hAp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hA := decoded_list_length_le hAp
  have hs : n.size ≤ Np.length + 1 := by
    rw [← show decodeNat Np = n from Option.some.inj hNp]
    exact MinimumEquivalentDigraph.size_decodeNat_le Np
  set X := (delimit Np ++ Ap).length
  have hX : X = 2 * Np.length + 1 + Ap.length := by simp [X, length_delimit]
  have hval (y : ℕ) (hy : y < n) : (g y).size ≤ X := by
    rw [show g y = f ⟨y, hy⟩ from hg ⟨y, hy⟩]
    exact (size_le_self _).trans ((le_length hf _).trans (by omega))
  have hl := length_bitEncode_list_le (l := certificateOf A g) (m := 7 * X + 3) fun r hr => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂, -⟩ := hw.2 e he
    have hs₁ : e.1.size ≤ n.size := Nat.size_le_size h₁.le
    have hs₂ : e.2.size ≤ n.size := Nat.size_le_size h₂.le
    have hv₁ := hval _ h₁
    have hv₂ := hval _ h₂
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  rw [show (certificateOf A g).length = A.length by simp [certificateOf]] at hl
  refine hl.trans ?_
  rw [sq, mul_left_comm 14]
  exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Polynomial-time check -/

private theorem checksHasPred {α : Type} [inst : BitstringEncoding α] {R : α → Certificate}
    {u t : α → ℕ} (hR : Reads R) (hu : Reads u) (ht : Reads t) :
    Checks (fun x => hasPred (R x) (u x) (t x) = true) := by
  simp only [hasPred_iff]
  apply Checks.or (Checks.eq ht (Reads.const 0))
  apply Checks.any hR
  have hs : Reads (fun z : α × ArcRecord => z.2) := Reads.self.snd
  exact (Checks.eq hs.fst hu.lift).and
    (Checks.eq (Decoded.Reads.add hs.snd.snd.snd (Reads.const 1)) ht.lift)

private theorem checkPoly :
    Checks (fun z : GraphGrundyNumberingInstance × Certificate => check z.1 z.2 = true) := by
  have h : Reads (fun z : GraphGrundyNumberingInstance × Certificate => z) := Reads.self
  have hA := h.fst.snd
  have hR := h.snd
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine Checks.and (Checks.and (Checks.and (Checks.and ?_ ?_) ?_) ?_) ?_
  · apply Checks.all hA
    simp only [arcOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact ((Checks.lt Reads.self.snd.fst h.fst.fst.lift).and
      (Checks.lt Reads.self.snd.snd h.fst.fst.lift)).and
      (Checks.eq Reads.self.snd.fst Reads.self.snd.snd).not
  · obtain ⟨_, hp, he⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
    obtain ⟨_, ha, hd⟩ := hA
    exact ⟨_, ha.comp hp, fun hx => he _ _ (hd hx)⟩
  · have hz := BusRouting.Reads.zip hA hR (p := fun _ e r => sameArc e r = true) (by
      simp only [sameArc, Bool.and_eq_true, decide_eq_true_eq]
      exact (Checks.eq Reads.self.snd.fst.fst Reads.self.snd.snd.fst).and
        (Checks.eq Reads.self.snd.fst.snd Reads.self.snd.snd.snd.fst))
    simpa only [List.forall₂_iff_zip, Prod.forall] using! hz
  · apply Checks.all hR
    apply Checks.all hR.lift
    simp only [consistent_iff]
    have hrs := Reads.self (α := ((GraphGrundyNumberingInstance × Certificate) × ArcRecord) ×
      ArcRecord)
    have hr := hrs.fst.snd
    have hs := hrs.snd
    apply Checks.and ((Checks.eq hr.fst hs.fst).imp (Checks.eq hr.snd.snd.fst hs.snd.snd.fst))
    apply Checks.and ((Checks.eq hr.fst hs.snd.fst).imp (Checks.eq hr.snd.snd.fst hs.snd.snd.snd))
    exact (Checks.eq hr.snd.fst hs.snd.fst).imp (Checks.eq hr.snd.snd.snd hs.snd.snd.snd)
  · apply Checks.all hR
    simp only [recordOk_iff]
    have hr : Reads (fun z : (GraphGrundyNumberingInstance × Certificate) × ArcRecord => z.2) :=
      Reads.self.snd
    have ha := hr.snd.snd.fst
    have hb := hr.snd.snd.snd
    apply Checks.and (Checks.eq ha hb).not
    apply Checks.and (checksHasPred hR.lift hr.fst ha)
    apply Checks.and (Checks.or (Decoded.Reads.le ha hb) (checksHasPred hR.lift hr.fst hb))
    apply Checks.or (Checks.eq hb (Reads.const 0))
    apply Checks.any hR.lift
    exact Checks.eq Reads.self.snd.fst hr.snd.fst.lift

/-- **GRAPH GRUNDY NUMBERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem graphGrundyNumbering_mem_NP :
    graphGrundyNumberingDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable GraphGrundyNumberingInstance :=
    polyDecodable_prod hn (polyDecodable_list hp)
  have hc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hp))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ GraphGrundyNumberingFeasible i)
    (check := fun i c => check i c = true) hi hc (Polynomial.C 14 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := GraphGrundyNumberingInstance) x <;>
      simp [graphGrundyNumberingDec, hx]
  · rintro x i hx ⟨hw, f, hf⟩
    have hg (v : Fin i.1) : Function.extend Fin.val f 0 v = f v :=
      Fin.val_injective.extend_apply f 0 v
    exact ⟨_, check_complete hw hf hg, by simpa using length_certificateOf_le hx hw hf hg⟩

end MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering
