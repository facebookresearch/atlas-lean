/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Classification

/-!
# RNA shape decomposition: counting

At each vertex and arc count, `shapeFiberEquiv` identifies genus-`g` structures with typed
stem decorations for `1 ≤ g`, `1 ≤ r` and `λ ≤ r + 1`. The fiber count does not require `1 ≤ λ`;
the generating-function theorem uses that additional bound for its genus-zero specialization.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

/-! ### Secondary intervals and separator words as typed decorations -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Codec
open MetaMathlibExt Enumeration Pack Raw Semantics StemWord Slots
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
noncomputable section
variable {k : ℕ}

/-- Admissible genus-zero structures graded by vertex and arc count. -/
abbrev G (lam r : ℕ) := (diagrams 0 lam r).obj

/-- Package the two counts as a bivariate exponent. -/
def degree (n l : ℕ) : Degree := Finsupp.equivFunOnFinite.symm ![n, l]
/-- The first degree coordinate counts vertices. -/
lemma degree₀ (n l : ℕ) : degree n l 0 = n := rfl
/-- The second degree coordinate counts arcs. -/
lemma degree₁ (n l : ℕ) : degree n l 1 = l := rfl
/-- The two coordinates determine a bivariate exponent. -/
lemma degree_eta (e : Degree) : degree (e 0) (e 1) = e := by ext i; fin_cases i <;> rfl

/-- Drop the weight and length proofs from a secondary diagram. -/
def rawSec {lam r : ℕ} (s : G lam r) : Secondary := ⟨s.1 0, s.2.1, s.2.2.1⟩

/-- Equip a valid secondary diagram with its two counting degrees. -/
def typeSec {lam r : ℕ} (z : Secondary) (h : IsStructure lam r z.2.val) : G lam r :=
  ⟨degree z.1 z.2.val.arcCount, z.2.val, z.2.property, h, rfl⟩

/-- Forgetting the degree of a typed secondary structure preserves its validity. -/
lemma rawSec_good {lam r : ℕ} (s : G lam r) : IsStructure lam r (rawSec s).2.val := s.2.2.2.1

/-- Typed secondary structures correspond exactly to valid ungraded intervals. -/
def secondary (lam r : ℕ) : G lam r ≃ {z : Secondary // IsStructure lam r z.2.val} where
  toFun s := ⟨rawSec s, rawSec_good s⟩
  invFun z := typeSec z.val z.property
  left_inv := by
    rintro ⟨e, s, hg, hq, hl⟩
    obtain ⟨n, l, he⟩ : ∃ n l, degree n l = e := ⟨_, _, degree_eta e⟩
    subst e
    change PartialChordDiagram n at s
    change s.arcCount = l at hl
    subst l
    rfl
  right_inv _ := rfl

/-- The stored secondary weight consists of its vertex count and arc count. -/
lemma sec_wt {lam r : ℕ} (z : G lam r) : (diagrams 0 lam r).wt z = degree (rawSec z).1 (rawSec
    z).2.val.arcCount := by
  change z.1 = degree (z.1 0) z.2.1.arcCount
  rw [z.2.2.2.2, degree_eta]

/-- The unique secondary diagram on the empty backbone. -/
def nilSec (lam r : ℕ) : G lam r :=
  let d : PartialChordDiagram 0 := ⟨1, by simp⟩
  typeSec ⟨0, d, Erasing.genus_zero_of_noncrossing d (fun i => i.elim0)⟩ ⟨fun i => i.elim0,
    fun i => i.elim0⟩

private lemma nil_wt (lam r : ℕ) : (diagrams 0 lam r).wt (nilSec lam r) = 0 := by
  have hc : (nilSec lam r).2.val.arcCount = 0 := Nat.le_zero.mp (PartialChordDiagram.arcCount_le _)
  rw [sec_wt]
  change degree 0 (nilSec lam r).2.val.arcCount = 0
  rw [hc]; exact degree_eta 0

private lemma empty_unique {lam r : ℕ} (z : G lam r) (hz : (rawSec z).1 = 0) : z = nilSec lam r :=
    by
  apply (secondary lam r).injective
  apply Subtype.ext
  rcases z with ⟨e, s, hg, hq, hl⟩
  obtain ⟨n, l, he⟩ : ∃ n l, degree n l = e := ⟨_, _, degree_eta e⟩
  subst e
  change n = 0 at hz
  subst n
  change PartialChordDiagram 0 at s
  apply congrArg (fun d : {t : PartialChordDiagram 0 // t.genus = 0} => (⟨0, d⟩ : Secondary))
  exact Subtype.ext (@Subsingleton.elim (PartialChordDiagram 0) inferInstance _ _)

/-- The pair of empty secondary intervals. -/
def zeroPair (lam r : ℕ) : (intervals lam r).obj := (nilSec lam r, nilSec lam r)
private lemma zeroPair_wt (lam r : ℕ) : (intervals lam r).wt (zeroPair lam r) = 0 := by
  change (diagrams 0 lam r).wt (nilSec lam r) + (diagrams 0 lam r).wt (nilSec lam r) = _
  rw [nil_wt, zero_add]

private lemma pairZero {lam r : ℕ} {p : (intervals lam r).obj} :
    (intervals lam r).wt p = 0 ↔ (rawSec p.1).1 = 0 ∧ (rawSec p.2).1 = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun e : Degree => e 0) h
    change (rawSec p.1).1 + (rawSec p.2).1 = 0 at h'
    omega
  · rintro ⟨h₁, h₂⟩
    have hp : p = zeroPair lam r := Prod.ext (empty_unique _ h₁) (empty_unique _ h₂)
    rw [hp, zeroPair_wt]

/-- The two empty intervals are the unique zero-bidegree pair. -/
def pairOpt (lam r : ℕ) : Option (separator lam r).obj ≃ (G lam r × G lam r) where
  toFun := fun o => o.elim (zeroPair lam r) Subtype.val
  invFun p := if h : (intervals lam r).wt p = 0 then none else some ⟨p, h⟩
  left_inv := by
    rintro (_|p)
    · change (if h : (intervals lam r).wt (zeroPair lam r) = 0 then none else _) = _
      rw [dite_eq_left (zeroPair_wt ..)]
    · change (if h : (intervals lam r).wt p.val = 0 then none else _) = _
      rw [dite_eq_right p.property]
      rfl
  right_inv := by
    intro p
    dsimp only
    split
    · rename_i h; obtain ⟨h₁, h₂⟩ := (pairZero (p := p)).mp h
      exact (Prod.ext (empty_unique _ h₁) (empty_unique _ h₂)).symm
    · rfl

/-- Apply the separator test after forgetting the degrees of a typed pair. -/
def flagT {lam r : ℕ} (p : (intervals lam r).obj) := flag (rawSec p.1, rawSec p.2)
private lemma flag_pair {lam r : ℕ} (o : Option (separator lam r).obj) :
    flagT (pairOpt lam r o) = o.map (fun _ => ()) := by
  cases o with
  | none => rfl
  | some p =>
    change (if (rawSec p.val.1).1 = 0 ∧ (rawSec p.val.2).1 = 0 then none else some ()) = some ()
    exact ite_eq_right (mt (pairZero (p := p.val)).mpr p.property)

/-- Relabeling nonempty separators does not change any ladder length. -/
lemma long_map {α β : Type} (f : α → β) {k : ℕ} {w : List (Option α)} :
    Long k (w.map (Option.map f)) ↔ Long k w := by
  have h (xs : List (Option α)) : parse (xs.map (Option.map f)) =
      ((parse xs).1, (parse xs).2.map (fun p => (f p.1, p.2))) := by
    induction xs with
    | nil => rfl
    | cons o xs ih => cases o <;> simp [parse, ih]
  rw [long_iff, long_iff, h]
  simp only [List.forall_mem_map]

/-- Test whether at least one interval of a typed pair is nonempty. -/
def flagT' (lam r : ℕ) (p : G lam r × G lam r) := flag (rawSec p.1, rawSec p.2)

/-- Identify a typed stem with its length-checked list of internal interval pairs. -/
def inner (lam r : ℕ) (hr : 1 ≤ r) : (stem lam r hr).obj ≃
    {xs : List (G lam r × G lam r) // Long (r - 1) (xs.map (flagT' lam r))} :=
  (stemEquivWord lam r hr).trans ((Equiv.listEquivOfEquiv (pairOpt lam r)).subtypeEquiv (by
    intro xs
    change Long _ xs ↔ Long _ ((xs.map (pairOpt lam r)).map (flagT' lam r))
    have H : flagT' lam r ∘ pairOpt lam r = Option.map (fun _ => ()) := funext flag_pair
    rw [List.map_map, H, long_map]))

/-- A pair of typed genus-zero interval diagrams. -/
abbrev GA (lam r : ℕ) := G lam r × G lam r
/-- An exterior pair and a list of internal separating pairs. -/
abbrev wordA (lam r : ℕ) := GA lam r × List (GA lam r)
/-- The typed gap word meets its minimum physical ladder length. -/
def wordOK (lam r : ℕ) (p : wordA lam r) := Long (r - 1) (p.2.map (flagT' lam r))

/-- Each typed stem with its two exterior intervals corresponds to a length-checked raw word. -/
def oneArc (lam r : ℕ) (hr : 1 ≤ r) : (StemDec lam r hr).obj ≃ {x : wordA lam r // wordOK lam r x}
    where
  toFun x := ⟨(x.2, (inner lam r hr x.1).val), (inner lam r hr x.1).property⟩
  invFun x := ((inner lam r hr).symm ⟨x.val.2, x.2⟩, x.val.1)
  left_inv x := Prod.ext ((inner lam r hr).symm_apply_apply x.1) rfl
  right_inv x := Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((inner lam r hr).apply_symm_apply
    ⟨x.val.2, x.2⟩)))

/-- The sum of the two interval weights of a pair. -/
def pairWt (lam r : ℕ) (x : GA lam r) := (diagrams 0 lam r).wt x.1 + (diagrams 0 lam r).wt x.2

/-- The local typed weight counts every stem arc and every inserted interval once. -/
lemma oneArc_weight (lam r : ℕ) (hr : 1 ≤ r) (x : (StemDec lam r hr).obj) :
    let p := (oneArc lam r hr x).val
    (StemDec lam r hr).wt x = (p.2.length + 1) • arc.wt () +
      (pairWt lam r p.1 + (p.2.map (pairWt lam r)).sum) := by
  rcases x with ⟨st, pair⟩
  let w := (stemEquivWord lam r hr st).val
  have hp : ∀ o, pairWt lam r (pairOpt lam r o) = o.elim 0 (separator lam r).wt := by
    rintro (_|a)
    · exact zeroPair_wt lam r
    · rfl
  change (stem lam r hr).wt st + pairWt lam r pair = ((w.map (pairOpt lam r)).length + 1) • arc.wt
    () +
    (pairWt lam r pair + ((w.map (pairOpt lam r)).map (pairWt lam r)).sum)
  rw [word_weight, List.length_map, List.map_map]
  have hh : pairWt lam r ∘ pairOpt lam r = fun o => o.elim 0 (separator lam r).wt := funext hp
  rw [hh]
  exact add_right_comm _ _ _ |>.trans (add_assoc ..)

/-- Read ordered tuple decorations in the natural order on the indices. -/
def tupleFn (A : Graded) : (m : ℕ) → (tuple A m).obj ≃ (Fin m → A.obj)
  | 0 => ⟨fun _ i => i.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim0⟩
  | m + 1 => {
    toFun := fun p => Fin.cons p.1 (tupleFn A m p.2)
    invFun := fun f => (f 0, (tupleFn A m).symm fun i => f i.succ)
    left_inv := fun p => Prod.ext rfl ((tupleFn A m).symm_apply_apply p.2)
    right_inv := fun f => funext (Fin.cases rfl fun i => congrFun ((tupleFn A m).apply_symm_apply
      (fun j => f j.succ)) i) }

/-- The weight of a tuple is the sum over its ordered indices. -/
lemma tupleFn_wt (A : Graded) : ∀ m (x : (tuple A m).obj), (tuple A m).wt x = ∑ i, A.wt (tupleFn A
    m x i)
  | 0, _ => by simp; rfl
  | m + 1, x => by rw [Fin.sum_univ_succ]; exact congrArg (A.wt x.1 + ·) (tupleFn_wt A m x.2)

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Codec

/-! ### Typed decorations and the intrinsic admissibility predicate -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Typed
open MetaMathlibExt Finset Pack Raw Semantics Codec StemWord Enumeration Slots
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
noncomputable section
variable {k : ℕ} {A B C : Type}

/-- Apply the same relabeling to every interval in a collection of gap words. -/
def mapW {s : Seed k} (f : A → B) (w : Words A s) : Words B s :=
  (f w.1, fun a => (Prod.map f f (w.2 a).1, (w.2 a).2.map (Prod.map f f)))

private lemma mapW_comp {s : Seed k} (f : A → B) (g : B → C) (w : Words A s) :
    mapW g (mapW f w) = mapW (g ∘ f) w := by
  refine Prod.ext rfl ?_
  funext a
  refine Prod.ext rfl ?_
  exact List.map_map

private lemma mapW_fixed {s : Seed k} (f : A → A) (w : Words A s) (h : Every (fun a => f a = a) w)
    : mapW f w = w := by
  apply Prod.ext h.1; funext a
  obtain ⟨⟨hl, hr⟩, hn⟩ := h.2 a
  apply Prod.ext (Prod.ext hl hr)
  change (w.2 a).2.map (Prod.map f f) = _
  conv_rhs => rw [← List.map_id (l := (w.2 a).2)]
  exact List.map_congr_left (fun p hp => Prod.ext (hn p hp).1 (hn p hp).2)

private lemma every_map {s : Seed k} {f : A → B} {P : B → Prop} {w : Words A s} :
    Every P (mapW f w) ↔ Every (fun a => P (f a)) w := by
  simp only [Every, mapW, List.forall_mem_map]
  rfl

/-- Restore degree and validity evidence on a valid label, defaulting to the empty interval
otherwise. -/
def back (lam r : ℕ) (z : Secondary) : G lam r :=
  if h : IsStructure lam r z.2.val then (secondary lam r).symm ⟨z, h⟩ else (pairOpt lam r none).1

private lemma back_raw {lam r : ℕ} (x : G lam r) : back lam r (rawSec x) = x := by
  rw [back, dite_eq_left (rawSec_good x)]
  exact (secondary lam r).symm_apply_apply x

private lemma raw_back {lam r : ℕ} {z : Secondary} (h : IsStructure lam r z.2.val) : rawSec (back
    lam r z) = z := by
  rw [back, dite_eq_left h]
  exact congrArg Subtype.val ((secondary lam r).apply_symm_apply ⟨z, h⟩)

/-- The minimum-ladder condition on words whose secondary intervals are already typed. -/
def Checked (lam r : ℕ) {s : Seed k} (w : Words (G lam r) s) :=
  ∀ a, Long (r - 1) ((w.2 a).2.map (fun p => flag (rawSec p.1, rawSec p.2)))

/-- For already typed secondary intervals, only the ladder-length condition remains. -/
lemma good_map {lam r : ℕ} {s : Seed k} {w : Words (G lam r) s} :
     Good lam r (mapW rawSec w) ↔ Checked lam r w := by
  rw [Good, every_map]
  have he : Every (fun a : G lam r => IsStructure lam r (rawSec a).2.val) w :=
    ⟨rawSec_good _, fun a => ⟨⟨rawSec_good _, rawSec_good _⟩, fun p _ => ⟨rawSec_good _,
      rawSec_good _⟩⟩⟩
  rw [and_iff_right he]
  simp only [mapW, List.map_map, Checked, Function.comp_def]
  rfl

/-- Retyping an admissible raw decoration and forgetting its types is the identity. -/
lemma forget_back (lam r : ℕ) {s : Seed k} (w : Words Secondary s) (hg : Good lam r w) :
    mapW rawSec (mapW (back lam r) w) = w := by
  rw [mapW_comp]
  apply mapW_fixed
  obtain ⟨he, ha⟩ := hg.1
  refine ⟨raw_back he, fun a => ⟨⟨raw_back (ha a).1.1, raw_back (ha a).1.2⟩, ?_⟩⟩
  intro p hp; exact ⟨raw_back ((ha a).2 p hp).1, raw_back ((ha a).2 p hp).2⟩

/-- Move the secondary validity proofs between individual slots and the whole word. -/
def validWords (lam r : ℕ) (s : Seed k) : {w : Words (G lam r) s // Checked lam r w} ≃
    {w : Words Secondary s // Good lam r w} where
  toFun x := ⟨mapW rawSec x.val, good_map.mpr x.2⟩
  invFun x := ⟨mapW (back lam r) x.val, good_map.mp ((forget_back lam r x.val x.property).symm
    ▸ x.property)⟩
  left_inv x := by
    apply Subtype.ext
    change mapW (back lam r) (mapW rawSec x.val) = x.val
    rw [mapW_comp]
    exact mapW_fixed _ _ ⟨back_raw _, fun a => ⟨⟨back_raw _, back_raw _⟩, fun p _ => ⟨back_raw _,
      back_raw _⟩⟩⟩
  right_inv x := Subtype.ext (forget_back lam r x.val x.property)

private lemma count_shape (g m : ℕ) (s : Shape g m) : s.val.arcCount = m := by
  have hp := GenusZero.two_mul_arcCount s.val
  have hf : ∀ i, s.val.1 i ≠ i := fun i => (s.2.1.1 i).1
  simp [hf] at hp; omega

/-- Left endpoints in backbone order, with exactly one index per shape arc. -/
def arcNumber (g m : ℕ) (s : Shape g m) : Arc s.val ≃ Fin m :=
  (Fintype.orderIsoFinOfCardEq (Arc s.val) (by
    rw [Fintype.card_subtype]
    exact count_shape g m s)).symm.toEquiv

/-- Forget the explicit arc count and genus label of a shape. -/
def asSeed {m g : ℕ} (s : Shape g m) : Seed (2 * m) := ⟨s.val, fun i => (s.2.1.1 i).1,
    Stretch.noBackstep_shape s.2.1⟩
private lemma seed_shape {m : ℕ} (s : Seed (2 * m)) : IsShape s.val := by
  refine ⟨fun i => ⟨s.2.1 i, DFunLike.congr_fun s.val.2 i⟩, Raw.minArc_two s.property.2, ?_⟩
  intro i _ h
  obtain ⟨hu, hv, _, he⟩ := h
  let j : Fin (2 * m) := ⟨i.val + 1, hu⟩
  have hj : (s.val.1 j : ℕ) = (s.val.1 i : ℕ) - 1 := congrArg Fin.val he
  by_cases h0 : (s.val.1 i : ℕ) = 0
  · have hlt : i < s.val.1 i := by assumption
    omega
  · exact s.2.2 i j rfl (by omega)

/-- A perfect reduced pairing of unspecified backbone size and specified genus. -/
abbrev GenusSeed (g : ℕ) := Σ k, {s : Seed k // s.val.genus = g}
/-- Relabel a shape by all its endpoints or by its arcs, equivalently. -/
def shapeSize (g : ℕ) : (Σ m, Shape g m) ≃ GenusSeed g := Equiv.ofBijective
    (fun p => ⟨2 * p.1, ⟨asSeed p.2, p.2.2.2⟩⟩) (by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have hi := congrArg Sigma.fst he
    change 2 * i = 2 * j at hi
    obtain rfl : i = j := by omega
    have hh := Sigma.mk.inj_iff.mp he
    exact congrArg (Sigma.mk i) (Subtype.ext (congrArg (fun z : {s : Seed (2 * i) // s.val.genus =
      g} => z.val.val) (eq_of_heq hh.2)))
  · rintro ⟨k, ⟨s, hg⟩⟩
    have hcard := GenusZero.two_mul_arcCount s.val
    have hcount : 2 * s.val.arcCount = k := by simpa [s.property.1] using hcard
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨s.val.arcCount, hcount.symm⟩
    exact ⟨⟨m, ⟨s.val, seed_shape s, hg⟩⟩, rfl⟩)

/-- A shape of the given genus together with its arc count. -/
abbrev Label (g : ℕ) := Σ m, Shape g m

/-- Index the typed stem decorations by the actual arcs of their particular shape. -/
def assigned (g lam r : ℕ) (hr : 1 ≤ r) (p : Label g) :
    ((diagrams 0 lam r).obj × (tuple (StemDec lam r hr) p.1).obj) ≃
    {w : Words (G lam r) (asSeed p.2) // Checked lam r w} :=
  let A := StemDec lam r hr
  let slots := (tupleFn A p.1).trans (Equiv.arrowCongr (arcNumber g p.1 p.2).symm (Equiv.refl
    A.obj))
  let Z := slots.trans (Equiv.piCongrRight fun _ => oneArc lam r hr)
  (Equiv.prodCongr (Equiv.refl _) Z).trans {
    toFun := fun ⟨e, d⟩ => ⟨(e, fun a => (d a).val), fun a => (d a).property⟩
    invFun := fun w => (w.val.1, fun a => ⟨w.val.2 a, w.2 a⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The shape has the required genus and all physical admissibility tests hold. -/
def RawOK (g lam r : ℕ) (t : Total Secondary) := t.2.1.val.genus = g ∧ Good lam r t.2.2

/-- The typed decoration class is exactly the admissible raw shape-word class of that genus. -/
def decRaw (g lam r : ℕ) (hr : 1 ≤ r) : (decorations g lam r hr).obj ≃ {x : Total Secondary //
    RawOK g lam r x} :=
  let split : (decorations g lam r hr).obj ≃ Σ p : Label g, G lam r × (tuple (StemDec lam r hr)
    p.1).obj :=
    ⟨fun ⟨e, ⟨m, s, d⟩⟩ => ⟨⟨m, s⟩, e, d⟩, fun ⟨⟨m, s⟩, e, d⟩ => (e, ⟨m, s, d⟩), fun _ => rfl,
      fun _ => rfl⟩
  let Fam := fun p : GenusSeed g => {w : Words Secondary p.2.val // Good lam r w}
  split.trans <| (Equiv.sigmaCongrRight (fun p => (assigned g lam r hr p).trans (validWords lam r
    (asSeed p.2)))).trans <|
    (Equiv.sigmaCongrLeft (β := Fam) (shapeSize g)).trans {
      toFun := fun ⟨⟨k, ⟨s, hs⟩⟩, ⟨w, hw⟩⟩ => ⟨⟨k, s, w⟩, hs, hw⟩
      invFun := fun ⟨⟨k, s, w⟩, hs, hw⟩ => ⟨⟨k, ⟨s, hs⟩⟩, ⟨w, hw⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Read a secondary diagram's bidegree in raw coordinates. -/
def weight (z : Secondary) := degree z.1 z.2.val.arcCount

private lemma fold_map {M : Type} [AddCommMonoid M] {s : Seed k} (f : A → B) (h : B →
    M) (w : Words A s) :
    fold h (mapW f w) = fold (h ∘ f) w := by
  simp only [Semantics.fold, mapW, List.map_map, Function.comp_def]
  rfl

private lemma fold_hom {M N : Type} [AddCommMonoid M] [AddCommMonoid N] {s : Seed k}
    (f : M →+ N) (h : A → M) (w : Words A s) : f (fold h w) = fold (f ∘ h) w := by
  simp only [Semantics.fold, map_add, map_sum, map_list_sum, List.map_map, Function.comp_def]

private lemma ladders_map {s : Seed k} (f : A → B) (w : Words A s) : ladders (mapW f w) = ladders w
    := by
  simp [ladders, mapW]

/-- The bidegree of an encoded decoration is the sum of the physical arc weights and the
weights of all the routed secondary intervals. -/
theorem typed_weight (g lam r : ℕ) (hr : 1 ≤ r) (d : (decorations g lam r hr).obj) :
    let w := (decRaw g lam r hr d).val.2.2
    (decorations g lam r hr).wt d = ladders w • arc.wt () + fold weight w := by
  rcases d with ⟨ext, ⟨m, s, ds⟩⟩
  let A := StemDec lam r hr
  let v (a : Arc s.val) := tupleFn A m ds (arcNumber g m s a)
  let t (a : Arc s.val) := (oneArc lam r hr (v a)).val
  let w : Words (G lam r) (asSeed s) := (ext, t)
  change (diagrams 0 lam r).wt ext + (0 + (tuple A m).wt ds) =
    ladders (mapW rawSec w) • arc.wt () + fold weight (mapW rawSec w)
  rw [zero_add, ladders_map, fold_map, tupleFn_wt]
  rw [← (arcNumber g m s).sum_comp (fun i => A.wt (tupleFn A m ds i))]
  let W := (diagrams 0 lam r).wt
  have hw : weight ∘ (rawSec (lam := lam) (r := r)) = W := funext (fun x => (sec_wt x).symm)
  rw [hw]
  have hp (a : Arc s.val) : A.wt (v a) = ((t a).2.length + 1) • arc.wt () +
      (W (t a).1.1 + W (t a).1.2 + ((t a).2.map (fun p => W p.1 + W p.2)).sum) := oneArc_weight ..
  change W ext + ∑ a : Arc s.val, A.wt (v a) = (∑ a : Arc s.val, ((t a).2.length + 1)) • arc.wt () +
    (W ext + ∑ a : Arc s.val, (W (t a).1.1 + W (t a).1.2 + ((t a).2.map (fun p =>
      W p.1 + W p.2)).sum))
  rw [sum_congr rfl (fun a _ => hp a), sum_add_distrib, sum_nsmul_assoc]
  exact add_left_comm ..

/-- The vertex and arc bidegrees can be read coordinate by coordinate on the raw side. -/
theorem weight_coords (g lam r : ℕ) (hr : 1 ≤ r) (d : (decorations g lam r hr).obj) :
    let w := (decRaw g lam r hr d).val.2.2
    (decorations g lam r hr).wt d 0 = vertices w ∧ (decorations g lam r hr).wt d 1 = arcs w := by
  let w := (decRaw g lam r hr d).val.2.2
  have hwt := typed_weight g lam r hr d
  change (decorations g lam r hr).wt d = ladders w • arc.wt () + fold weight w at hwt
  rw [hwt]
  have h (i : Fin 2) : (fold weight w) i = fold ((Finsupp.applyAddHom i) ∘ weight) w :=
    fold_hom (Finsupp.applyAddHom i) weight w
  have h0 : arc.wt () 0 = 2 := by simp [arc, atom]
  have h1 : arc.wt () 1 = 1 := by simp [arc, atom]
  simp only [Finsupp.add_apply, Finsupp.nsmul_apply, h, h0, h1, smul_eq_mul, mul_one, vertices,
    arcs]
  exact ⟨congrArg (· + fold Sigma.fst w) (Nat.mul_comm _ 2), rfl⟩

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Typed

/-! ### The bidegree-preserving RNA shape bijection -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Fibers
open MetaMathlibExt Enumeration Pack Raw Semantics Typed Middle Split
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt.HarerZagier
noncomputable section

/-- Genus, length and arc-count conditions at a fixed physical bidegree. -/
def PhysicalOK (g lam r : ℕ) (e : Degree) (x : Σ n, PartialChordDiagram n) :=
  x.1 = e 0 ∧ x.2.genus = g ∧ IsStructure lam r x.2 ∧ x.2.arcCount = e 1

/-- Admissible raw words of the chosen genus and bidegree, on a nonempty shape. -/
def WordOK (g lam r : ℕ) (e : Degree) (x : Total Secondary) :=
  RawOK g lam r x ∧ 0 < x.1 ∧ vertices x.2.2 = e 0 ∧ arcs x.2.2 = e 1

private lemma positive_size {k g : ℕ} (s : Seed k) (h : s.val.genus = g) (hg : 1 ≤ g) : 0 < k := by
  by_contra! h0
  obtain rfl : k = 0 := by omega
  have he : s.val.genus = 0 := Erasing.genus_zero_of_noncrossing _ (fun i => i.elim0)
  omega

/-- Equip the fixed-size RNA type with its explicit backbone-size index. -/
def atSize (g lam r : ℕ) (e : Degree) : RNA g lam r e ≃ {x // PhysicalOK g lam r e x} where
  toFun s := ⟨⟨e 0, s.val⟩, rfl, s.property⟩
  invFun := by rintro ⟨⟨n, s⟩, hn, h⟩; change n = e 0 at hn; subst n; exact ⟨s, h⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨n, s⟩, hn, h⟩; change n = e 0 at hn; subst n; rfl

private lemma agree {q : T} {g lam r : ℕ} (hg : 1 ≤ g) (hr : 1 ≤ r) (hlr : lam ≤ r + 1) {e
    : Degree} :
    PhysicalOK g lam r e (source q) ↔ WordOK g lam r e (target q) := by
  rw [source_eq, target_obs]
  change q.n = e 0 ∧ (assembled q.f (fields q)).genus = g ∧ IsStructure lam r (assembled q.f
    (fields q)) ∧
      (assembled q.f (fields q)).arcCount = e 1 ↔ ((shape q).val.genus = g ∧ Good lam r (words q)) ∧
      0 < q.b.val.c.length ∧ vertices (words q) = e 0 ∧ arcs (words q) = e 1
  rw [genus_eq, good_iff (q := q) hr hlr, vertices_eq, arcs_eq]
  constructor
  · rintro ⟨hn, hgen, hgood, ha⟩
    exact ⟨⟨hgen, hgood⟩, positive_size (shape q) hgen hg, hn, ha⟩
  · rintro ⟨⟨hgen, hgood⟩, _, hn, ha⟩; exact ⟨hn, hgen, hgood, ha⟩

/-- Read a typed decoration fiber as admissible raw words of the same bidegree. -/
def typedFiber (g lam r : ℕ) (hg : 1 ≤ g) (hr : 1 ≤ r) (e : Degree) :
    Fiber (decorations g lam r hr).wt e ≃ {x // WordOK g lam r e x} :=
  let E := decRaw g lam r hr
  let P := fun x : {t : Total Secondary // RawOK g lam r t} =>
    0 < x.val.1 ∧ vertices x.val.2.2 = e 0 ∧ arcs x.val.2.2 = e 1
  let f : Fiber (decorations g lam r hr).wt e ≃ {x // P x} := E.subtypeEquiv (by
    intro d
    obtain ⟨h₀, h₁⟩ := weight_coords g lam r hr d
    have hp := positive_size (E d).val.2.1 (E d).property.1 hg
    change _ ↔ 0 < (E d).val.1 ∧ vertices (E d).val.2.2 = e 0 ∧ arcs (E d).val.2.2 = e 1
    rw [and_iff_right hp, ← h₀, ← h₁]
    exact ⟨fun h => ⟨congrArg (· 0) h, congrArg (· 1) h⟩, fun ⟨hl, hr'⟩ => by
      rw [← Codec.degree_eta ((decorations g lam r hr).wt d), hl, hr', Codec.degree_eta]⟩)
  f.trans ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩, fun x => ⟨⟨x.val, x.property.1⟩,
    x.property.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Extracting the secondary intervals and length-checked stems at a specified vertex and arc
bidegree is a bijection, with the inverse obtained by interval insertion and stack inflation. -/
def shapeFiberEquiv {g lam r : ℕ} (hg : 1 ≤ g) (hr : 1 ≤ r) (hlr : lam ≤ r + 1) (e : Degree) :
    RNA g lam r e ≃ Fiber (decorations g lam r hr).wt e :=
  let E := source.symm.trans target
  let H : ∀ x, PhysicalOK g lam r e x ↔ WordOK g lam r e (E x) := by
    intro x
    obtain ⟨q, rfl⟩ := source.surjective x
    change _ ↔ WordOK g lam r e (target (source.symm (source q)))
    rw [Equiv.symm_apply_apply]; exact agree (q := q) (e := e) hg hr hlr
  (atSize g lam r e).trans ((E.subtypeEquiv H).trans (typedFiber g lam r hg hr e).symm)


end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Fibers
