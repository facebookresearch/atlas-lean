/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CPGRecognitionGrid
public import CSLibExt.Complexity.NPComplete.CPGRecognitionTrace
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP

/-!
# Certificates for CPG recognition

Only the labels in the edge list need paths. Zip the traces with endpoint occurrences
rather than copying possibly large vertex labels into the certificate. All records
with different labels are compared, so choosing any one record per label is sound.
Unused vertices get separate unit segments in fresh rows, outside the verifier.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CPGRecognition.Certificate

/-- A grid side and a trace for each endpoint occurrence. -/
abbrev Witness := ℕ × List Trace

/-- The labels of the edge list, with repetitions. -/
def labels (es : List (ℕ × ℕ)) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

/-- The input lists one of the two orientations of this edge. -/
abbrev Edge := IntervalGraphCompletionLineGraphs.listed

/-- The path tests, on records carrying their input labels. -/
def Good (es : List (ℕ × ℕ)) (N : ℕ) (rs : List (ℕ × Trace)) : Prop :=
  (∀ x ∈ labels es, ∃ r ∈ rs, r.1 = x) ∧
  ∀ r ∈ rs, Valid N r.2 ∧ ∀ s ∈ rs, r.1 ≠ s.1 →
    Separated r.2 s.2 ∧ (Edge es r.1 s.1 ↔ Touch r.2 s.2)

/-- Check the input syntax and the trace records. -/
def Accept (i : CPGRecognitionInstance) (c : Witness) : Prop :=
  WellFormed i ∧ Good i.2 c.1 ((labels i.2).zip c.2)

variable {i : CPGRecognitionInstance} {N : ℕ} {rs : List (ℕ × Trace)}

private lemma adj_iff {x y : Fin i.1} (hne : x ≠ y) :
    (Graph i).Adj x y ↔ Edge i.2 x y := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, and_iff_right hne]
  rfl

private lemma edge_labels {es : List (ℕ × ℕ)} {x y : ℕ} (h : Edge es x y) :
    x ∈ labels es ∧ y ∈ labels es := by
  rcases h with he | he
  · exact ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  · exact ⟨List.mem_append_right _ (List.mem_map_of_mem he),
      List.mem_append_left _ (List.mem_map_of_mem he)⟩

private lemma separate_of_no_contact {t u : Trace} (h : ¬Touch t u) : Separated t u := by
  refine ⟨?_, fun x hx hx' => (h ⟨x, hx, hx'⟩).elim⟩
  rintro ⟨a, b⟩ he ⟨c, d⟩ hf
  obtain ⟨ha, _⟩ := List.of_mem_zip he
  obtain ⟨hc, hd⟩ := List.of_mem_zip hf
  constructor
  · intro eq
    exact h ⟨a, ha, (Prod.mk.inj eq).1.symm ▸ hc⟩
  · intro eq
    have heq : a = d := congrArg Prod.fst eq
    exact h ⟨a, ha, heq.symm ▸ List.mem_cons_of_mem _ hd⟩

/-- Add an isolated vertex on the row `N + x`. -/
private def unitTrace (N x : ℕ) : Trace := ((0, N + x), [], (1, N + x))

private lemma unit_valid (x : Fin i.1) : Valid (N + i.1 + 2) (unitTrace N x) := by
  simp [Valid, unitTrace, points, steps, Step, BkVPGRecognition.GridAdj]
  omega

private lemma select (h : Good i.2 N rs) :
    ∃ T : Fin i.1 → Trace, (∀ v, Valid (N + i.1 + 2) (T v)) ∧
      ∀ u v, u ≠ v → Separated (T u) (T v) ∧ ((Graph i).Adj u v ↔ Touch (T u) (T v)) := by
  classical
  have hex (v : Fin i.1) : ∃ t, (v.val ∈ labels i.2 → (v.val, t) ∈ rs) ∧
      (v.val ∉ labels i.2 → t = unitTrace N v) := by
    by_cases hv : v.val ∈ labels i.2
    · obtain ⟨⟨x, t⟩, hr, hx⟩ := h.1 _ hv
      change x = v.val at hx
      exact ⟨t, fun _ => hx ▸ hr, fun hn => (hn hv).elim⟩
    · exact ⟨_, fun hh => (hv hh).elim, fun _ => rfl⟩
  choose T ht using hex
  have valid (v : Fin i.1) (hv : v.val ∈ labels i.2) : Valid N (T v) :=
    (h.2 _ ((ht v).1 hv)).1
  have row (v : Fin i.1) (hv : v.val ∉ labels i.2) (x : Point) (hx : x ∈ points (T v)) :
      x.2 = N + v.val := by
    rw [(ht v).2 hv] at hx
    simp only [unitTrace, points, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  have active (u v : Fin i.1) (hne : u ≠ v) (hm : Touch (T u) (T v)) :
      u.val ∈ labels i.2 ∧ v.val ∈ labels i.2 := by
    obtain ⟨x, hu, hv⟩ := hm
    by_cases a : u.val ∈ labels i.2 <;> by_cases b : v.val ∈ labels i.2
    · exact ⟨a, b⟩
    · have := (valid u a).2.1 _ hu
      have := row v b x hv
      omega
    · have := (valid v b).2.1 _ hv
      have := row u a x hu
      omega
    · exact (hne (Fin.ext (Nat.add_left_cancel ((row u a x hu).symm.trans (row v b x hv))))).elim
  refine ⟨T, ?_, ?_⟩
  · intro v
    by_cases hv : v.val ∈ labels i.2
    · exact (valid v hv).mono (by omega)
    · rw [(ht v).2 hv]; exact unit_valid v
  · intro u v hne
    rw [adj_iff hne]
    by_cases both : u.val ∈ labels i.2 ∧ v.val ∈ labels i.2
    · exact (h.2 _ ((ht u).1 both.1)).2 _ ((ht v).1 both.2) (Fin.val_injective.ne hne)
    · have hn := mt (active u v hne) both
      exact ⟨separate_of_no_contact hn, iff_of_false (mt edge_labels both) hn⟩

/-- Every accepting certificate gives the required representation, also when the
edge list is empty and the vertex count is given in binary. -/
theorem sound {c : Witness} (h : Accept i c) : WellFormed i ∧ CPGRecognitionFeasible i := by
  obtain ⟨T, hv, hs⟩ := select (i := i) h.2
  choose a b P hP using fun v => (hv v).walk
  refine ⟨h.1, _, a, b, P, fun v => (hP v).2, ?_, ?_⟩
  · intro u v hn
    exact ((hP u).1.separated (hP v).1).mp (hs u v hn).1
  · intro u v hn
    exact (hs u v hn).2.trans ((hP u).1.touch (hP v).1)

private lemma label_bound (h : WellFormed i) {x : ℕ} (hx : x ∈ labels i.2) : x < i.1 := by
  rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  · exact (h.2 e he).1
  · exact (h.2 e he).2.1

private lemma zip_labels (f : ℕ → Trace) (l : List ℕ) :
    l.zip (l.map f) = l.map (fun x => (x, f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A yes-instance has a certificate with two traces per edge and at most `N²`
interior points per trace on the grid of side `N = gridSide (2 * |E|)`. -/
theorem complete (hw : WellFormed i) (hf : CPGRecognitionFeasible i) :
    let N := gridSide (2 * i.2.length)
    ∃ ts : List Trace, Accept i (N, ts) ∧ ts.length = 2 * i.2.length ∧
      ∀ t ∈ ts, Valid N t ∧ t.2.1.length ≤ N * N := by
  classical
  let N := gridSide (2 * i.2.length)
  let L := labels i.2
  let V := {x : ℕ // x ∈ L}
  let embed (x : V) : Fin i.1 := ⟨x.val, label_bound hw x.property⟩
  have inj : Function.Injective embed := fun _ _ he => Subtype.ext (congrArg Fin.val he)
  have hl : L.length = 2 * i.2.length := by simp [L, labels, two_mul]
  have card : Fintype.card V ≤ 2 * i.2.length := by
    let f (x : V) : ↥L.toFinset := ⟨x.val, List.mem_toFinset.mpr x.property⟩
    have h : Function.Injective f := fun _ _ he => Subtype.ext
      (congrArg (fun v : ↥L.toFinset => v.val) he)
    have hc := Fintype.card_le_of_injective f h
    rw [Fintype.card_coe] at hc
    exact hc.trans (L.toFinset_card_le.trans hl.le)
  obtain ⟨K, a, b, P, hP⟩ := hf
  have sub : IsCPGRepresentation ((Graph i).comap embed) K (a ∘ embed) (b ∘ embed)
      (fun x => P (embed x)) := by
    exact ⟨fun x => hP.1 _, fun _ _ h => hP.2.1 _ _ (inj.ne h),
      fun _ _ h => hP.2.2 _ _ (inj.ne h)⟩
  obtain ⟨a', b', Q, hQ⟩ := sub.small card
  choose T hT using fun x => trace_of_path (hQ.1 x).1 (hQ.1 x).2
  let f (x : ℕ) := if hx : x ∈ L then T ⟨x, hx⟩ else default
  have hf (x : ℕ) (hx : x ∈ L) : f x = T ⟨x, hx⟩ := dite_eq_left hx
  refine ⟨L.map f, ⟨hw, ?_⟩, by rw [List.length_map, hl], ?_⟩
  · change Good i.2 N (L.zip (L.map f))
    rw [zip_labels]
    constructor
    · intro x hx; exact ⟨_, List.mem_map_of_mem hx, rfl⟩
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    let v : V := ⟨x, hx⟩
    have hv : Lists (Q v) (f x) := by rw [hf x hx]; exact (hT v).1
    refine ⟨hv.valid (hQ.1 v).1, ?_⟩
    rintro s hs hne
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    let u : V := ⟨y, hy⟩
    have hu : Lists (Q u) (f y) := by rw [hf y hy]; exact (hT u).1
    have hne' : v ≠ u := fun he => hne (congrArg Subtype.val he)
    refine ⟨(hv.separated hu).mpr (hQ.2.1 v u hne'), ?_⟩
    exact (adj_iff (i := i) (inj.ne hne')).symm.trans
      ((hQ.2.2 v u hne').trans (hv.touch hu).symm)
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    rw [hf x hx]
    exact ⟨(hT ⟨x, hx⟩).1.valid (hQ.1 _).1, (hT ⟨x, hx⟩).2⟩

end MetaMathlibExt.Complexity.NPComplete.CPGRecognition.Certificate
