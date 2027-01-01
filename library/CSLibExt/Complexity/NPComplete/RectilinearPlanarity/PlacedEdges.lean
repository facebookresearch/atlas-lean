/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.DrawingChart

/-!
# Checking a list of placed edges

Zip the two endpoint sites supplied for each edge with the input
pairs. Pairwise checks enforce single-valuedness on labels and
exclude invalid intersections. Isolated labels require no data.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- One pair of natural sites per edge. -/
abbrev Sites := (ℕ × ℕ) × (ℕ × ℕ)

/-- A listed pair with sites for its source and target. -/
abbrev Row := (ℕ × ℕ) × Sites

/-- All label equalities between two rows imply equality of sites. -/
def Consistent (r s : Row) :=
  (r.1.1 = s.1.1 → r.2.1 = s.2.1) ∧ (r.1.1 = s.1.2 → r.2.1 = s.2.2) ∧
  (r.1.2 = s.1.1 → r.2.2 = s.2.1) ∧ (r.1.2 = s.1.2 → r.2.2 = s.2.2)

/-- For distinct unordered pairs a nonempty box intersection has equal
corners and the two pairs share a label. -/
def Intersections (r t : Row) :=
  s(r.1.1,r.1.2) ≠ s(t.1.1,t.1.2) →
  let l := (r.2.1 ⊓ r.2.2) ⊔ (t.2.1 ⊓ t.2.2)
  let u := (r.2.1 ⊔ r.2.2) ⊓ (t.2.1 ⊔ t.2.2)
  l ≤ u → l = u ∧ (r.1.1 = t.1.1 ∨ r.1.1 = t.1.2 ∨ r.1.2 = t.1.1 ∨ r.1.2 = t.1.2)

/-- The zipped rows cover every listed pair, each row gives a nondegenerate axis
segment, and all ordered pairs of rows pass both consistency tests. -/
def Check (es : List (ℕ × ℕ)) (w : List Sites) :=
  let rs := es.zip w
  (∀ e ∈ es, ∃ r ∈ rs, r.1 = e) ∧ (∀ r ∈ rs, Axis r.2.1 r.2.2) ∧
    ∀ r ∈ rs, ∀ t ∈ rs, Consistent r t ∧ Intersections r t

/-- Write the two sites assigned by a chart candidate to each listed pair. -/
def witness (p : ℕ → ℕ × ℕ) (es : List (ℕ × ℕ)) : List Sites :=
  es.map (Prod.map p p)

variable {es : List (ℕ × ℕ)} {p : ℕ → ℕ × ℕ}

/-- A chart passes all checks when its endpoint sites are read in list order. -/
theorem Chart.check (h : Chart (Listed es) p) : Check es (witness p es) := by
  have hz : es.zip (witness p es) = es.map fun e => (e, Prod.map p p e) := by
    clear h
    induction es <;> simp_all [witness]
  unfold Check
  rw [hz]
  refine ⟨fun e he => ⟨_, List.mem_map_of_mem he, rfl⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨a,b⟩,he,rfl⟩ := List.mem_map.mp hr
    exact h.axis (a := a) (b := b) he
  · intro r hr t ht
    obtain ⟨⟨a,b⟩,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨c,d⟩,hf,rfl⟩ := List.mem_map.mp ht
    exact ⟨⟨congrArg p, congrArg p, congrArg p, congrArg p⟩,
      compatible_iff.mp (h.meet (a := a) (b := b) (c := c) (d := d) he hf)⟩

/-- Passing the checks supplies a single chart on all listed pairs. -/
theorem Check.chart {w} (h : Check es w) : ∃ p : ℕ → ℕ × ℕ, Chart (Listed es) p := by
  classical
  obtain ⟨cover,axis,tests⟩ := h
  have site (v : ℕ) : ∃ z, ∀ r ∈ es.zip w,
      (v = r.1.1 → z = r.2.1) ∧ (v = r.1.2 → z = r.2.2) := by
    by_cases hv : ∃ r ∈ es.zip w, v = r.1.1 ∨ v = r.1.2
    · obtain ⟨r,hr,rfl | rfl⟩ := hv
      · exact ⟨r.2.1, fun t ht => ⟨(tests r hr t ht).1.1, (tests r hr t ht).1.2.1⟩⟩
      · exact ⟨r.2.2, fun t ht => (tests r hr t ht).1.2.2⟩
    · exact ⟨(0,0), fun r hr => ⟨fun e => (hv ⟨r,hr,.inl e⟩).elim,
        fun e => (hv ⟨r,hr,.inr e⟩).elim⟩⟩
  choose p hp using site
  have mem {a b} (he : Listed es a b) : ((a,b), p a, p b) ∈ es.zip w := by
    obtain ⟨r,hr,hr'⟩ := cover (a,b) he
    rw [(hp a r hr).1 (by rw [hr']), (hp b r hr).2 (by rw [hr']), ← hr']
    exact hr
  exact ⟨p, fun _ _ he => axis _ (mem he),
    fun _ _ _ _ he hf => compatible_iff.mpr (tests _ (mem he) _ (mem hf)).2⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
