/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsDefs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to TIMETABLE DESIGN with three work periods

The reduction composes the one from SAT to three-colorability in
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness` with gadgets derived here, whose chains of
tasks carry the color of each vertex to its edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.TimetableDesign
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private abbrev Edges := List (ℕ × ℕ)
private abbrev Label := ℕ × ℕ × ℕ × ℕ

/-! ### Timetables as periods of required pairs -/

section Plan

variable (cs ts : List Label) (hours : Label → List ℕ) (jobs : Label → List Label)

-- Craftsman `c` of the list `cs` is available at `hours c` and has to spend one period on each
-- task of the list `ts` that is in `jobs c`.
private def jobInstance : TimetableDesignInstance :=
  (3, cs.length, ts.length, cs.map hours, ts.map fun _ => [0, 1, 2],
    cs.map fun c => ts.map fun t => if t ∈ jobs c then 1 else 0)

private def HasJob (c t : Label) : Prop := c ∈ cs ∧ t ∈ ts ∧ t ∈ jobs c

-- A timetable for the pairs `W c t`: craftsman `c` works on task `t` in period `p c t`.
private structure Plan (W : Label → Label → Prop) (p : Label → Label → ℕ) : Prop where
  hour {c t} : W c t → p c t ∈ hours c
  row {c t u} : W c t → W c u → p c t = p c u → t = u
  col {c d t} : W c t → W d t → p c t = p d t → c = d

variable {cs ts hours jobs}

private theorem restrictedWellFormed_jobInstance (hh : ∀ c, ∀ h ∈ hours c, h < 3) :
    RestrictedWellFormed (jobInstance cs ts hours jobs) := by
  simp only [RestrictedWellFormed, WellFormed, jobInstance, List.length_map, List.forall_mem_map,
    implies_true, true_and, and_true]
  exact ⟨⟨fun c _ => hh c, fun _ _ => by decide⟩, fun _ _ => by decide,
    fun _ _ _ _ => by split <;> omega⟩

private theorem feasible_jobInstance_iff (hcs : cs.Nodup) (hts : ts.Nodup)
    (hh : ∀ c, ∀ h ∈ hours c, h < 3) :
    TimetableDesignFeasible (jobInstance cs ts hours jobs) ↔
      ∃ p, Plan hours (HasJob cs ts jobs) p := by
  have entry (i : Fin cs.length) (k : Fin ts.length) :
      ((cs.map fun c => ts.map fun t => if t ∈ jobs c then 1 else 0).getD i []).getD k 0 =
        if ts[k] ∈ jobs cs[i] then 1 else 0 := by simp
  simp only [TimetableDesignFeasible, jobInstance, entry]
  constructor
  · rintro ⟨f, hav, hrow, hcol, hcard⟩
    have work : ∀ c t, HasJob cs ts jobs c t → ∃ h : ℕ,
        ∃ (i : Fin cs.length) (k : Fin ts.length) (x : Fin 3),
          cs[i] = c ∧ ts[k] = t ∧ h = x ∧ f i k x = true := by
      rintro c t ⟨hc, ht, hj⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (((hcard ⟨i, hi⟩ ⟨k, hk⟩).trans (ite_eq_left hj)) ▸ Nat.one_pos)
      exact ⟨x, ⟨i, hi⟩, ⟨k, hk⟩, x, rfl, rfl, rfl, (Finset.mem_filter.mp hx).2⟩
    choose! p hp using work
    refine ⟨p, fun hw => ?_, fun hw hw' he => ?_, fun hw hw' he => ?_⟩
    · obtain ⟨i, k, x, rfl, rfl, hx, hf⟩ := hp _ _ hw
      rw [hx]
      simpa using (hav i k x hf).1
    · obtain ⟨i, k, x, hi, rfl, hx, hf⟩ := hp _ _ hw
      obtain ⟨i', k', x', hi', rfl, hx', hf'⟩ := hp _ _ hw'
      obtain rfl : i = i' := Fin.ext (hcs.getElem_inj_iff.mp (hi.trans hi'.symm))
      obtain rfl : x = x' := Fin.ext (hx.symm.trans (he.trans hx'))
      rw [hrow x i k k' hf hf']
    · obtain ⟨i, k, x, rfl, hk, hx, hf⟩ := hp _ _ hw
      obtain ⟨i', k', x', rfl, hk', hx', hf'⟩ := hp _ _ hw'
      obtain rfl : k = k' := Fin.ext (hts.getElem_inj_iff.mp (hk.trans hk'.symm))
      obtain rfl : x = x' := Fin.ext (hx.symm.trans (he.trans hx'))
      rw [hcol x k i i' hf hf']
  · rintro ⟨p, hour, row, col⟩
    have job {i : Fin cs.length} {k : Fin ts.length} (h : ts[k] ∈ jobs cs[i]) :
        HasJob cs ts jobs cs[i] ts[k] := ⟨List.getElem_mem i.isLt, List.getElem_mem k.isLt, h⟩
    refine ⟨fun i k x => decide (ts[k] ∈ jobs cs[i] ∧ p cs[i] ts[k] = x.val), ?_, ?_, ?_, ?_⟩ <;>
      simp only [decide_eq_true_eq]
    · rintro i k x ⟨hj, hx⟩
      have := hx ▸ hour (job hj)
      exact ⟨by simpa using this, by simp; omega⟩
    · rintro x i k k' ⟨hj, hx⟩ ⟨hj', hx'⟩
      exact Fin.ext (hts.getElem_inj_iff.mp (row (job hj) (job hj') (hx.trans hx'.symm)))
    · rintro x k i i' ⟨hj, hx⟩ ⟨hj', hx'⟩
      exact Fin.ext (hcs.getElem_inj_iff.mp (col (job hj) (job hj') (hx.trans hx'.symm)))
    · intro i k
      split <;> rename_i hj
      · refine Finset.card_eq_one.mpr ⟨⟨p cs[i] ts[k], hh _ _ (hour (job hj))⟩, ?_⟩
        ext x
        rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun h => h.2.2.symm, fun h => ⟨Finset.mem_univ _, hj, h.symm⟩⟩
      · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => hj h.1)

end Plan

/-! ### The gadgets -/

-- Craftsmen and tasks are named `(k, a, j, v)`: a kind `k` below `kinds`, a color `a`, an index `j`
-- at most the number of edges and a vertex `v` below `n`. For each `a` and `v`, the tasks
-- `(0, a, j, v)` form a chain. The task `(1, a, j, 0)` tests that the ends of the edge at position
-- `j` do not both have color `a`.
private def labels (kinds n : ℕ) (es : Edges) : List Label :=
  List.range kinds ×ˢ List.range 3 ×ˢ List.range (es.length + 1) ×ˢ List.range n

-- The ends of the edge at position `j`, if there is one.
private def ends (es : Edges) (j : ℕ) : List ℕ :=
  ((es.drop j).take 1).flatMap fun e => [e.1, e.2]

-- Craftsman `(0, 0, 0, v)` starts the three chains of `v`, and the one whose first task it does in
-- period 0 gives the color of `v`. Craftsman `(1, a, j, v)` links two tasks of a chain, and
-- `(2, a, j, v)` connects the chain of an end `v` of an edge to a test. Craftsman `(3, a, j, 0)`
-- only blocks a period of a test. The other craftsmen have no work.
private def jobs (es : Edges) : Label → List Label
  | (k, a, j, v) =>
    if k = 0 ∧ a = 0 ∧ j = 0 then (List.range 3).map fun b => (0, b, 0, v)
    else if k = 1 then [(0, a, j, v), (0, a, j + 1, v)]
    else if k = 2 ∧ v ∈ ends es j then [(0, a, j + 1, v), (1, a, j, 0)]
    else if k = 3 ∧ v = 0 then [(1, a, j, 0)]
    else []

-- A link is available in period 0 and, alternately along the chain, in period 1 or 2.
private def hours (c : Label) : List ℕ :=
  if c.1 = 1 then [0, 1 + c.2.2.1 % 2] else if c.1 = 3 then [2 - c.2.2.1 % 2] else [0, 1, 2]

variable {n : ℕ} {es : Edges}

private abbrev GraphJob (n : ℕ) (es : Edges) : Label → Label → Prop :=
  HasJob (labels 4 n es) (labels 2 n es) (jobs es)

private theorem mem_labels {kinds k a j v : ℕ} :
    (k, a, j, v) ∈ labels kinds n es ↔ k < kinds ∧ a < 3 ∧ j ≤ es.length ∧ v < n := by
  simp [labels, Nat.lt_succ_iff]

private theorem nodup_labels (kinds : ℕ) : (labels kinds n es).Nodup :=
  List.nodup_range.product (List.nodup_range.product (List.nodup_range.product List.nodup_range))

private theorem mem_ends {j v : ℕ} :
    v ∈ ends es j ↔ ∃ h : j < es.length, v = es[j].1 ∨ v = es[j].2 := by
  unfold ends
  by_cases h : j < es.length
  · rw [List.drop_eq_getElem_cons h]
    change v ∈ [es[j].1, es[j].2] ↔ _
    simp [h]
  · rw [List.drop_eq_nil_of_le (by omega)]
    simp [h]

private theorem hours_lt (c : Label) : ∀ h ∈ hours c, h < 3 := by
  unfold hours
  split_ifs <;> simp <;> omega

/-! ### From a timetable to a coloring -/

private theorem start_job {a v : ℕ} (ha : a < 3) (hv : v < n) :
    GraphJob n es (0, 0, 0, v) (0, a, 0, v) := by
  simp [HasJob, mem_labels, jobs]
  omega

-- An end `v` of color `a` has only period 0 for the test `(1, a, j, 0)`.
private theorem end_zero {p : Label → Label → ℕ} (hp : Plan hours (GraphJob n es) p) {a v j : ℕ}
    (ha : a < 3) (hv : v < n) (hj : j < es.length) (hve : v ∈ ends es j)
    (h₀ : p (0, 0, 0, v) (0, a, 0, v) = 0) :
    GraphJob n es (2, a, j, v) (1, a, j, 0) ∧ p (2, a, j, v) (1, a, j, 0) = 0 := by
  obtain ⟨hour, row, col⟩ := hp
  have w₁ {i : ℕ} (hi : i ≤ es.length) : GraphJob n es (1, a, i, v) (0, a, i, v) := by
    simp [HasJob, mem_labels, jobs]; omega
  have w₂ {i : ℕ} (hi : i < es.length) : GraphJob n es (1, a, i, v) (0, a, i + 1, v) := by
    simp [HasJob, mem_labels, jobs]; omega
  -- no craftsman of the chain spends period 0 on the first of its tasks
  have chain (i : ℕ) (hi : i ≤ es.length) : p (1, a, i, v) (0, a, i, v) ≠ 0 := by
    induction i with
    | zero => grind [start_job ha hv]
    | succ i ih => grind [hours]
  have w₃ : GraphJob n es (2, a, j, v) (0, a, j + 1, v) := by
    simp [HasJob, mem_labels, jobs, hve]; omega
  have w₄ : GraphJob n es (2, a, j, v) (1, a, j, 0) := by
    simp [HasJob, mem_labels, jobs, hve]; omega
  have w₅ : GraphJob n es (3, a, j, 0) (1, a, j, 0) := by
    simp [HasJob, mem_labels, jobs]; omega
  have h₁ := chain j hj.le
  have h₂ := chain (j + 1) hj
  have := w₁ hj.le
  have := w₁ hj
  have := w₂ hj
  clear w₁ w₂ chain
  exact ⟨w₄, by grind [hours]⟩

private theorem color_of_plan (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {p : Label → Label → ℕ} (hp : Plan hours (GraphJob n es) p) : ∃ c, ColProper c es := by
  have pick (v : ℕ) (hv : v < n) : ∃ a : Fin 3, p (0, 0, 0, v) (0, a, 0, v) = 0 := by
    let g (a : Fin 3) : Fin 3 := ⟨_, hours_lt _ _ (hp.hour (start_job a.isLt hv))⟩
    have hg : Function.Injective g := fun a b h => Fin.ext (by
      simpa using hp.row (start_job a.isLt hv) (start_job b.isLt hv) (congrArg Fin.val h))
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hg 0
    exact ⟨a, congrArg Fin.val ha⟩
  choose! c hc using pick
  refine ⟨c, fun e he hsame => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨hu, hv, hne⟩ := hb _ he
  have h₁ := end_zero hp (c _).isLt hu hj (mem_ends.mpr ⟨hj, .inl rfl⟩) (hc _ hu)
  have h₂ := end_zero hp (c _).isLt hv hj (mem_ends.mpr ⟨hj, .inr rfl⟩) (hc _ hv)
  rw [← hsame] at h₂
  exact hne (by simpa using hp.col h₁.1 h₂.1 (h₁.2.trans h₂.2.symm))

/-! ### From a coloring to a timetable -/

-- The timetable of the coloring `c`, where `w j` is an end of the edge at position `j`.
private def timetable (c : ℕ → Fin 3) (w : ℕ → ℕ) : Label → Label → ℕ
  | (k, a, j, v), (t, b, i, _) =>
    if k = 0 then (b + 3 - c v) % 3
    else if k = 1 then
      if i = j then if a = c v then 1 + j % 2 else 0 else if a = c v then 0 else 1 + j % 2
    else if k = 2 then
      if t = 0 then if a = c v then 1 + j % 2 else 2 - j % 2
      else if v = w j then if a = c (w j) then 0 else 1 + j % 2
      else if a = c (w j) then 1 + j % 2 else 0
    else 2 - j % 2

private theorem plan_of_coloring {c : ℕ → Fin 3} (hc : ColProper c es) :
    ∃ p, Plan hours (GraphJob n es) p := by
  obtain ⟨w, x, hw⟩ : ∃ w x : ℕ → ℕ, ∀ {j v}, v ∈ ends es j →
      (c (w j)).val ≠ c (x j) ∧ (v = w j ∨ v = x j) := by
    refine ⟨fun j => (es.getD j (0, 0)).1, fun j => (es.getD j (0, 0)).2, fun {j v} hv => ?_⟩
    obtain ⟨hj, hv⟩ := mem_ends.mp hv
    simp only [List.getD_eq_getElem _ _ hj]
    exact ⟨Fin.val_ne_of_ne (hc _ (List.getElem_mem hj)), hv⟩
  refine ⟨timetable c w, ?_, ?_, ?_⟩
  · rintro ⟨k, a, j, v⟩ ⟨t, b, i, u⟩ -
    simp only [hours, timetable]
    split_ifs <;> simp <;> omega
  · rintro ⟨k, a, j, v⟩ ⟨t, b, i, u⟩ ⟨t', b', i', u'⟩ ⟨-, -, h⟩ ⟨-, -, h'⟩ he
    have hcv := (c v).isLt
    simp only [jobs, timetable] at h h' he
    grind (splits := 25)
  · rintro ⟨k, a, j, v⟩ ⟨k', a', j', v'⟩ ⟨t, b, i, u⟩ ⟨-, -, h⟩ ⟨-, -, h'⟩ he
    have hcv := (c v).isLt
    simp only [jobs, timetable] at h h' he
    grind (splits := 25)

/-! ### Polynomial time on canonical encodings -/

section PolyTime

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natSub const nil cons singleton listMap
  listFlatMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyBit)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyIf {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by simp

private theorem polyAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∧ q a) :=
  (PolyRaw.boolOp and hp hq).congr fun a => by simp

private theorem polyEq [DecidableEq β] {f g : α → β} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  refine ⟨fun x => [decide (F x = G x)], polyBit ((polyPair hF hG).comp polyListEq), fun a => ?_⟩
  simp only [hFe, hGe, PolyRaw.encode_bool]
  exact congrArg (fun b => [b])
    (decide_eq_decide.mpr (Computability.Encoding.encode_injective _).eq_iff)

private theorem polyMem [DecidableEq β] {f : α → β} {l : α → List β} (hf : PolyRaw f)
    (hl : PolyRaw l) : PolyRaw fun a => decide (f a ∈ l a) := by
  have h := listFlatMap (f := fun a x => if f a = x then [x] else []) hl
    (polyIf (polyEq (fst.comp hf) snd) (singleton snd) nil)
  refine ((pair (const 0) (h.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun a => ?_
  simp only [decide_eq_decide, List.length_pos_iff_exists_mem, List.mem_flatMap,
    List.mem_ite_nil_right, List.mem_singleton]
  exact ⟨fun ⟨_, x, hx, he, _⟩ => he ▸ hx, fun h => ⟨_, _, h, rfl, rfl⟩⟩

private theorem polyProduct {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => l a ×ˢ m a :=
  listFlatMap (f := fun a b => (m a).map (Prod.mk b)) hl
    (listMap (f := fun p c => (p.2, c)) (fst.comp hm) (pair (fst.comp snd) snd))

private theorem polyJobInstance {cs ts : α → List Label} {hours : Label → List ℕ}
    {jobs : α → Label → List Label} (hc : PolyRaw cs) (ht : PolyRaw ts) (hh : PolyRaw hours)
    (hj : PolyRaw fun p : α × Label => jobs p.1 p.2) :
    PolyRaw fun a => jobInstance (cs a) (ts a) hours (jobs a) := by
  have row : PolyRaw fun p : α × Label =>
      (ts p.1).map fun t => if t ∈ jobs p.1 p.2 then 1 else 0 :=
    listMap (f := fun p t => if t ∈ jobs p.1 p.2 then 1 else 0) (fst.comp ht)
      (polyIf (polyMem snd (fst.comp hj)) (const 1) (const 0))
  exact pair (const 3) (pair (hc.comp PolyRaw.length) (pair (ht.comp PolyRaw.length)
    (pair (listMap (f := fun _ => hours) hc (snd.comp hh))
    (pair (listMap (f := fun _ _ => [0, 1, 2]) ht (const _)) (listMap hc row)))))

private theorem polyLabels (kinds : ℕ) :
    PolyRaw fun q : List Bool × Edges => labels kinds q.1.length q.2 :=
  polyProduct (const _) (polyProduct (const _) (polyProduct
    ((cons (const (0, 0)) snd).comp PolyRaw.rangeLength) (fst.comp PolyRaw.rangeLength)))

private theorem polyHours : PolyRaw hours := by
  have hr : PolyRaw fun c : Label => c.2.2.1 % 2 :=
    (pair (snd_snd.comp fst) (const 2)).comp BinaryNatArith.natMod_raw
  exact polyIf (polyEq fst (const 1)) (cons (const 0) (singleton (natAdd (const 1) hr)))
    (polyIf (polyEq fst (const 3)) (singleton (natSub (const 2) hr)) (const _))

private theorem polyJobs : PolyRaw fun q : Edges × Label => jobs q.1 q.2 := by
  have hk : PolyRaw fun q : Edges × Label => q.2.1 := snd_fst
  have ha : PolyRaw fun q : Edges × Label => q.2.2.1 := snd_snd.comp fst
  have hj : PolyRaw fun q : Edges × Label => q.2.2.2.1 := snd_snd.comp snd_fst
  have hv : PolyRaw fun q : Edges × Label => q.2.2.2.2 := snd_snd.comp snd_snd
  have he : PolyRaw fun q : Edges × ℕ => ends q.1 q.2 :=
    listFlatMap (f := fun _ (e : ℕ × ℕ) => [e.1, e.2]) PolyRaw.dropTakeOne
      (cons snd_fst (singleton snd_snd))
  have next : PolyRaw fun q : Edges × Label => (0, q.2.2.1, q.2.2.2.1 + 1, q.2.2.2.2) :=
    pair (const 0) (pair ha (pair (natAdd hj (const 1)) hv))
  have test : PolyRaw fun q : Edges × Label => (1, q.2.2.1, q.2.2.2.1, 0) :=
    pair (const 1) (pair ha (pair hj (const 0)))
  exact polyIf (polyAnd (polyEq hk (const 0)) (polyAnd (polyEq ha (const 0)) (polyEq hj (const 0))))
    (listMap (f := fun (q : Edges × Label) b => (0, b, 0, q.2.2.2.2)) (const _)
      (pair (const 0) (pair snd (pair (const 0) (fst.comp hv)))))
    (polyIf (polyEq hk (const 1)) (cons (pair (const 0) (pair ha (pair hj hv))) (singleton next))
    (polyIf (polyAnd (polyEq hk (const 2)) (polyMem hv ((pair fst hj).comp he)))
      (cons next (singleton test))
    (polyIf (polyAnd (polyEq hk (const 3)) (polyEq hv (const 0))) (singleton test) nil)))

private def graphInstance (n : ℕ) (es : Edges) : TimetableDesignInstance :=
  jobInstance (labels 4 n es) (labels 2 n es) hours (jobs es)

private theorem polyGraphInstance :
    PolyRaw fun q : List Bool × Edges => graphInstance q.1.length q.2 :=
  polyJobInstance (polyLabels 4) (polyLabels 2) polyHours ((pair (fst.comp snd) snd).comp polyJobs)

end PolyTime

/-! ### The reduction -/

private theorem graphInstance_correct (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    timetableDesignThreePeriodsDec (bitEncode (graphInstance n es)) = true ↔
      ∃ c, ColProper c es := by
  simp only [timetableDesignThreePeriodsDec, bitDecode_bitEncode, decide_eq_true_eq, graphInstance,
    restrictedWellFormed_jobInstance hours_lt, true_and,
    feasible_jobInstance_iff (nodup_labels _) (nodup_labels _) hours_lt]
  exact ⟨fun ⟨_, hp⟩ => color_of_plan hb hp, fun ⟨_, hc⟩ => plan_of_coloring hc⟩

open GraphColoring.Hardness GraphColoring.Transducer
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- Pair the unary encoding of a graph, whose length bounds the vertices, with the edge list `gad`
-- of an equivalent graph.
private def graphBits (x : List Bool) : List Bool :=
  delimit (bitEncode x) ++ firstFrame (afterFrame (convF x))

private theorem polyGraphBits : IsPolyTime graphBits :=
  polyPack polyEncode ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)

private theorem graphBits_encodeE (n : ℕ) (es : Edges) :
    graphBits (encodeE n es) = bitEncode ((encodeE n es, gad n es) : List Bool × Edges) := by
  simp [graphBits, convF_encodeE, target, PolyRaw.encode_pair]

-- An edge that is no loop takes at least three bits.
private theorem le_length_encodeE : ∀ {es : Edges}, (∀ e ∈ es, e.1 ≠ e.2) →
    n + 3 * es.length ≤ (encodeE n es).length
  | [], _ => by simp [encodeE]
  | e :: es, h => by
    have he := h e List.mem_cons_self
    have ih := le_length_encodeE fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp [encodeE] at ih ⊢
    omega

/-- **SAT reduces to TIMETABLE DESIGN with `|H| = 3`, `A(t) = H` for every task, and `R(c, t) ∈
{0, 1}`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS19], comment; Even, Itai, and
Shamir (1976). -/
public theorem satDec_polyManyOneRed_timetableDesignThreePeriods :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec timetableDesignThreePeriodsDec := by
  obtain ⟨F, hF, henc⟩ := polyGraphInstance
  refine ⟨F ∘ graphBits ∘ reduceCol, (isPolyTime_reduceCol.comp polyGraphBits).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => have h := (wellFormed_target hb').2 e he; ⟨h.1, h.2.1, h.2.2.1⟩
  have hn := le_length_encodeE (n := n) fun e he => (hb e he).2.2
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx,
    graphBits_encodeE, henc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb',
    ← colorable_target_iff hb, graphInstance_correct fun e he =>
      ⟨(hg e he).1.trans_le hn, (hg e he).2.1.trans_le hn, (hg e he).2.2⟩]
  exact colorable_iff_exists_colProper hg

end MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods
