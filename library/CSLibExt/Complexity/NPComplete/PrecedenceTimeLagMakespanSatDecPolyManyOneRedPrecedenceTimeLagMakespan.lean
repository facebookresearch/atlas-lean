/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fintype.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to single-machine scheduling with precedence time lags

The theorem `satDec_polyManyOneRed_precedenceTimeLagMakespan` composes the reduction
from SAT to CLIQUE with a scheduling construction. Each graph gives four equal blocks of
unit-time jobs. The lag and makespan force each block to occupy its own interval. In the two
middle blocks, precedence constraints fix a cutoff at which the early vertex pairs must be
exactly the ordered pairs of a clique. Conversely, a clique determines an ordering of each
block that meets every lag. The construction emits the encoded jobs and precedences in
polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

variable {n k : ℕ}

private abbrev width (n k : ℕ) := n * n + n + k + k * k + 4
private abbrev cutoff (k : ℕ) := k + k * k + 1
private abbrev leftAnchor (n k : ℕ) := n + k * k + 1
private abbrev rightAnchor (n k : ℕ) := k + 1 + n * n

private def jobLabel (d : ℕ) (r : Fin 4) (i : ℕ) := r.val * d + i

private def pairIndex (n : ℕ) (u v : ℕ) := v + n * u

private abbrev vertexCol (u : ℕ) := u + 1
private abbrev pairCol (n k u v : ℕ) := k + 1 + pairIndex n u v

private theorem pairIndex_lt (u v : Fin n) : pairIndex n u v < n * n := by
  simpa [pairIndex, finProdFinEquiv_apply_val] using (finProdFinEquiv (u, v)).isLt

private theorem pairIndex_inj {u v u' v' : Fin n}
    (h : pairIndex n u v = pairIndex n u' v') : (u, v) = (u', v') := by
  apply finProdFinEquiv.injective
  exact Fin.ext (by simpa [pairIndex, finProdFinEquiv_apply_val] using h)

private theorem pairCol_lt (u v : Fin n) : pairCol n k u v < width n k := by
  have := pairIndex_lt u v
  dsimp [pairCol, width]
  omega

private theorem jobLabel_lt {d : ℕ} (r : Fin 4) {x : ℕ} (hx : x < d) :
    jobLabel d r x < 4 * d := by
  fin_cases r <;> simp [jobLabel] <;> omega

private theorem jobLabel_inj {d : ℕ} {r s : Fin 4} {x y : ℕ}
    (hx : x < d) (hy : y < d) (h : jobLabel d r x = jobLabel d s y) :
    r = s ∧ x = y := by
  have hrepr (t : Fin 4) (z : ℕ) (hz : z < d) :
      jobLabel d t z / d = t.val ∧ jobLabel d t z % d = z :=
    (Nat.div_mod_unique (by omega : 0 < d)).2 ⟨by simp [jobLabel, Nat.mul_comm, Nat.add_comm], hz⟩
  have hr := hrepr r x hx
  have hs := hrepr s y hy
  rw [h] at hr
  exact ⟨Fin.ext (hr.1.symm.trans hs.1), hr.2.symm.trans hs.2⟩

-- Adjacent blocks share column bounds. All edges skipping a block are included.
private def Base (n k : ℕ) (r s : Fin 4) (x y : ℕ) : Prop :=
  r.val + 1 < s.val ∨ r.val + 1 = s.val ∧
    (x = 0 ∨ y + 1 = width n k ∨
      r = 0 ∧ x ≤ cutoff k ∧ y = leftAnchor n k ∨
      r = 1 ∧ (n < x ∧ x < leftAnchor n k ∧ y = rightAnchor n k ∨
        x = leftAnchor n k ∧ rightAnchor n k ≤ y) ∨
      r = 2 ∧ x = rightAnchor n k ∧ cutoff k ≤ y)

private instance instDecidableBase (n k : ℕ) (r s : Fin 4) (x y : ℕ) :
    Decidable (Base n k r s x y) := by
  unfold Base
  infer_instance

private def baseEdges (n k : ℕ) : List (ℕ × ℕ) :=
  (List.finRange 4).flatMap fun r => (List.finRange 4).flatMap fun s =>
    (List.range (width n k)).flatMap fun x => (List.range (width n k)).filterMap fun y =>
      if Base n k r s x y then some (jobLabel (width n k) r x, jobLabel (width n k) s y)
      else none

private def allowed (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide (v ≤ u ∨ (u, v) ∈ es)

private def pairEdges (n k : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) : List (ℕ × ℕ) :=
  let d := width n k
  let p := jobLabel d 2 (pairCol n k u v)
  [(jobLabel d 1 (vertexCol u), p), (jobLabel d 1 (vertexCol v), p)] ++
    (if allowed es u v then [] else [(jobLabel d 1 (leftAnchor n k), p)])

private def target (n k : ℕ) (es : List (ℕ × ℕ)) : PrecedenceTimeLagMakespanInstance :=
  (List.replicate (4 * width n k) 1,
    baseEdges n k ++ (List.range n).flatMap fun u => (List.range n).flatMap (pairEdges n k es u),
    width n k - 1, 4 * width n k)

private def Arc (n k : ℕ) (es : List (ℕ × ℕ)) (r s : Fin 4) (x y : ℕ) : Prop :=
  Base n k r s x y ∨ r = 1 ∧ s = 2 ∧
    ∃ u v : Fin n, y = pairCol n k u v ∧
      (x = vertexCol u ∨ x = vertexCol v ∨ x = leftAnchor n k ∧ allowed es u v = false)

private def job (es : List (ℕ × ℕ)) (r : Fin 4) (x : Fin (width n k)) : Job (target n k es) :=
  ⟨jobLabel (width n k) r x, by simpa [target] using jobLabel_lt r x.isLt⟩

private theorem job_injective (es : List (ℕ × ℕ)) :
    Function.Injective (fun p : Fin 4 × Fin (width n k) => job es p.1 p.2) := by
  intro p q h
  have hi := jobLabel_inj p.2.isLt q.2.isLt (congrArg Fin.val h)
  exact Prod.ext hi.1 (Fin.ext hi.2)

private theorem job_bijective (es : List (ℕ × ℕ)) :
    Function.Bijective (fun p : Fin 4 × Fin (width n k) => job es p.1 p.2) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨job_injective es, by simp [Job, target, Fintype.card_prod]⟩

private theorem mem_base {r s : Fin 4} {x y : ℕ} (hx : x < width n k) (hy : y < width n k) :
    (jobLabel (width n k) r x, jobLabel (width n k) s y) ∈ baseEdges n k ↔
      Base n k r s x y := by
  simp only [baseEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range,
    List.mem_filterMap]
  constructor
  · rintro ⟨r', s', x', hx', y', hy', h⟩
    split at h
    · rename_i hb
      obtain ⟨hr, hxx⟩ := jobLabel_inj hx' hx (Prod.mk.inj (Option.some.inj h)).1
      obtain ⟨hs, hyy⟩ := jobLabel_inj hy' hy (Prod.mk.inj (Option.some.inj h)).2
      subst r' s' x' y'
      exact hb
    · contradiction
  · intro h
    exact ⟨r, s, x, hx, y, hy, ite_eq_left h⟩

private theorem mem_pair {es : List (ℕ × ℕ)} {r s : Fin 4} {x y : ℕ}
    (hx : x < width n k) (hy : y < width n k) :
    (jobLabel (width n k) r x, jobLabel (width n k) s y) ∈
        (List.range n).flatMap (fun u => (List.range n).flatMap (pairEdges n k es u)) ↔
      r = 1 ∧ s = 2 ∧ ∃ u v : Fin n, y = pairCol n k u v ∧
        (x = vertexCol u ∨ x = vertexCol v ∨ x = leftAnchor n k ∧ allowed es u v = false) := by
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    have hp := pairCol_lt (k := k) (⟨u, hu⟩ : Fin n) (⟨v, hv⟩ : Fin n)
    have get (a : ℕ) (ha : a < width n k)
        (he : (jobLabel (width n k) r x, jobLabel (width n k) s y) =
          (jobLabel (width n k) 1 a, jobLabel (width n k) 2 (pairCol n k u v))) :
        (r = 1 ∧ x = a) ∧ s = 2 ∧ y = pairCol n k u v :=
      ⟨jobLabel_inj hx ha (Prod.mk.inj he).1, jobLabel_inj hy hp (Prod.mk.inj he).2⟩
    have hul : vertexCol u < width n k := by dsimp [width, vertexCol]; omega
    have hvl : vertexCol v < width n k := by dsimp [width, vertexCol]; omega
    have hal : leftAnchor n k < width n k := by dsimp [width, leftAnchor]; omega
    simp only [pairEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · obtain ⟨⟨hr, hxu⟩, hs, hyuv⟩ := get _ hul h
      exact ⟨hr, hs, ⟨u, hu⟩, ⟨v, hv⟩, hyuv, Or.inl hxu⟩
    · obtain ⟨⟨hr, hxv⟩, hs, hyuv⟩ := get _ hvl h
      exact ⟨hr, hs, ⟨u, hu⟩, ⟨v, hv⟩, hyuv, Or.inr (Or.inl hxv)⟩
    · cases hgood : allowed es u v with
      | true => simp [hgood] at h
      | false =>
        simp only [hgood, Bool.false_eq_true, ite_false, List.mem_singleton] at h
        obtain ⟨⟨hr, hxa⟩, hs, hyuv⟩ := get _ hal h
        exact ⟨hr, hs, ⟨u, hu⟩, ⟨v, hv⟩, hyuv, Or.inr (Or.inr ⟨hxa, hgood⟩)⟩
  · rintro ⟨rfl, rfl, u, v, rfl, h | h | ⟨h, hg⟩⟩
    · subst x
      exact ⟨u, u.isLt, v, v.isLt, by simp [pairEdges]⟩
    · subst x
      exact ⟨u, u.isLt, v, v.isLt, by simp [pairEdges]⟩
    · subst x
      exact ⟨u, u.isLt, v, v.isLt, by simp [pairEdges, hg]⟩

private theorem prec_job {es : List (ℕ × ℕ)} {r s : Fin 4} {x y : Fin (width n k)} :
    Prec (target n k es) (job es r x) (job es s y) ↔ Arc n k es r s x y := by
  change (jobLabel _ r x, jobLabel _ s y) ∈ baseEdges n k ++ _ ↔ _
  rw [List.mem_append, mem_base x.isLt y.isLt, mem_pair x.isLt y.isLt]
  rfl

private theorem arc_lt {es : List (ℕ × ℕ)} {r s : Fin 4} {x y : ℕ}
    (h : Arc n k es r s x y) : r.val < s.val := by
  rcases h with (h | ⟨h, _⟩) | ⟨rfl, rfl, _⟩
  · omega
  · omega
  · decide

private theorem target_wellFormed (es : List (ℕ × ℕ)) : WellFormed (target n k es) := by
  refine ⟨by simp [target], ?_, { irrefl := ?_, trans := ?_ }⟩
  · rintro ⟨a, b⟩ h
    simp only [target, List.mem_append, List.length_replicate] at h ⊢
    rcases h with h | h
    · simp only [baseEdges, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
      obtain ⟨r, _, s, _, x, hx, y, hy, he⟩ := h
      split at he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact ⟨jobLabel_lt r hx, jobLabel_lt s hy⟩
      · contradiction
    · simp only [List.mem_flatMap, List.mem_range] at h
      obtain ⟨u, hu, v, hv, he⟩ := h
      have hp := jobLabel_lt 2 (pairCol_lt (k := k) (⟨u, hu⟩ : Fin n) (⟨v, hv⟩ : Fin n))
      have hlu : vertexCol u < width n k := by dsimp [width, vertexCol]; omega
      have hlv : vertexCol v < width n k := by dsimp [width, vertexCol]; omega
      have hla : leftAnchor n k < width n k := by dsimp [width, leftAnchor]; omega
      simp only [pairEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (e | e) | e
      · cases e
        exact ⟨jobLabel_lt 1 hlu, hp⟩
      · cases e
        exact ⟨jobLabel_lt 1 hlv, hp⟩
      · split at e
        · simp at e
        · simp only [List.mem_singleton] at e
          cases e
          exact ⟨jobLabel_lt 1 hla, hp⟩
  · intro j
    obtain ⟨⟨r, x⟩, rfl⟩ := (job_bijective es).2 j
    exact fun h => (Nat.lt_irrefl r.val) (arc_lt (prec_job.mp h))
  · intro i j l
    obtain ⟨⟨r, x⟩, rfl⟩ := (job_bijective es).2 i
    obtain ⟨⟨s, y⟩, rfl⟩ := (job_bijective es).2 j
    obtain ⟨⟨t, z⟩, rfl⟩ := (job_bijective es).2 l
    intro h g
    have hrs := arc_lt (prec_job.mp h)
    have hst := arc_lt (prec_job.mp g)
    exact prec_job.mpr (Or.inl (Or.inl (by omega)))

private abbrev Col (n k : ℕ) := Fin (width n k)

private def Ranks (n k : ℕ) (es : List (ℕ × ℕ)) (p : Fin 4 → Equiv.Perm (Col n k)) : Prop :=
  ∀ (r s : Fin 4) (x y : Col n k), r.val + 1 = s.val → Arc n k es r s x y →
    (p r x).val ≤ (p s y).val

private theorem base_first (es : List (ℕ × ℕ)) {r s : Fin 4} (h : r.val + 1 = s.val)
    (y : Col n k) : Arc n k es r s 0 y :=
  Or.inl (Or.inr ⟨h, Or.inl rfl⟩)

private theorem base_last (es : List (ℕ × ℕ)) {r s : Fin 4} (h : r.val + 1 = s.val)
    (x : Col n k) : Arc n k es r s x (width n k - 1) :=
  Or.inl (Or.inr ⟨h, Or.inr (Or.inl (Nat.sub_add_cancel (by dsimp [width]; omega)))⟩)

-- Edges from the first column and into the last column bound the start times on both sides.
-- Within each resulting interval, injectivity turns the column ranks into a permutation.
private theorem feasible_iff_ranks (es : List (ℕ × ℕ)) :
    PrecedenceTimeLagMakespanFeasible (target n k es) ↔
      ∃ p, Ranks n k es p := by
  let d := width n k
  have hd : 0 < d := by dsimp [d, width]; omega
  constructor
  · rintro ⟨σ, hσ, hprec, hbound⟩
    let t (r : Fin 4) (x : Fin d) := σ (job es r x)
    have comp (r s : Fin 4) (x y : Fin d) (he : Arc n k es r s x y) :
        t r x + d ≤ t s y := by
      have h := hprec _ _ (prec_job.mpr he)
      change t r x + 1 + (d - 1) ≤ t s y at h
      omega
    let a : Fin d := ⟨0, hd⟩
    let b : Fin d := ⟨d - 1, by omega⟩
    have lo (r : Fin 4) (x : Fin d) : r.val * d ≤ t r x := by
      have h01 (y : Fin d) := comp 0 1 a y (base_first es (by decide) y)
      have h12 (y : Fin d) := comp 1 2 a y (base_first es (by decide) y)
      have h23 (y : Fin d) := comp 2 3 a y (base_first es (by decide) y)
      fin_cases r <;> simp only [Fin.reduceFinMk, Nat.zero_mul, Nat.succ_mul] <;>
        first | omega | (have := h01 x; have := h12 x; have := h23 x
                         have := h01 a; have := h12 a; omega)
    have hi (r : Fin 4) (x : Fin d) : t r x < (r.val + 1) * d := by
      have bound (s : Fin 4) (y : Fin d) : t s y < 4 * d :=
        Nat.lt_of_succ_le (hbound (job es s y))
      have h01 (y : Fin d) := comp 0 1 y b (base_last es (by decide) y)
      have h12 (y : Fin d) := comp 1 2 y b (base_last es (by decide) y)
      have h23 (y : Fin d) := comp 2 3 y b (base_last es (by decide) y)
      have := h01 x
      have := h12 x
      have := h23 x
      have := h12 b
      have := h23 b
      have := bound 3 b
      have := bound 3 x
      fin_cases r <;> simp only [Fin.reduceFinMk, Nat.reduceAdd, Nat.one_mul] <;> omega
    let col (r : Fin 4) (x : Fin d) : Fin d :=
      ⟨t r x - r.val * d, by have := hi r x; rw [Nat.succ_mul] at this; omega⟩
    have sum (r : Fin 4) (x : Fin d) : r.val * d + (col r x).val = t r x := by
      dsimp [col]
      have := lo r x
      omega
    have inj (r : Fin 4) : Function.Injective (col r) := by
      intro x y h
      have ht : t r x = t r y := by rw [← sum r x, ← sum r y, h]
      exact Fin.ext (jobLabel_inj x.isLt y.isLt (congrArg Fin.val (hσ.1 ht))).2
    let p (r : Fin 4) := Equiv.ofBijective (col r)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj r, rfl⟩)
    refine ⟨p, fun r s x y h he => ?_⟩
    have hc := comp r s x y he
    have hr := sum r x
    have hs := sum s y
    rw [← h, Nat.succ_mul] at hs
    change (col r x).val ≤ (col s y).val
    omega
  · rintro ⟨p, hp⟩
    classical
    let e := Equiv.ofBijective _ (job_bijective (n := n) (k := k) es)
    let t (z : Fin 4 × Fin d) := jobLabel d z.1 (p z.1 z.2)
    let σ (j : Job (target n k es)) := t (e.symm j)
    have ht (r : Fin 4) (x : Fin d) : σ (job es r x) = jobLabel d r (p r x) := by
      change t (e.symm (e (r, x))) = _
      rw [Equiv.symm_apply_apply]
    have hinj : Function.Injective t := by
      rintro ⟨r, x⟩ ⟨s, y⟩ h
      obtain ⟨rfl, hxy⟩ := jobLabel_inj (p r x).isLt (p s y).isLt h
      exact Prod.ext rfl ((p r).injective (Fin.ext hxy))
    refine ⟨σ, ⟨hinj.comp e.symm.injective, fun _ _ h => h⟩, ?_, ?_⟩
    · intro i j he
      obtain ⟨⟨r, x⟩, rfl⟩ := (job_bijective es).2 i
      obtain ⟨⟨s, y⟩, rfl⟩ := (job_bijective es).2 j
      rw [ht, ht]
      have ha := prec_job.mp he
      have hrs : r.val < s.val := arc_lt ha
      change jobLabel d r (p r x) + 1 + (d - 1) ≤ jobLabel d s (p s y)
      by_cases h : r.val + 1 = s.val
      · have hh := hp r s x y h ha
        simp only [jobLabel, ← h, Nat.succ_mul]
        omega
      · have hnext : r.val + 2 ≤ s.val := by omega
        have hmul := Nat.mul_le_mul_right d hnext
        rw [Nat.add_mul, Nat.mul_comm 2] at hmul
        have hcol := (p r x).isLt
        simp only [jobLabel]
        omega
    · intro i
      obtain ⟨⟨r, x⟩, rfl⟩ := (job_bijective es).2 i
      rw [ht]
      exact Nat.succ_le_of_lt (jobLabel_lt r (p r x).isLt)

private def early {d : ℕ} (p : Equiv.Perm (Fin d)) (j : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun x => (p x).val < j

private theorem card_early {d j : ℕ} (p : Equiv.Perm (Fin d)) (hj : j ≤ d) :
    (early p j).card = j := by
  let h (x : ℕ) (hx : x ∈ Finset.range j) : x < d :=
    (Finset.mem_range.mp hx).trans_le hj
  have he : early p j = ((Finset.range j).attachFin h).map p.symm.toEmbedding := by
    ext x
    simp only [early, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨p x, (Finset.mem_attachFin h).mpr (Finset.mem_range.mpr hx), p.symm_apply_apply x⟩
    · rintro ⟨y, hy, hyx⟩
      have h' : p x = y := by rw [← hyx]; exact p.apply_symm_apply y
      rw [h']
      exact Finset.mem_range.mp ((Finset.mem_attachFin h).mp hy)
  rw [he, Finset.card_map, Finset.card_attachFin, Finset.card_range]

private def vcol (u : Fin n) : Col n k :=
  ⟨vertexCol u, by have := u.isLt; dsimp [width, vertexCol]; omega⟩

private def pcol (u v : Fin n) : Col n k :=
  ⟨pairCol n k u v, pairCol_lt u v⟩

private def la (n k : ℕ) : Col n k :=
  ⟨leftAnchor n k, by dsimp [leftAnchor, width]; omega⟩

private def ra (n k : ℕ) : Col n k :=
  ⟨rightAnchor n k, by dsimp [rightAnchor, width]; omega⟩

private theorem anchor_ranks {es : List (ℕ × ℕ)} {p : Fin 4 → Equiv.Perm (Col n k)}
    (hp : Ranks n k es p) :
    (p 1 (la n k)).val = cutoff k ∧ (p 2 (ra n k)).val = cutoff k := by
  let a := la n k
  let b := ra n k
  let j := cutoff k
  have hj : j + 1 ≤ width n k := by dsimp [j, cutoff, width]; omega
  have hab : (p 1 a).val ≤ (p 2 b).val :=
    hp 1 2 a b (by decide) (Or.inl (Or.inr ⟨by decide, by
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩)))⟩))
  have hlow : j ≤ (p 1 a).val := by
    have hsub : early (Equiv.refl (Col n k)) (j + 1) ⊆
        early (p 0) ((p 1 a).val + 1) := by
      intro x hx
      have hx' : x.val ≤ j := Nat.le_of_lt_succ (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      exact Nat.lt_succ_of_le (hp 0 1 x a (by decide) (Or.inl (Or.inr
        ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, hx', rfl⟩))⟩)))
    have hc := Finset.card_le_card hsub
    rw [card_early _ hj, card_early _ (p 1 a).isLt] at hc
    omega
  have hhigh : (p 2 b).val ≤ j := by
    have hsub : early (p 3) (p 2 b).val ⊆ early (Equiv.refl (Col n k)) j := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change y.val < j
      by_contra! h
      exact (Nat.not_lt_of_ge (hp 2 3 b y (by decide) (Or.inl (Or.inr ⟨by decide, by
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))⟩)))) (Finset.mem_filter.mp hy).2
    have hc := Finset.card_le_card hsub
    rw [card_early _ (p 2 b).isLt.le, card_early _ (by omega)] at hc
    exact hc
  change (p 1 a).val = j ∧ (p 2 b).val = j
  exact ⟨by omega, by omega⟩

private def vertexEmbedding : Fin n ↪ Col n k :=
  ⟨vcol, fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩

private def pairEmbedding : Fin n × Fin n ↪ Col n k :=
  ⟨fun uv => pcol uv.1 uv.2, fun _ _ h =>
    pairIndex_inj (Nat.add_left_cancel (congrArg Fin.val h))⟩

private theorem pairCol_cases (y : Col n k) (lo : k < y.val)
    (hi : y.val < rightAnchor n k) :
    ∃ u v : Fin n, y = pcol u v := by
  let z : Fin (n * n) := ⟨y.val - (k + 1), by dsimp [rightAnchor] at hi; omega⟩
  obtain ⟨⟨u, v⟩, he⟩ := finProdFinEquiv.surjective z
  have he' := congrArg Fin.val he
  simp only [finProdFinEquiv_apply_val, z] at he'
  exact ⟨u, v, Fin.ext (by simp only [pcol, pairCol, pairIndex]; omega)⟩

-- At most k vertex columns and at least k² pair columns fit before their respective anchors.
-- Each early pair needs both endpoints early, so the pair columns exhaust the Cartesian square.
private theorem ranks_to_clique {es : List (ℕ × ℕ)} {p : Fin 4 → Equiv.Perm (Col n k)}
    (hp : Ranks n k es p) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, allowed es u v = true := by
  classical
  let j := cutoff k
  obtain ⟨hA, hB⟩ := anchor_ranks hp
  change (p 2 (ra n k)).val = j at hB
  have hj : j ≤ width n k := by dsimp [j, cutoff, width]; omega
  let S : Finset (Fin n) := Finset.univ.filter fun u => (p 1 (vcol u)).val < j
  let T : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun uv => (p 2 (pcol uv.1 uv.2)).val < j
  have hS : S.card ≤ k := by
    let valid (x : ℕ) (hx : x ∈ Finset.Ico (n + 1) (leftAnchor n k)) : x < width n k := by
      have := (Finset.mem_Ico.mp hx).2
      dsimp [leftAnchor, width] at *
      omega
    let D := (Finset.Ico (n + 1) (leftAnchor n k)).attachFin valid
    let E := S.map (vertexEmbedding (k := k))
    have hD (x : Col n k) : x ∈ D ↔ n < x.val ∧ x.val < leftAnchor n k := by
      simp only [D, Finset.mem_attachFin, Finset.mem_Ico, Nat.succ_le_iff]
    have zeroE : (0 : Col n k) ∉ E := by
      simp only [E, Finset.mem_map, not_exists]
      rintro u ⟨_, hu⟩
      have := congrArg Fin.val hu
      change u.val + 1 = 0 at this
      omega
    have zeroD : (0 : Col n k) ∉ D := by
      rw [hD]
      simp
    have disjoint : Disjoint D E := Finset.disjoint_left.mpr (by
      intro x hx he
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp he
      have h := ((hD _).mp hx).1
      have := u.isLt
      change n < u.val + 1 at h
      omega)
    have sub : insert 0 (D ∪ E) ⊆ early (p 1) j := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union] at hx
      simp only [early, Finset.mem_filter, Finset.mem_univ, true_and]
      have below (h : (p 1 x).val ≤ j) (hne : x ≠ la n k) : (p 1 x).val < j := by
        apply lt_of_le_of_ne h
        intro he
        exact hne ((p 1).injective (Fin.ext (he.trans hA.symm)))
      rcases hx with rfl | hx | hx
      · apply below
        · rw [← hB]
          exact hp 1 2 0 (ra n k) (by decide) (base_first es (by decide) _)
        · intro h
          have := congrArg Fin.val h
          simp [la, leftAnchor] at this
      · obtain ⟨hl, hr⟩ := (hD _).mp hx
        apply below
        · rw [← hB]
          exact hp 1 2 x (ra n k) (by decide) (Or.inl (Or.inr ⟨by decide, by
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨hl, hr, rfl⟩⟩)))⟩))
        · exact fun he => hr.ne (congrArg Fin.val he)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hu).2
    have hc := Finset.card_le_card sub
    rw [card_early _ hj, Finset.card_insert_of_notMem (by simp [zeroD, zeroE]),
      Finset.card_union_of_disjoint disjoint, Finset.card_map, Finset.card_attachFin,
      Nat.card_Ico] at hc
    dsimp [j, cutoff, leftAnchor] at hc
    omega
  have hT : k * k ≤ T.card := by
    let valid (x : ℕ) (hx : x ∈ Finset.range (k + 1)) : x < width n k := by
      have := Finset.mem_range.mp hx
      dsimp [width]
      omega
    let D := (Finset.range (k + 1)).attachFin valid
    have sub : early (p 2) j ⊆ D ∪ T.map pairEmbedding := by
      intro x hx
      have ht := (Finset.mem_filter.mp hx).2
      by_cases h : x.val ≤ k
      · exact Finset.mem_union_left _ ((Finset.mem_attachFin valid).mpr
          (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      have hl : x.val < rightAnchor n k := by
        by_contra! hn
        have he : Arc n k es 1 2 (la n k).val x :=
          Or.inl (Or.inr ⟨by decide, by
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, hn⟩⟩)))⟩)
        have hh := hp 1 2 (la n k) x (by decide) he
        omega
      obtain ⟨u, v, rfl⟩ := pairCol_cases x (by omega) hl
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
    have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [card_early _ hj, Finset.card_attachFin, Finset.card_range, Finset.card_map] at hc
    dsimp [j, cutoff] at hc
    omega
  have pairInfo (u v : Fin n) (h : (u, v) ∈ T) : u ∈ S ∧ v ∈ S ∧ allowed es u v = true := by
    have ht := (Finset.mem_filter.mp h).2
    have key (x : Col n k) (hx : x.val = vertexCol u ∨ x.val = vertexCol v ∨
        x.val = leftAnchor n k ∧ allowed es u v = false) : (p 1 x).val < j :=
      lt_of_le_of_lt (hp 1 2 x (pcol u v) (by decide)
        (Or.inr ⟨rfl, rfl, u, v, rfl, hx⟩)) ht
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, key _ (Or.inl rfl)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, key _ (Or.inr (Or.inl rfl))⟩, ?_⟩
    cases he : allowed es u v with
    | true => rfl
    | false =>
      have ht' := key (la n k) (Or.inr (Or.inr ⟨rfl, he⟩))
      omega
  have ht : T ⊆ S ×ˢ S := by
    rintro ⟨u, v⟩ huv
    exact Finset.mem_product.mpr ⟨(pairInfo u v huv).1, (pairInfo u v huv).2.1⟩
  have hc := Finset.card_le_card ht
  rw [Finset.card_product] at hc
  have hcard : S.card = k := by
    by_contra h
    have hl : S.card < k := lt_of_le_of_ne hS h
    have := Nat.mul_self_lt_mul_self hl
    omega
  have hfull : T = S ×ˢ S := Finset.eq_of_subset_of_card_le ht (by
    rw [Finset.card_product, hcard]
    exact hT)
  exact ⟨S, hcard, fun u hu v hv =>
    (pairInfo u v (hfull ▸ Finset.mem_product.mpr ⟨hu, hv⟩ : (u, v) ∈ T)).2.2⟩

private theorem prefixPermutation {m q : ℕ} (S : Finset (Fin m)) (hS : S.card = q) :
    ∃ e : Equiv.Perm (Fin m), ∀ x, x ∈ S ↔ (e x).val < q := by
  classical
  have hq : q ≤ m := by simpa [← hS] using Finset.card_le_univ S
  have hc : Sᶜ.card = m - q := by simp [Finset.card_compl, hS]
  let f : Fin q ⊕ Fin (m - q) ≃ Fin m := finSumEquivOfFinset hS hc
  let g : Fin q ⊕ Fin (m - q) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hq))
  refine ⟨f.symm.trans g, fun x => ?_⟩
  change x ∈ S ↔ (g (f.symm x)).val < q
  generalize h : f.symm x = z
  have hx : x = f z := by rw [← h, f.apply_symm_apply]
  rw [hx]
  rcases z with i | i
  · simp [f, g, finSumFinEquiv_apply_left, i.isLt]
  · have hn := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hc i)
    simp [f, g, finSumFinEquiv_apply_right, hn]

private noncomputable def placement {d : ℕ} (f : Fin d → ℕ)
    (hb : ∀ x, f x < d) (hi : Function.Injective f) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fun x => ⟨f x, hb x⟩) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ e => hi (congrArg Fin.val e), rfl⟩)

private def leftPlace (e : Equiv.Perm (Fin n)) (x : Col n k) : ℕ :=
  if h : 0 < x.val ∧ x.val ≤ n then
    let r := (e ⟨x.val - 1, by omega⟩).val
    r + 1 + (if r < k then 0 else k * k + 1)
  else if n < x.val ∧ x.val ≤ leftAnchor n k then x.val - n + k
  else x.val

private theorem leftPlace_bounds (e : Equiv.Perm (Fin n)) (hk : k ≤ n) (x : Col n k) :
    leftPlace e x < width n k := by
  have hx := x.isLt
  unfold leftPlace
  split
  · rename_i h
    have := (e ⟨x.val - 1, by omega⟩).isLt
    dsimp only
    split <;> dsimp [width] at * <;> omega
  · split <;> dsimp [leftAnchor, width] at * <;> omega

private theorem leftPlace_inj (e : Equiv.Perm (Fin n)) (hk : k ≤ n) :
    Function.Injective (leftPlace (k := k) e) := by
  intro x y h
  apply Fin.ext
  by_cases hx : 0 < x.val ∧ x.val ≤ n <;> by_cases hy : 0 < y.val ∧ y.val ≤ n
  · simp only [leftPlace, dite_eq_left hx, dite_eq_left hy] at h
    let u : Fin n := ⟨x.val - 1, by omega⟩
    let v : Fin n := ⟨y.val - 1, by omega⟩
    change (e u).val + 1 + (if (e u).val < k then 0 else k * k + 1) =
      (e v).val + 1 + (if (e v).val < k then 0 else k * k + 1) at h
    have h' : (e u).val = (e v).val := by split_ifs at h <;> omega
    have := congrArg Fin.val (e.injective (Fin.ext h'))
    dsimp [u, v] at this
    omega
  · have := (e ⟨x.val - 1, by omega⟩).isLt
    simp only [leftPlace, dite_eq_left hx, dite_eq_right hy] at h
    split_ifs at h <;> dsimp [leftAnchor] at * <;> omega
  · have := (e ⟨y.val - 1, by omega⟩).isLt
    simp only [leftPlace, dite_eq_right hx, dite_eq_left hy] at h
    split_ifs at h <;> dsimp [leftAnchor] at * <;> omega
  · simp only [leftPlace, dite_eq_right hx, dite_eq_right hy] at h
    split_ifs at h <;> dsimp [leftAnchor] at * <;> omega

private def rightPlace (e : Equiv.Perm (Fin (n * n))) (x : Col n k) : ℕ :=
  if h : k < x.val ∧ x.val < rightAnchor n k then
    let r := (e ⟨x.val - (k + 1), by dsimp [rightAnchor] at h; omega⟩).val
    k + 1 + r + (if r < k * k then 0 else n + 1)
  else if rightAnchor n k ≤ x.val ∧ x.val ≤ rightAnchor n k + n then
    x.val - n * n + k * k
  else x.val

private theorem rightPlace_bounds (e : Equiv.Perm (Fin (n * n))) (x : Col n k) :
    rightPlace e x < width n k := by
  have hx := x.isLt
  unfold rightPlace
  split
  · rename_i h
    have := (e ⟨x.val - (k + 1), by dsimp [rightAnchor] at h; omega⟩).isLt
    dsimp only
    split <;> dsimp [width] at * <;> omega
  · split <;> dsimp [rightAnchor, width] at * <;> omega

private theorem rightPlace_inj (e : Equiv.Perm (Fin (n * n))) (hk : k ≤ n) :
    Function.Injective (rightPlace (k := k) e) := by
  have hq := Nat.mul_le_mul hk hk
  intro x y h
  apply Fin.ext
  by_cases hx : k < x.val ∧ x.val < rightAnchor n k <;>
    by_cases hy : k < y.val ∧ y.val < rightAnchor n k
  · simp only [rightPlace, dite_eq_left hx, dite_eq_left hy] at h
    let u : Fin (n * n) := ⟨x.val - (k + 1), by dsimp [rightAnchor] at hx; omega⟩
    let v : Fin (n * n) := ⟨y.val - (k + 1), by dsimp [rightAnchor] at hy; omega⟩
    change k + 1 + (e u).val + (if (e u).val < k * k then 0 else n + 1) =
      k + 1 + (e v).val + (if (e v).val < k * k then 0 else n + 1) at h
    have h' : (e u).val = (e v).val := by split_ifs at h <;> omega
    have := congrArg Fin.val (e.injective (Fin.ext h'))
    dsimp [u, v] at this
    omega
  · have := (e ⟨x.val - (k + 1), by dsimp [rightAnchor] at hx; omega⟩).isLt
    simp only [rightPlace, dite_eq_left hx, dite_eq_right hy] at h
    split_ifs at h <;> dsimp [rightAnchor] at * <;> omega
  · have := (e ⟨y.val - (k + 1), by dsimp [rightAnchor] at hy; omega⟩).isLt
    simp only [rightPlace, dite_eq_right hx, dite_eq_left hy] at h
    split_ifs at h <;> dsimp [rightAnchor] at * <;> omega
  · simp only [rightPlace, dite_eq_right hx, dite_eq_right hy] at h
    split_ifs at h <;> dsimp [rightAnchor] at * <;> omega

private theorem clique_to_ranks {es : List (ℕ × ℕ)} (S : Finset (Fin n)) (hc : S.card = k)
    (hs : ∀ u ∈ S, ∀ v ∈ S, allowed es u v = true) : ∃ p, Ranks n k es p := by
  classical
  have hk : k ≤ n := by simpa [← hc] using Finset.card_le_univ S
  have hq := Nat.mul_le_mul hk hk
  obtain ⟨e, he⟩ := prefixPermutation S hc
  let T := (S ×ˢ S).map (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).toEmbedding
  have hT : T.card = k * k := by simp [T, Finset.card_product, hc]
  obtain ⟨f, hf⟩ := prefixPermutation T hT
  let p₁ := placement (leftPlace e) (leftPlace_bounds e hk) (leftPlace_inj e hk)
  let p₂ := placement (rightPlace f) (rightPlace_bounds f) (rightPlace_inj f hk)
  let p : Fin 4 → Equiv.Perm (Col n k) := fun r =>
    if r = 1 then p₁ else if r = 2 then p₂ else Equiv.refl _
  have lzero : (p₁ 0).val = 0 := by
    change leftPlace e 0 = 0
    simp [leftPlace]
  have rzero : (p₂ 0).val = 0 := by
    change rightPlace f 0 = 0
    have ha : 0 < rightAnchor n k := by dsimp [rightAnchor]; omega
    simp [rightPlace, ha.not_ge]
  have lpad (x : Col n k) (hl : n < x.val) (hr : x.val ≤ leftAnchor n k) :
      (p₁ x).val = x.val - n + k := by
    change leftPlace e x = _
    simp [leftPlace, hl.not_ge, hl, hr]
  have rpad (x : Col n k) (hl : rightAnchor n k ≤ x.val) :
      cutoff k ≤ (p₂ x).val := by
    change cutoff k ≤ rightPlace f x
    rw [rightPlace, dite_eq_right (fun h => hl.not_gt h.2)]
    split <;> dsimp [cutoff, rightAnchor] at * <;> omega
  have la_eq : (p₁ (la n k)).val = cutoff k := by
    rw [lpad _ (by dsimp [la, leftAnchor]; omega) le_rfl]
    dsimp [la, cutoff, leftAnchor]
    omega
  have ra_eq : (p₂ (ra n k)).val = cutoff k := by
    have h : (ra n k).val = rightAnchor n k := rfl
    change rightPlace f (ra n k) = _
    rw [rightPlace, dite_eq_right (by rw [h]; simp), ite_eq_left (by rw [h]; omega), h]
    dsimp [cutoff, rightAnchor]
    omega
  have llast (x : Col n k) (hx : x.val + 1 = width n k) : (p₁ x).val = x.val := by
    change leftPlace e x = _
    have h : leftAnchor n k < x.val := by dsimp [leftAnchor, width] at *; omega
    rw [leftPlace, dite_eq_right (by dsimp [leftAnchor] at h; omega), ite_eq_right (by omega)]
  have rlast (x : Col n k) (hx : x.val + 1 = width n k) : (p₂ x).val = x.val := by
    change rightPlace f x = _
    have h : rightAnchor n k + n < x.val := by dsimp [rightAnchor, width] at *; omega
    rw [rightPlace, dite_eq_right (by omega), ite_eq_right (by omega)]
  have lvertex (u : Fin n) : (p₁ (vcol u)).val =
      (e u).val + 1 + (if (e u).val < k then 0 else k * k + 1) := by
    have hu := u.isLt
    change leftPlace e (vcol u) = _
    rw [leftPlace, dite_eq_left (by dsimp [vcol, vertexCol]; omega)]
    dsimp only
    congr 2
  have rpair (u v : Fin n) :
      let r := (f (finProdFinEquiv (u, v))).val
      (p₂ (pcol u v)).val = k + 1 + r + (if r < k * k then 0 else n + 1) := by
    have hi := pairIndex_lt u v
    change rightPlace f (pcol u v) = _
    rw [rightPlace, dite_eq_left (by dsimp [pcol, pairCol, rightAnchor]; omega)]
    dsimp only
    have hi' : (⟨(pcol (k := k) u v).val - (k + 1), by
      dsimp [pcol, pairCol]; omega⟩ : Fin (n * n)) = finProdFinEquiv (u, v) := by
      apply Fin.ext
      simp [pcol, pairCol, pairIndex, finProdFinEquiv_apply_val]
    rw [hi']
  have hpair (u v : Fin n) :
      (p₁ (vcol u)).val ≤ (p₂ (pcol u v)).val ∧
        (p₁ (vcol v)).val ≤ (p₂ (pcol u v)).val ∧
        (allowed es u v = false → cutoff k ≤ (p₂ (pcol u v)).val) := by
    rw [lvertex, lvertex, rpair]
    let z := finProdFinEquiv (u, v)
    change _ ≤ k + 1 + (f z).val + (if (f z).val < k * k then 0 else n + 1) ∧
      _ ≤ k + 1 + (f z).val + (if (f z).val < k * k then 0 else n + 1) ∧ _
    have hu := (e u).isLt
    have hv := (e v).isLt
    by_cases h : (f z).val < k * k
    · obtain ⟨⟨a, b⟩, hab, hz⟩ := Finset.mem_map.mp ((hf z).2 h)
      have heq : (a, b) = (u, v) := finProdFinEquiv.injective hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp (heq ▸ hab : (u, v) ∈ S ×ˢ S)
      have hau := (he u).1 ha
      have hbv := (he v).1 hb
      have hg := hs u ha v hb
      simp [ite_eq_left h, ite_eq_left hau, ite_eq_left hbv, hg]
      omega
    · have hr : cutoff k ≤ k + 1 + (f z).val + (n + 1) := by
        dsimp [cutoff]
        omega
      refine ⟨?_, ?_, fun _ => by simpa [z, h] using hr⟩
      · rw [ite_eq_right h]
        split_ifs <;> omega
      · rw [ite_eq_right h]
        split_ifs <;> omega
  refine ⟨p, fun r s x y h ha => ?_⟩
  rcases ha with (h' | ⟨_, hb⟩) | ⟨rfl, rfl, u, v, hy, hx⟩
  · omega
  · rcases hb with h₀ | hlast | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₃⟩ | ⟨rfl, h₁, h₂⟩
    · have hx : x = 0 := Fin.ext (by simpa using h₀)
      subst x
      fin_cases r <;> simp [p, lzero, rzero]
    · have hp (t : Fin 4) : (p t y).val = y.val := by
        fin_cases t <;> simp [p, llast y hlast, rlast y hlast]
      rw [hp]
      have := (p r x).isLt
      omega
    · have hs : s = 1 := Fin.ext (by simpa using h.symm)
      have hy : y = la n k := Fin.ext h₂
      subst s y
      simpa [p, la_eq] using h₁
    · have hs : s = 2 := Fin.ext (by simpa using h.symm)
      subst s
      rcases h₃ with ⟨hl, hr, hy⟩ | ⟨hx, hy⟩
      · have hey : y = ra n k := Fin.ext hy
        subst y
        simp [p, lpad x hl hr.le, ra_eq]
        dsimp [cutoff, leftAnchor] at *
        omega
      · have hex : x = la n k := Fin.ext hx
        subst x
        simpa [p, la_eq] using rpad y hy
    · have hs : s = 3 := Fin.ext (by simpa using h.symm)
      have hx : x = ra n k := Fin.ext h₁
      subst s x
      simpa [p, ra_eq] using h₂
  · have hy' : y = pcol u v := Fin.ext hy
    subst y
    change (p₁ x).val ≤ (p₂ (pcol u v)).val
    rcases hx with hx | hx | ⟨hx, hab⟩
    · rw [show x = vcol u from Fin.ext hx]
      exact (hpair u v).1
    · rw [show x = vcol v from Fin.ext hx]
      exact (hpair u v).2.1
    · rw [show x = la n k from Fin.ext hx, la_eq]
      exact (hpair u v).2.2 hab

open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Computability (decodeNat encodeNat decode_encodeNat)

open Cslib.Complexity (isPolyTime_id)

private abbrev ticks (i : ℕ) : Bits := List.replicate i false

private abbrev unaryArg (x : Bits) (i : ℕ) : Bits := delimit (ticks i) ++ x

-- The reserve decreases by at least the length written in each pass. A test keeps
-- the iteration length-nonincreasing on arbitrary states as well.
private noncomputable def loopState (q : Polynomial ℕ) (x : Bits) (i : ℕ) (out : Bits) : Bits :=
  let reserve := ticks ((Polynomial.X * q).eval (unaryArg x i).length)
  delimit (ticks i) ++ (delimit x ++ (delimit reserve ++ out))

private noncomputable def nextState (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let i := (firstFrame s).tail.length
  let x := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame (afterFrame s))
  loopState q x i (f x i ++ out)

private noncomputable def loopStep (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty || decide (s.length < (nextState q f s).length) then s
  else nextState q f s

private theorem polyLoopStep (q : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (loopStep q f) := by
  have hi := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hidx : IsPolyTime fun s : Bits => ticks (firstFrame s).tail.length := by
    simpa [Function.comp_def] using hi.comp (polySize Polynomial.X)
  have harg := polyPack hi hx
  have harg' := polyPack hidx hx
  -- Reserve using multiplication of unary lengths via the polynomial X*q and a
  -- slightly larger reserve that depends on the entire current body argument.
  have hbody : IsPolyTime fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    simpa [Function.comp_def] using harg.comp hf
  have hpad := harg'.comp (polySize (Polynomial.X * q))
  have hout := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have hnext := polyPack hidx (polyPack hx (polyPack hpad (polyAppend hbody hout)))
  have hlen := (polyPair isPolyTime_id hnext).comp polyLengthLe
  have hite := polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyIte hlen hnext isPolyTime_id)
  convert hite using 2 with s
  change loopStep q f s = if (firstFrame s).isEmpty then s else
    if decide ((nextState q f s).length ≤ s.length) then nextState q f s else s
  rcases lt_or_ge s.length (nextState q f s).length with h | h
  · simp [loopStep, h, h.not_ge]
  · simp [loopStep, h, h.not_gt]

private theorem loop_transition {q : Polynomial ℕ} {f : Bits → ℕ → Bits}
    (hf : ∀ s, (f (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (x out : Bits) (i : ℕ) :
    loopStep q f (loopState q x (i + 1) out) = loopState q x i (f x i ++ out) := by
  have hmono : (unaryArg x i).length + 1 ≤ (unaryArg x (i + 1)).length := by
    simp only [unaryArg, ticks, List.length_append, length_delimit, List.length_replicate]
    omega
  have hres := Nat.mul_le_mul hmono (TM2Composition.eval_mono q
    (Nat.le_trans (Nat.le_succ _) hmono))
  rw [Nat.add_mul, Nat.one_mul] at hres
  have hbody := hf (unaryArg x i)
  simp only [unaryArg, firstFrame_delimit, afterFrame_delimit, List.length_replicate] at hbody
  have hlen : (loopState q x i (f x i ++ out)).length ≤
      (loopState q x (i + 1) out).length := by
    simp only [loopState, List.length_append, length_delimit, ticks, List.length_replicate,
      Polynomial.eval_mul, Polynomial.eval_X]
    simp only [unaryArg, List.length_append, length_delimit, List.length_replicate] at hres hbody
    omega
  have hn : nextState q f (loopState q x (i + 1) out) = loopState q x i (f x i ++ out) := by
    simp only [nextState, loopState, firstFrame_delimit, afterFrame_delimit, ticks,
      List.replicate_succ, List.tail_cons, List.length_replicate]
  rw [loopStep, hn]
  have he : (firstFrame (loopState q x (i + 1) out)).isEmpty = false := by
    simp [loopState, List.replicate_succ]
  simp [he, Nat.not_lt_of_ge hlen]

private theorem loop_output {q : Polynomial ℕ} {f : Bits → ℕ → Bits}
    (hf : ∀ s, (f (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (x : Bits) (i fuel : ℕ) (hi : i ≤ fuel) (out : Bits) :
    (loopStep q f)^[fuel] (loopState q x i out) =
      loopState q x 0 (((List.range i).flatMap (f x)) ++ out) := by
  induction i generalizing fuel out with
  | zero =>
    have h : loopStep q f (loopState q x 0 out) = loopState q x 0 out := by
      simp [loopStep, loopState]
    simpa using Function.iterate_fixed h fuel
  | succ i ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Function.iterate_succ_apply, loop_transition hf, ih fuel (by omega)]
      simp [List.range_succ, List.flatMap_append, List.append_assoc]

private def Tally (f : Bits → ℕ) : Prop := IsPolyTime fun s => ticks (f s)

private theorem polyTable {n : Bits → ℕ} {f : Bits → ℕ → Bits}
    (hn : Tally n) (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (n s)).flatMap (f s) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have ha := polyPack hn isPolyTime_id
  have hinit : IsPolyTime fun s => loopState q s (n s) [] :=
    polyPack hn (polyPack isPolyTime_id
      (polyPack (ha.comp (polySize (Polynomial.X * q))) (polyConst [])))
  have hiter := (polyLoopStep q hf).iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, loopStep]
    split
    · exact le_rfl
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      omega)
  have hend := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  convert (hinit.comp hiter).comp hend using 2 with s
  have hlen : n s ≤ (bitEncode (loopState q s (n s) [])).length + 1 := by
    simp only [length_bitEncode_bits, loopState, List.length_append, length_delimit,
      List.length_replicate]
    omega
  simp only [Function.comp_apply]
  rw [loop_output hq s (n s) _ hlen []]
  simp only [loopState, afterFrame_delimit, List.append_nil]

private theorem Tally.ofLength {f : Bits → Bits} (hf : IsPolyTime f) :
    Tally fun s => (f s).length := by
  simpa [Tally, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem Tally.constant (n : ℕ) : Tally fun _ => n := polyConst _

private theorem Tally.add {a b : Bits → ℕ} (ha : Tally a) (hb : Tally b) :
    Tally fun s => a s + b s := by
  simpa only [Tally, List.replicate_add] using polyAppend ha hb

private theorem Tally.suffix {a : Bits → ℕ} (ha : Tally a) : Tally (a ∘ afterFrame) :=
  polyAfterFrame.comp ha

private theorem Tally.mul {a b : Bits → ℕ} (ha : Tally a) (hb : Tally b) :
    Tally fun s => a s * b s := by
  unfold Tally
  convert polyTable ha (f := fun s _ => ticks (b s)) hb.suffix using 2 with s
  change ticks (a s * b s) = _
  induction a s with
  | zero => simp
  | succ i ih =>
    simp [List.range_succ, List.flatMap_append, Nat.succ_mul, List.replicate_add, ih]

private def Binary (f : Bits → ℕ) : Prop := IsPolyTime fun s => encodeNat (f s)

private theorem Binary.constant (c : ℕ) : Binary fun _ => c := polyConst _

private theorem Binary.add {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
    Binary fun s => a s + b s := by
  simpa only [Binary, decode_encodeNat] using polyEncodeAdd ha hb

private theorem Binary.mul {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
    Binary fun s => a s * b s := by
  simpa only [Binary, decode_encodeNat] using polyEncodeMul ha hb

private theorem Binary.lt {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [decode_encodeNat] using polyNatLt ha hb

private theorem Binary.le {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
    IsPolyTime fun s => decide (a s ≤ b s) := by
  have h (s : Bits) : (!decide (b s < a s)) = decide (a s ≤ b s) := by
    rcases lt_or_ge (b s) (a s) with h | h
    · simp [h, h.not_ge]
    · simp [h, h.not_gt]
  simpa only [h] using polyNotB (hb.lt ha)

private theorem Binary.eq {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
    IsPolyTime fun s => decide (a s = b s) := by
  simpa only [decode_encodeNat] using polyNatEq ha hb

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

-- A zero-vertex input to the clique converter serializes its unary threshold.
private theorem Tally.binary {a : Bits → ℕ} (ha : Tally a) : Binary a := by
  have ht : IsPolyTime fun s => List.replicate (a s) true := by
    have eqn (x : Bits) :
        scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) () x =
          List.replicate x.length true := by
      induction x with
      | nil => rfl
      | cons b x ih => simp [scan, List.replicate_succ, ih]
    simpa only [Function.comp_def, eqn, List.length_replicate] using
      ha.comp (polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ())
  have hin : IsPolyTime (fun s => encodeKG (a s) 0 []) := polyAppend ht (polyConst [false, false])
  unfold Binary
  convert ((hin.comp isPolyTime_cliqueToDensest).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))) using 2 with s
  simp only [Function.comp_apply, cliqueToDensest, decodeKG_encodeKG,
    show pairs 0 = [] from rfl]
  change _ = firstFrame (afterFrame (afterFrame (delimit (bitEncode (0 : ℕ)) ++
    (delimit (bitEncode (edgesOfBits 0 [])) ++
      (delimit (bitEncode (a s)) ++ bitEncode ((a s).choose 2))))))
  simp

private theorem polyPairCode {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
    IsPolyTime fun s => delimit (bitEncode (a s, b s)) :=
  (polyPack ha hb).comp polyDelimit

private theorem polyAllowed {a b : Bits → ℕ} {es : Bits → List (ℕ × ℕ)}
    (ha : Binary a) (hb : Binary b) (he : IsPolyTime fun s => bitEncode (es s)) :
    IsPolyTime fun s => allowed (es s) (a s) (b s) := by
  let same (c e : Bits) :=
    decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
      decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))
  have hs : IsPolyTime fun s => same (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine (· && ·)
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  have hmem := polyAnyF hs (polyPack ha hb) he
  convert IsPolyTime.combine (· || ·) (hb.le ha) hmem using 2 with s
  rw [anyF_decode (bitDecode_bitEncode (es s)) (Q := fun e => decide ((a s, b s) = e)) ?_]
  · apply Bool.eq_iff_iff.mpr
    simp [allowed]
  · rintro w ⟨x, y⟩ hw
    obtain ⟨hx, hy⟩ := decode_pair_fields hw
    change some (decodeNat (firstFrame w)) = some x at hx
    change some (decodeNat (afterFrame w)) = some y at hy
    simp [same, Option.some.inj hx, Option.some.inj hy, decode_encodeNat, Prod.mk.injEq]

private theorem polyOr {P Q : Bits → Prop} [DecidablePred P] [DecidablePred Q]
    (hp : IsPolyTime fun s => decide (P s)) (hq : IsPolyTime fun s => decide (Q s)) :
    IsPolyTime fun s => decide (P s ∨ Q s) := by
  convert IsPolyTime.combine (· || ·) hp hq using 2

private theorem polyAnd {P Q : Bits → Prop} [DecidablePred P] [DecidablePred Q]
    (hp : IsPolyTime fun s => decide (P s)) (hq : IsPolyTime fun s => decide (Q s)) :
    IsPolyTime fun s => decide (P s ∧ Q s) := by
  convert IsPolyTime.combine (· && ·) hp hq using 2

private theorem polyTest (P : Prop) [Decidable P] : IsPolyTime fun _ : Bits => decide P := by
  have h : IsPolyTime (fun _ : Bits => bitEncode (decide P)) := polyConst _
  exact (polyHead h : IsPolyTime fun _ : Bits => (bitEncode (decide P)).headD false)

private theorem polyWidth {n k : Bits → ℕ} (hn : Tally n) (hk : Tally k) :
    Tally fun s => width (n s) (k s) :=
  ((((hn.mul hn).add hn).add hk).add (hk.mul hk)).add (Tally.constant 4)

private theorem polyBase {n k x y : Bits → ℕ} (r t : Fin 4)
    (hn : Binary n) (hk : Binary k) (hx : Binary x) (hy : Binary y) :
    IsPolyTime fun s => decide (Base (n s) (k s) r t (x s) (y s)) := by
  let one := Binary.constant 1
  have hw : Binary fun s => width (n s) (k s) :=
    ((((hn.mul hn).add hn).add hk).add (hk.mul hk)).add (Binary.constant 4)
  have hc : Binary fun s => cutoff (k s) := (hk.add (hk.mul hk)).add one
  have ha : Binary fun s => leftAnchor (n s) (k s) := (hn.add (hk.mul hk)).add one
  have hb : Binary fun s => rightAnchor (n s) (k s) := (hk.add one).add (hn.mul hn)
  unfold Base
  have first := polyAnd (polyTest (r = 0)) (polyAnd (hx.le hc) (hy.eq ha))
  have middle := polyAnd (polyTest (r = 1))
    (polyOr (polyAnd (hn.lt hx) (polyAnd (hx.lt ha) (hy.eq hb)))
      (polyAnd (hx.eq ha) (hb.le hy)))
  have last := polyAnd (polyTest (r = 2)) (polyAnd (hx.eq hb) (hc.le hy))
  exact polyOr (polyTest _) (polyAnd (polyTest _) (polyOr (hx.eq (Binary.constant 0))
    (polyOr ((hy.add one).eq hw) (polyOr first (polyOr middle last)))))

private theorem encode_flatMap {α β : Type} [BitstringEncoding β]
    (xs : List α) (f : α → List β) :
    bitEncode (xs.flatMap f) = xs.flatMap (fun x => bitEncode (f x)) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem polyFixed {α : Type} (xs : List α) {f : α → Bits → Bits}
    (hf : ∀ x, IsPolyTime (f x)) : IsPolyTime fun s => xs.flatMap fun x => f x s := by
  induction xs with
  | nil => exact polyConst []
  | cons x xs ih => exact polyAppend (hf x) ih

private theorem polyBaseEdges {n k : Bits → ℕ} (hn : Tally n) (hk : Tally k) :
    IsPolyTime fun s => bitEncode (baseEdges (n s) (k s)) := by
  let emit (r t : Fin 4) (s : Bits) (x y : ℕ) :=
    if Base (n s) (k s) r t x y then
      delimit (bitEncode (jobLabel (width (n s) (k s)) r x, jobLabel (width (n s) (k s)) t y))
    else []
  have hcode (r t : Fin 4) (s : Bits) (x : ℕ) (ys : List ℕ) :
      bitEncode (ys.filterMap fun y => if Base (n s) (k s) r t x y then
        some (jobLabel (width (n s) (k s)) r x, jobLabel (width (n s) (k s)) t y)
        else none) = ys.flatMap (emit r t s x) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h : Base (n s) (k s) r t x y <;>
        simp [h, emit, bitEncode_cons, ih]
  have hpoly (r t : Fin 4) :
      IsPolyTime fun s => (List.range (width (n s) (k s))).flatMap fun x =>
        (List.range (width (n s) (k s))).flatMap (emit r t s x) := by
    have hd := polyWidth hn hk
    apply polyTable hd
    apply polyTable hd.suffix
    have hY := (Tally.ofLength polyFirstFrame).binary
    have hX := (Tally.ofLength polyFirstFrame).suffix.binary
    have hN := hn.suffix.suffix.binary
    have hK := hk.suffix.suffix.binary
    have hD := hd.suffix.suffix.binary
    have h1 := ((Binary.constant r.val).mul hD).add hX
    have h2 := ((Binary.constant t.val).mul hD).add hY
    convert polyIte (polyBase r t hN hK hX hY) (polyPairCode h1 h2) (polyConst [])
      using 2 with s
    simp [emit, Function.comp_def, jobLabel]
  have h (s : Bits) : bitEncode (baseEdges (n s) (k s)) =
      (List.finRange 4).flatMap fun r => (List.finRange 4).flatMap fun t =>
        (List.range (width (n s) (k s))).flatMap fun x =>
          (List.range (width (n s) (k s))).flatMap (emit r t s x) := by
    unfold baseEdges
    simp only [encode_flatMap, hcode]
  simp_rw [h]
  exact polyFixed _ (fun r => polyFixed _ (hpoly r))

private theorem polyPairEdges {n k : Bits → ℕ} {es : Bits → List (ℕ × ℕ)}
    (hn : Tally n) (hk : Tally k) (he : IsPolyTime fun s => bitEncode (es s)) :
    IsPolyTime fun s => bitEncode ((List.range (n s)).flatMap fun u =>
      (List.range (n s)).flatMap (pairEdges (n s) (k s) (es s) u)) := by
  let emit (s : Bits) (u v : ℕ) := bitEncode (pairEdges (n s) (k s) (es s) u v)
  have h (s : Bits) : bitEncode ((List.range (n s)).flatMap fun u =>
      (List.range (n s)).flatMap (pairEdges (n s) (k s) (es s) u)) =
      (List.range (n s)).flatMap fun u => (List.range (n s)).flatMap (emit s u) := by
    simp only [emit, encode_flatMap]
  simp_rw [h]
  apply polyTable hn
  apply polyTable hn.suffix
  have hv := (Tally.ofLength polyFirstFrame).binary
  have hu := (Tally.ofLength polyFirstFrame).suffix.binary
  have hN := hn.suffix.suffix.binary
  have hK := hk.suffix.suffix.binary
  have hD := (polyWidth hn hk).suffix.suffix.binary
  have hOne := Binary.constant 1
  have hA := (hD.add ((hN.add (hK.mul hK)).add hOne))
  have hU := hD.add (hu.add hOne)
  have hV := hD.add (hv.add hOne)
  have hP := ((Binary.constant 2).mul hD).add ((hK.add hOne).add (hv.add (hN.mul hu)))
  have htest := polyAllowed hu hv ((polyAfterFrame.comp polyAfterFrame).comp he)
  have htail := polyIte htest (polyConst []) (polyPairCode hA hP)
  convert polyAppend (polyPairCode hU hP) (polyAppend (polyPairCode hV hP) htail) using 2 with s
  simp [emit, Function.comp_def, pairEdges, jobLabel, bitEncode_cons, apply_ite bitEncode,
    vertexCol, pairCol, pairIndex, leftAnchor, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl]

-- A CLIQUE word starts with two unary fields. Count just the selected field.
-- The states skip its predecessor, read its digits, and ignore the remaining word.
private def countDigit : Option Bool → Bool → Option Bool × Bits
  | some true, b => (some b, [])
  | some false, true => (some false, [false])
  | some false, false => (none, [])
  | none, _ => (none, [])

private abbrev digitScan := scan countDigit (fun _ => [])

private def graphN (s : Bits) := (digitScan (some true) s).length
private def graphK (s : Bits) := (digitScan (some false) s).length

private theorem headerCounts (k n : ℕ) (bits : Bits) :
    graphN (encodeKG k n bits) = n ∧ graphK (encodeKG k n bits) = k := by
  have doneScan (w : Bits) : digitScan none w = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => exact ih
  have count (m : ℕ) (w : Bits) :
      digitScan (some false) (List.replicate m true ++ false :: w) = ticks m := by
    induction m with
    | zero => exact doneScan w
    | succ m ih =>
      simpa [List.replicate_succ, digitScan, scan, countDigit, ticks] using
        congrArg (false :: ·) ih
  have skip (m : ℕ) (w : Bits) :
      digitScan (some true) (List.replicate m true ++ false :: w) = digitScan (some false) w := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [List.replicate_succ, digitScan, scan, countDigit] using ih
  constructor <;> simp only [graphN, graphK, encodeKG, skip, count, ticks, List.length_replicate]

private def edgeField (s : Bits) : Bits := firstFrame (afterFrame (cliqueToDensest s))

private def graphEdges (s : Bits) : List (ℕ × ℕ) := (bitDecode (edgeField s)).getD []

private theorem edgeField_tuple (n : ℕ) (es : List (ℕ × ℕ)) (k t : ℕ) :
    firstFrame (afterFrame (bitEncode (n, es, k, t))) = bitEncode es := by
  change firstFrame (afterFrame (delimit (bitEncode n) ++
    (delimit (bitEncode es) ++ bitEncode (k, t)))) = _
  simp

private theorem polyGraphEdges : IsPolyTime fun s => bitEncode (graphEdges s) := by
  convert isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame) using 2 with s
  have canonical : ∃ es : List (ℕ × ℕ), edgeField s = bitEncode es := by
    unfold edgeField cliqueToDensest
    split
    · split
      · exact ⟨_, edgeField_tuple ..⟩
      · exact ⟨[], rfl⟩
    · exact ⟨[], rfl⟩
  obtain ⟨es, he⟩ := canonical
  change bitEncode (graphEdges s) = edgeField s
  simp only [graphEdges, he, bitDecode_bitEncode, Option.getD_some]

private def assemble (s : Bits) : Bits := bitEncode (target (graphN s) (graphK s) (graphEdges s))

private theorem polyAssemble : IsPolyTime assemble := by
  have hn : Tally graphN := Tally.ofLength (polyScan countDigit _ (some true))
  have hk : Tally graphK := Tally.ofLength (polyScan countDigit _ (some false))
  have hd := polyWidth hn hk
  have hcount := (Tally.constant 4).mul hd
  have hunit : IsPolyTime
      (fun s => bitEncode (List.replicate (4 * width (graphN s) (graphK s)) (1 : ℕ))) := by
    have hscan : IsPolyTime (scan (fun (_ : Unit) (_ : Bool) =>
        ((), delimit (bitEncode (1 : ℕ)))) (fun _ => []) ()) := polyScan _ _ _
    have he (w : Bits) :
        scan (fun (_ : Unit) (_ : Bool) => ((), delimit (bitEncode (1 : ℕ)))) (fun _ => []) () w =
          bitEncode (List.replicate w.length (1 : ℕ)) := by
      induction w with
      | nil => rfl
      | cons b w ih =>
        simp only [scan, List.length_cons, List.replicate_succ, bitEncode_cons, ih]
    simpa only [Function.comp_def, he, List.length_replicate] using hcount.comp hscan
  have hlag : Binary fun s => width (graphN s) (graphK s) - 1 := by
    have hN := hn.binary
    have hK := hk.binary
    have hb := ((((hN.mul hN).add hN).add hK).add (hK.mul hK)).add (Binary.constant 3)
    have h (a : ℕ) : a + 4 - 1 = a + 3 := by omega
    simpa only [width, h] using hb
  have hedge := polyAppend (polyBaseEdges hn hk) (polyPairEdges hn hk polyGraphEdges)
  convert polyPack hunit (polyPack hedge (polyPack hlag hcount.binary)) using 2 with s
  change delimit (bitEncode (List.replicate _ (1 : ℕ))) ++
    (delimit (bitEncode (_ ++ _ : List (ℕ × ℕ))) ++ _) = _
  simp only [bitEncode_eq_flatMap, List.flatMap_append]
  rfl

private theorem allowed_of_bits {bits : Bits} (hb : bits.length = (pairs n).length) (u v : Fin n) :
    allowed (edgesOfBits n bits) u v = true ↔ v.val ≤ u.val ∨ adjBits n bits u v = true := by
  by_cases h : u.val < v.val
  · have hm := mem_pairs.mpr ⟨h, v.isLt⟩
    have hn : (((pairs n).zip bits).map Prod.fst).Nodup := by
      rw [List.map_fst_zip hb.ge]
      exact pairs_nodup n
    have value (b : Bool) (hw : ((u.val, v.val), b) ∈ (pairs n).zip bits) :
        adjBits n bits u v = b := by
      simp [adjBits, min_eq_left h.le, max_eq_right h.le, KGVerify.lookup_of_mem hn hw]
    have hw : ∃ b, ((u.val, v.val), b) ∈ (pairs n).zip bits := by
      rw [← List.map_fst_zip hb.ge] at hm
      obtain ⟨⟨p, b⟩, hp, rfl⟩ := List.mem_map.mp hm
      exact ⟨b, hp⟩
    simp only [allowed, decide_eq_true_eq, h.not_ge, false_or, edgesOfBits,
      Cslib.Complexity.DensestKSubgraph.Internal.markedEdges, List.mem_filterMap]
    constructor
    · rintro ⟨⟨p, b⟩, hp, he⟩
      cases b with
      | false => simp at he
      | true =>
        have he' : p = (u.val, v.val) := Option.some.inj he
        subst p
        exact value true hp
    · intro he
      obtain ⟨b, hp⟩ := hw
      have he' := (value b hp).symm.trans he
      subst b
      exact ⟨_, hp, rfl⟩
  · simp [allowed, Nat.le_of_not_gt h]

private theorem graph_correct (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) =
      precedenceTimeLagMakespanDec (assemble (encodeKG k n bits)) := by
  have he : assemble (encodeKG k n bits) = bitEncode (target n k (edgesOfBits n bits)) := by
    obtain ⟨hn, hk⟩ := headerCounts k n bits
    simp only [assemble, hn, hk, graphEdges, edgeField, cliqueToDensest, decodeKG_encodeKG,
      hb, ↓reduceIte, edgeField_tuple, bitDecode_bitEncode, Option.getD_some]
  apply Bool.eq_iff_iff.mpr
  rw [he, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [precedenceTimeLagMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    target_wellFormed, true_and, feasible_iff_ranks]
  constructor
  · rintro ⟨S, hS⟩
    apply clique_to_ranks S hS.card_eq
    intro u hu v hv
    rw [allowed_of_bits hb]
    rcases le_or_gt v.val u.val with h | h
    · exact Or.inl h
    · exact Or.inr (hS.isClique hu hv (Fin.ne_of_val_ne h.ne)).2
  · rintro ⟨p, hp⟩
    obtain ⟨S, hc, hS⟩ := ranks_to_clique hp
    refine ⟨S, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, hc⟩
    intro u hu v hv hne
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (show u.val ≠ v.val from fun e => hne (Fin.ext e)) with h | h
    · exact ((allowed_of_bits hb u v).mp (hS u hu v hv)).resolve_left h.not_ge
    · rw [adjBits_comm]
      exact ((allowed_of_bits hb v u).mp (hS v hv u hu)).resolve_left h.not_ge

/-- **SAT reduces to `1|prec(l); pᵢ = 1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Leung, Vornberger and Witthoff (1984), as cited by H. L.
Bodlaender and M. Mallem, The Parameterized Complexity of Scheduling with Precedence Delays: Shuffle
Product and Directed Bandwidth, IWOCA 2026, Lecture Notes in Computer Science, 146-160,
doi:10.1007/978-3-032-27732-9_11, Section 3.2 (p. 11 of the author version, arXiv:2605.03727v1): on
one machine, with unit-time jobs, a common minimum precedence delay given as input and a makespan
bound, the problem is NP-complete. -/
public theorem satDec_polyManyOneRed_precedenceTimeLagMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceTimeLagMakespanDec
    := by
  refine ⟨assemble ∘ reduceClique, isPolyTime_reduceClique.comp polyAssemble, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact graph_correct 1 0 [] rfl
  | some φ =>
    exact graph_correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan
