/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# SAT reduces to the MPT open shop with precedence and unit times

The reduction goes through CLIQUE and produces only instances of the classical open shop
`O|prec; p_ij = 1|C_max`, in which stage `s` uses machine `s` alone.

Source: the reduction and its proof are derived here. The reduction adapts the clique construction
for unit-time tasks on identical parallel machines of J. K. Lenstra and A. H. G. Rinnooy Kan,
"Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35,
doi:10.1287/opre.26.1.22 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan

open Finset (range Ico)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MultiprocessorTaskFlowShopPrecedenceMakespan
  (MultiprocessorTaskFlowShopPrecedenceMakespanInstance WellFormed)

/-! ### The instance -/

/-- The number of machines, for a graph on `n` vertices and a target size `k`. -/
private def mach (n k : ℕ) : ℕ := (n + 1) * (n + 1) + (k + 1) * (k + 1) + n + k

/-- The gate job. The jobs from `n` up to it precede it. -/
private def gate (n k : ℕ) : ℕ := (n + 1) * (n + 1) + (k + 1) * (k + 1) + 2 * n

/-- The job of the pair `(i, j)`, for `i, j ≤ n`. -/
private def pairJob (n k i j : ℕ) : ℕ := gate n k + 1 + (i * (n + 1) + j)

/-- The first filler that the gate job precedes. -/
private def late (n k : ℕ) : ℕ := gate n k + 1 + (n + 1) * (n + 1)

/-- The first filler without precedence constraints. -/
private def idle (n k : ℕ) : ℕ := late n k + (2 * ((k + 1) * (k + 1)) + n + k)

/-- The precedence arcs. The jobs `i` and `j` precede the job of the pair `(i, j)`, and so does
the gate job if `bad i j`. -/
private def arcs (n k : ℕ) (bad : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  ((List.range (n + 1)).flatMap fun i => (List.range (n + 1)).flatMap fun j =>
    (i, pairJob n k i j) :: (j, pairJob n k i j) ::
      if bad i j then [(gate n k, pairJob n k i j)] else []) ++
  (((List.range ((n + 1) * (n + 1) + (k + 1) * (k + 1) + n)).map fun t => (n + t, gate n k)) ++
    (List.range (2 * ((k + 1) * (k + 1)) + n + k)).map fun t => (gate n k, late n k + t))

/-- One stage per machine, `3 m` unit jobs and the bound `3 m` on `m` machines. -/
private def inst (n k : ℕ) (bad : ℕ → ℕ → Bool) :
    MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (mach n k, (List.range (mach n k)).map fun s => [s],
    List.replicate (3 * mach n k) (List.replicate (mach n k) 1), arcs n k bad, 3 * mach n k)

private theorem job_order (n k : ℕ) : n < gate n k ∧ gate n k < late n k ∧
    late n k < idle n k ∧ idle n k ≤ 3 * mach n k ∧ 0 < mach n k := by
  have : 0 < (n + 1) * (n + 1) := by positivity
  have : 0 < (k + 1) * (k + 1) := by positivity
  unfold idle late gate mach
  omega

private theorem pairJob_bounds {n k i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    gate n k < pairJob n k i j ∧ pairJob n k i j < late n k := by
  have h := Nat.mul_le_mul_right (n + 1) (show i + 1 ≤ n + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold pairJob late
  omega

private theorem pairJob_inj {n k i j i' j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : pairJob n k i j = pairJob n k i' j') : i = i' ∧ j = j' := by
  have e (i j : ℕ) (hj : j ≤ n) :
      (i * (n + 1) + j) / (n + 1) = i ∧ (i * (n + 1) + j) % (n + 1) = j :=
    (Nat.div_mod_unique (Nat.add_one_pos n)).2 ⟨by ring, by omega⟩
  have he : i * (n + 1) + j = i' * (n + 1) + j' := by unfold pairJob at h; omega
  have h₁ := e i j hj
  rw [he, (e i' j' hj').1, (e i' j' hj').2] at h₁
  exact ⟨h₁.1.symm, h₁.2.symm⟩

private theorem pairJob_surj {n k x : ℕ} (h : gate n k < x) (h' : x < late n k) :
    ∃ i ≤ n, ∃ j ≤ n, x = pairJob n k i j := by
  unfold late at h'
  refine ⟨(x - (gate n k + 1)) / (n + 1), Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_),
    (x - (gate n k + 1)) % (n + 1), Nat.le_of_lt_succ (Nat.mod_lt _ n.succ_pos), ?_⟩
  · change _ < (n + 1) * (n + 1)
    omega
  · rw [pairJob, Nat.div_add_mod']
    omega

private theorem mem_arcs {n k : ℕ} {bad : ℕ → ℕ → Bool} {x y : ℕ} :
    (x, y) ∈ arcs n k bad ↔
      (∃ i ≤ n, ∃ j ≤ n, y = pairJob n k i j ∧
        (x = i ∨ x = j ∨ x = gate n k ∧ bad i j = true)) ∨
      (n ≤ x ∧ x < gate n k ∧ y = gate n k) ∨
      (x = gate n k ∧ late n k ≤ y ∧ y < idle n k) := by
  simp only [arcs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    Prod.mk.injEq, List.mem_ite_nil_right, List.not_mem_nil, or_false, Nat.lt_succ_iff]
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨i, hi, j, hj, h⟩
      exact ⟨i, hi, j, hj, by tauto, by tauto⟩
    · rintro ⟨i, hi, j, hj, h⟩
      exact ⟨i, hi, j, hj, by tauto⟩
  · constructor
    · rintro ⟨t, ht, rfl, rfl⟩
      unfold gate
      omega
    · rintro ⟨h, h', rfl⟩
      exact ⟨x - n, by unfold gate at h'; omega, by omega, rfl⟩
  · constructor
    · rintro ⟨t, ht, rfl, rfl⟩
      unfold idle
      omega
    · rintro ⟨rfl, h, h'⟩
      exact ⟨y - late n k, by unfold idle at h'; omega, rfl, by omega⟩

/-- Every arc goes from a lower to a higher index and stays among the jobs. -/
private theorem arc_lt {n k : ℕ} {bad : ℕ → ℕ → Bool} {a : ℕ × ℕ} (ha : a ∈ arcs n k bad) :
    a.1 < a.2 ∧ a.2 < 3 * mach n k := by
  obtain ⟨x, y⟩ := a
  have := job_order n k
  dsimp only
  rcases mem_arcs.1 ha with ⟨i, hi, j, hj, rfl, hx⟩ | ⟨h, h', rfl⟩ | ⟨rfl, h, h'⟩
  · have := pairJob_bounds (k := k) hi hj
    omega
  · omega
  · omega

private theorem wellFormed_inst (n k : ℕ) (bad : ℕ → ℕ → Bool) : WellFormed (inst n k bad) := by
  refine ⟨⟨by simpa [inst] using (job_order n k).2.2.2.2.ne', by simp [inst], ?_⟩,
    by simp [inst, UnitJobs], ?_, ?_⟩
  · simp only [inst, List.map_map]
    exact List.nodup_range.map fun s t h => by simpa using h
  · intro a ha
    have := arc_lt ha
    simp only [inst, List.length_replicate]
    omega
  · intro j h
    have h' := Relation.TransGen.mono (p := (· < ·)) (fun x y hxy => (arc_lt hxy).1) _ _ h
    exact lt_irrefl j (by rwa [Relation.transGen_eq_self] at h')

/-! ### Open-shop schedules indexed by natural numbers -/

/-- `σ x s` is the start time of job `x < N` on machine `s < m`; the schedule obeys the arcs `A`
and ends by `K`. -/
private def IsSched (m N : ℕ) (A : List (ℕ × ℕ)) (K : ℕ) (σ : ℕ → ℕ → ℕ) : Prop :=
  (∀ x < N, ∀ s < m, σ x s < K) ∧ (∀ x < N, Set.InjOn (σ x) (range m)) ∧
    (∀ s < m, Set.InjOn (σ · s) (range N)) ∧
    ∀ a ∈ A, a.1 < N → a.2 < N → ∀ s < m, ∀ s' < m, σ a.1 s < σ a.2 s'

private theorem feasible_iff (m N : ℕ) (A : List (ℕ × ℕ)) (K : ℕ) :
    MultiprocessorTaskOpenShopPrecedenceMakespanFeasible
      (m, (List.range m).map fun s => [s], List.replicate N (List.replicate m 1), A, K) ↔
    ∃ σ, IsSched m N A K σ := by
  simp only [MultiprocessorTaskOpenShopPrecedenceMakespanFeasible, IsMPTOpenShopPrecedenceSchedule,
    IsMPTOpenShopSchedule, completionTime, Prec, Nat.Ico_succ_singleton,
    Finset.disjoint_singleton, List.get_eq_getElem, List.getElem_map, List.getElem_range,
    List.mem_singleton, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  rw [List.length_replicate, List.length_map, List.length_range]
  constructor
  · rintro ⟨σ, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    let τ (x s : ℕ) : ℕ := if h : x < N ∧ s < m then σ ⟨x, h.1⟩ ⟨s, h.2⟩ else 0
    have e {x s : ℕ} (hx : x < N) (hs : s < m) : τ x s = σ ⟨x, hx⟩ ⟨s, hs⟩ :=
      dite_eq_left ⟨hx, hs⟩
    refine ⟨τ, fun x hx s hs => ?_, fun x hx s hs s' hs' h => ?_, fun s hs x hx y hy h => ?_,
      fun a ha hx hy s hs s' hs' => ?_⟩
    · rw [e hx hs]
      exact h₄ _ _
    · rw [Finset.coe_range, Set.mem_Iio] at hs hs'
      rw [e hx hs, e hx hs'] at h
      by_contra hne
      exact h₁ _ _ _ (fun hf => hne (congrArg Fin.val hf)) h
    · rw [Finset.coe_range, Set.mem_Iio] at hx hy
      dsimp only at h
      rw [e hx hs, e hy hs] at h
      by_contra hne
      exact h₂ _ _ _ _ (fun hf => hne (congrArg (fun p => p.1.val) hf)) ⟨s, rfl, rfl⟩ h
    · rw [e hx hs, e hy hs']
      exact h₃ _ _ ha _ _
  · rintro ⟨σ, h₁, h₂, h₃, h₄⟩
    refine ⟨fun x s => σ x s, ⟨⟨fun x s s' hne h => hne (Fin.ext ?_), ?_⟩,
      fun x y ha s s' => h₄ _ ha x.isLt y.isLt _ s'.isLt _ s.isLt⟩, fun x s => h₁ _ x.isLt _ s.isLt⟩
    · exact h₂ _ x.isLt (by simp) (by simp) h
    · rintro x s y s' hne ⟨t, rfl, ht⟩ h
      obtain rfl : s = s' := Fin.ext ht
      exact hne (congrArg (·, s) (Fin.ext (h₃ _ s.isLt (by simp) (by simp) h)))

/-- Jobs assigned to `D` slots of `m` time units, at most `m` per slot, have a schedule. -/
private theorem exists_isSched {m N D : ℕ} {A : List (ℕ × ℕ)} (w : ℕ → ℕ)
    (hw : ∀ x < N, w x < D) (hc : ∀ u, ((range N).filter (w · = u)).card ≤ m)
    (hA : ∀ a ∈ A, w a.1 < w a.2) : ∃ σ, IsSched m N A (D * m) σ := by
  let p (x : ℕ) : ℕ := Nat.count (w · = w x) x
  have hp {x : ℕ} (hx : x < N) : p x < m := by
    refine (Nat.count_strict_mono (p := (w · = w x)) rfl hx).trans_le ?_
    rw [Nat.count_eq_card_filter_range]
    exact hc _
  have next {u v s s' : ℕ} (hs : s < m) (h : u < v) : u * m + s < v * m + s' := by
    have := Nat.mul_le_mul_right m (show u + 1 ≤ v from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hr {x s : ℕ} (hs : s < m) : (p x + s) % m < m := Nat.mod_lt _ (by omega)
  refine ⟨fun x s => w x * m + (p x + s) % m, fun x hx s hs => ?_, fun x hx s hs s' hs' h => ?_,
    fun s hs x hx y hy h => ?_, fun a ha hx hy s hs s' hs' => next (hr hs) (hA a ha)⟩
  · exact next (s' := 0) (hr hs) (hw x hx)
  · rw [Finset.coe_range, Set.mem_Iio] at hs hs'
    have h' : p x + s ≡ p x + s' [MOD m] := Nat.add_left_cancel h
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ h') hs hs'
  · rw [Finset.coe_range, Set.mem_Iio] at hx hy
    dsimp only at h
    have hw' : w x = w y := by
      rcases lt_trichotomy (w x) (w y) with hl | he | hl
      · exact absurd h (next (hr hs) hl).ne
      · exact he
      · exact absurd h (next (hr hs) hl).ne'
    rw [hw'] at h
    have h' : p x + s ≡ p y + s [MOD m] := Nat.add_left_cancel h
    have hpp := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ h') (hp hx) (hp hy)
    simp only [p, hw'] at hpp
    exact Nat.count_injective (p := (w · = w y)) hw' rfl hpp

/-- Three sets of at most `m` jobs, processed one after the other, give a schedule. -/
private theorem exists_isSched₃ {m N : ℕ} {A : List (ℕ × ℕ)} (F S R : Finset ℕ)
    (hF : F.card ≤ m) (hS : S.card ≤ m) (hR : R.card ≤ m)
    (hN : ∀ x < N, x ∈ F ∨ x ∈ S ∨ x ∈ R)
    (hA : ∀ x y, (x, y) ∈ A → y ∉ F ∧ (x ∈ F ∨ (x ∈ F ∨ x ∈ S) ∧ y ∉ S)) :
    ∃ σ, IsSched m N A (3 * m) σ := by
  classical
  refine exists_isSched (fun x => if x ∈ F then 0 else if x ∈ S then 1 else 2)
    (fun x _ => by split_ifs <;> omega) (fun u => ?_) fun ⟨x, y⟩ ha => ?_
  · refine (Finset.card_le_card (t := if u = 0 then F else if u = 1 then S else R)
      fun x hx => ?_).trans (by split_ifs <;> assumption)
    have := hN x
    grind
  · have := hA x y ha
    grind

/-! ### Schedules and sets without bad pairs -/

/-- A set of `k + 1` numbers up to `n`, one of them `n`, without bad pairs. -/
private def Good (n k : ℕ) (bad : ℕ → ℕ → Bool) (T : Finset ℕ) : Prop :=
  T ⊆ range (n + 1) ∧ n ∈ T ∧ T.card = k + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, bad i j = false

/-- The jobs of the first slot. -/
private def first (n k : ℕ) (T : Finset ℕ) : Finset ℕ := T ∪ Ico (n + 1) (gate n k)

/-- The jobs of the second slot. -/
private def second (n k : ℕ) (T : Finset ℕ) (G : Finset (ℕ × ℕ)) : Finset ℕ :=
  range (n + 1) \ T ∪ ({gate n k} ∪ (G.image (fun p => pairJob n k p.1 p.2) ∪
    Ico (idle n k) (3 * mach n k)))

private theorem card_first {n k : ℕ} {T : Finset ℕ} (hT : T ⊆ range (n + 1)) :
    (first n k T).card + (k + 1) = T.card + mach n k := by
  have hQ : 0 < (n + 1) * (n + 1) := by positivity
  rw [first, Finset.card_union_of_disjoint, Nat.card_Ico]
  · unfold gate mach
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have := Finset.mem_range.1 (hT hx)
    have := Finset.mem_Ico.1 hx'
    omega

private theorem card_second {n k : ℕ} {T : Finset ℕ} (G : Finset (ℕ × ℕ))
    (hT : T ⊆ range (n + 1)) :
    (second n k T G).card + T.card + (k + 1) * (k + 1) ≤ mach n k + (k + 1) + G.card := by
  have hQ : 0 < (n + 1) * (n + 1) := by positivity
  have h₁ : (second n k T G).card ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)
  have h₂ := Finset.card_image_le (s := G) (f := fun p => pairJob n k p.1 p.2)
  have h₃ := Finset.card_sdiff_add_card_eq_card hT
  rw [Finset.card_singleton, Nat.card_Ico] at h₁
  rw [Finset.card_range] at h₃
  have h₄ : 3 * mach n k - idle n k + (k + 1) * (k + 1) + n + 1 = mach n k + k := by
    unfold idle late gate mach
    omega
  omega

private theorem good_of_isSched {n k : ℕ} {bad : ℕ → ℕ → Bool} {σ : ℕ → ℕ → ℕ}
    (h : IsSched (mach n k) (3 * mach n k) (arcs n k bad) (3 * mach n k) σ) :
    ∃ T, Good n k bad T := by
  classical
  obtain ⟨hK, hjob, hmach, harc⟩ := h
  obtain ⟨o₁, o₂, o₃, o₄, hm⟩ := job_order n k
  set m := mach n k
  have prec {x y s s' : ℕ} (ha : (x, y) ∈ arcs n k bad) (hs : s < m) (hs' : s' < m) :
      σ x s < σ y s' :=
    harc _ ha ((arc_lt ha).1.trans (arc_lt ha).2) (arc_lt ha).2 s hs s' hs'
  -- The `m` operations of a job have different start times.
  have spread {x u v : ℕ} (hx : x < 3 * m) (h : ∀ s < m, u ≤ σ x s ∧ σ x s < v) : m ≤ v - u := by
    simpa using Finset.card_le_card_of_injOn (σ x) (s := range m) (t := Ico u v)
      (fun s hs => by simpa using h s (by simpa using hs)) (hjob x hx)
  have long {x t : ℕ} (hx : x < 3 * m) (ht : ∀ s < m, t ≤ σ x s) :
      ∃ s < m, t + m ≤ σ x s + 1 := by
    by_contra! hc
    have := spread (v := t + m - 1) hx fun s hs => ⟨ht s hs, by have := hc s hs; omega⟩
    omega
  -- The jobs from `n` to the gate job end by time `m`, and the successors of the gate job start
  -- after it.
  have early {x : ℕ} (hx : n ≤ x) (hx' : x < gate n k) : ∀ s < m, σ x s < m := by
    intro s hs
    obtain ⟨s₁, hs₁, e₁⟩ := long (x := gate n k) (t := σ x s + 1) (by omega)
      fun _ => prec (mem_arcs.2 (.inr (.inl ⟨hx, hx', rfl⟩))) hs
    obtain ⟨s₂, hs₂, e₂⟩ := long (x := late n k) (t := σ (gate n k) s₁ + 1) (by omega)
      fun _ => prec (mem_arcs.2 (.inr (.inr ⟨rfl, le_rfl, o₃⟩))) hs₁
    have := hK (late n k) (by omega) s₂ hs₂
    omega
  have after {y s : ℕ} (ha : (gate n k, y) ∈ arcs n k bad) (hs : s < m) : m < σ y s := by
    obtain ⟨s₁, hs₁, e₁⟩ := long (x := n) (t := 0) (by omega) fun _ _ => Nat.zero_le _
    have := prec (mem_arcs.2 (.inr (.inl ⟨le_rfl, o₁, rfl⟩))) hs₁ hs
    have := prec ha hs hs
    omega
  let T := (range (n + 1)).filter fun i => ∀ s < m, σ i s < m
  let G := (T ×ˢ T).filter fun p => bad p.1 p.2 = false
  have hT : T ⊆ range (n + 1) := Finset.filter_subset _ _
  have mem {i : ℕ} (hi : i ≤ n) (hd : ∀ s < m, σ i s < m) : i ∈ T :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hd⟩
  have hn : n ∈ T := mem le_rfl (early le_rfl o₁)
  -- Every job that ends by time `m` runs at time `0`.
  have h₁ : (first n k T).card ≤ m := by
    have key : ∀ x ∈ first n k T, x < 3 * m ∧ ∀ s < m, σ x s < m := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨hx, hd⟩ := Finset.mem_filter.1 hx
        exact ⟨by have := Finset.mem_range.1 hx; omega, hd⟩
      · obtain ⟨hx, hx'⟩ := Finset.mem_Ico.1 hx
        exact ⟨by omega, early (by omega) hx'⟩
    rw [← Finset.card_range m]
    refine Finset.card_le_card_of_forall_subsingleton (fun x s => σ x s = 0) (fun x hx => ?_)
      fun s hs x hx y hy => hmach s (by simpa using hs) (by simpa using (key x hx.1).1)
        (by simpa using (key y hy.1).1) (hx.2.trans hy.2.symm)
    by_contra! hc
    have := spread (u := 1) (key x hx).1 fun s hs =>
      ⟨Nat.one_le_iff_ne_zero.2 (hc s (by simpa using hs)), (key x hx).2 s hs⟩
    omega
  -- Every machine is busy at time `m`.
  have h₂ : m ≤ (second n k T G).card := by
    rw [← Finset.card_range m]
    refine Finset.card_le_card_of_forall_subsingleton (fun s x => x < 3 * m ∧ σ x s = m)
      (fun s hs => ?_) fun x _ s hs s' hs' => hjob x hs.2.1 hs.1 hs'.1 (hs.2.2.trans hs'.2.2.symm)
    rw [Finset.mem_range] at hs
    obtain ⟨x, hx, he⟩ := Finset.surjOn_of_injOn_of_card_le (σ · s) (s := range (3 * m))
      (t := range (3 * m)) (fun x hx => by simpa using hK x (by simpa using hx) s hs)
      (hmach s hs) le_rfl (show m ∈ (range (3 * m) : Set ℕ) by simp; omega)
    rw [Finset.coe_range, Set.mem_Iio] at hx
    dsimp only at he
    refine ⟨x, ?_, hx, he⟩
    have not_early (hd : ∀ s < m, σ x s < m) : False := (hd s hs).ne he
    have not_after (ha : (gate n k, x) ∈ arcs n k bad) : False := (after ha hs).ne' he
    have hxT : x ∉ T := fun hx => not_early (Finset.mem_filter.1 hx).2
    have hxe := fun h h' => not_early (early (x := x) h h')
    have hxa := fun h h' => not_after (mem_arcs.2 (.inr (.inr ⟨rfl, h, h'⟩)))
    by_cases hp : gate n k < x ∧ x < late n k
    · obtain ⟨i, hi, j, hj, rfl⟩ := pairJob_surj hp.1 hp.2
      have hij {v : ℕ} (hv : v = i ∨ v = j) (hv' : v ≤ n) : v ∈ T := mem hv' fun s' hs' =>
        (prec (mem_arcs.2 (.inl ⟨i, hi, j, hj, rfl, by tauto⟩)) hs' hs).trans_eq he
      have hb : bad i j = false := Bool.eq_false_iff.2 fun h =>
        not_after (mem_arcs.2 (.inl ⟨i, hi, j, hj, rfl, .inr (.inr ⟨rfl, h⟩)⟩))
      have : (i, j) ∈ G := by simp [G, hij, hi, hj, hb]
      simp only [second, Finset.mem_union, Finset.mem_image]
      exact .inr (.inr (.inl ⟨_, this, rfl⟩))
    · simp only [second, Finset.mem_union, Finset.mem_sdiff, Finset.mem_range,
        Finset.mem_singleton, Finset.mem_Ico]
      grind
  have c₁ := card_first (k := k) hT
  have c₂ := card_second (k := k) G hT
  have c₃ : G.card ≤ T.card * T.card := by
    rw [← Finset.card_product]
    exact Finset.card_filter_le _ _
  have c₄ : 0 < T.card := Finset.card_pos.2 ⟨n, hn⟩
  have hc : T.card = k + 1 := by
    by_contra hne
    have c₅ : T.card + 1 ≤ k + 1 := by omega
    have c₆ : (k + 1) * (k + 1) + T.card ≤ k + 1 + T.card * T.card := by omega
    nlinarith only [c₄, c₅, c₆]
  have hG : G.card = (T ×ˢ T).card := by
    rw [Finset.card_product]
    refine le_antisymm c₃ ?_
    rw [hc] at c₂ ⊢
    omega
  exact ⟨T, hT, hn, hc, fun i hi j hj =>
    Finset.card_filter_eq_iff.1 hG (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)⟩

private theorem isSched_of_good {n k : ℕ} {bad : ℕ → ℕ → Bool} {T : Finset ℕ}
    (hT : Good n k bad T) :
    ∃ σ, IsSched (mach n k) (3 * mach n k) (arcs n k bad) (3 * mach n k) σ := by
  classical
  obtain ⟨hsub, hn, hcard, hgood⟩ := hT
  obtain ⟨o₁, o₂, o₃, o₄, -⟩ := job_order n k
  have le {i : ℕ} (hi : i ∈ T) : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hsub hi))
  -- The jobs of the third slot.
  let third := ((range (n + 1) ×ˢ range (n + 1)) \ T ×ˢ T).image (fun p => pairJob n k p.1 p.2) ∪
    Ico (late n k) (idle n k)
  have mem₁ (x : ℕ) : x ∈ first n k T ↔ x ∈ T ∨ n < x ∧ x < gate n k := by simp [first]
  have mem₂ (x : ℕ) : x ∈ second n k T (T ×ˢ T) ↔ x = gate n k ∨ (x ≤ n ∧ x ∉ T) ∨
      (∃ i ∈ T, ∃ j ∈ T, pairJob n k i j = x) ∨ idle n k ≤ x ∧ x < 3 * mach n k := by
    simp [second, and_assoc]
  refine exists_isSched₃ (first n k T) (second n k T (T ×ˢ T)) third ?_ ?_ ?_ (fun x hx => ?_)
    fun x y ha => ?_
  · have := card_first (k := k) hsub
    omega
  · have := card_second (k := k) (T ×ˢ T) hsub
    rw [Finset.card_product, hcard] at this
    omega
  · have h₁ : third.card ≤ _ := Finset.card_union_le _ _
    have h₂ := Finset.card_image_le (s := (range (n + 1) ×ˢ range (n + 1)) \ T ×ˢ T)
      (f := fun p => pairJob n k p.1 p.2)
    have h₃ := Finset.card_sdiff_add_card_eq_card (Finset.product_subset_product hsub hsub)
    rw [Finset.card_product, Finset.card_product, Finset.card_range, hcard] at h₃
    rw [Nat.card_Ico] at h₁
    have : idle n k - late n k + (n + 1) * (n + 1) = mach n k + (k + 1) * (k + 1) := by
      unfold idle mach
      omega
    omega
  · have mem₃ : x ∈ third ↔ (∃ i ≤ n, ∃ j ≤ n, ¬(i ∈ T ∧ j ∈ T) ∧ pairJob n k i j = x) ∨
        late n k ≤ x ∧ x < idle n k := by
      simp [third, and_assoc]
    have := pairJob_surj (n := n) (k := k) (x := x)
    grind
  · rcases mem_arcs.1 ha with ⟨i, hi, j, hj, rfl, h⟩ | ⟨h, h', rfl⟩ | ⟨rfl, h, h'⟩
    · have := pairJob_bounds (k := k) hi hj
      have (i' j' : ℕ) (hj' : j' ∈ T) := pairJob_inj (k := k) (i := i') (i' := i) (le hj') hj
      grind
    · grind
    · have (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) := pairJob_bounds (k := k) (le hi) (le hj)
      grind

/-! ### Cliques -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (decodeNat encodeNat decode_encodeNat)
open MinimumEquivalentDigraph (pairEqRaw polyPairEqRaw)

private theorem exists_good_iff {n k : ℕ} {b : List Bool} (hb : b.length = (pairs n).length) :
    (∃ T, Good n k (fun i j => decide ((i, j) ∈ edgesOfBits n (b.map not))) T) ↔
      ∃ s, (toGraph n b).IsNClique k s := by
  have hb' : (b.map not).length = (pairs n).length := by rw [List.length_map, hb]
  rw [exists_natClique_iff]
  constructor
  · rintro ⟨T, hT, hn, hc, h⟩
    have lt {v : ℕ} (hv : v ∈ T.erase n) : v < n := by
      have := Finset.mem_range.1 (hT (Finset.mem_of_mem_erase hv))
      have := Finset.ne_of_mem_erase hv
      omega
    refine ⟨T.erase n, fun v hv => lt hv, by rw [Finset.card_erase_of_mem hn, hc]; rfl,
      fun u hu v hv huv => ?_⟩
    have := h u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    rw [decide_eq_false_iff_not, mem_edges hb' huv (lt hv),
      adjBits_map_not hb huv.ne (lt hu) (lt hv)] at this
    simpa using this
  · rintro ⟨S, hS, hc, h⟩
    have hn : n ∉ S := fun hn => lt_irrefl n (hS n hn)
    refine ⟨insert n S, fun v hv => ?_, Finset.mem_insert_self _ _,
      by rw [Finset.card_insert_of_notMem hn, hc], fun i hi j hj => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · simp
      · have := hS v hv
        simp only [Finset.mem_range]
        omega
    · rw [decide_eq_false_iff_not]
      intro he
      obtain ⟨hij, hjn⟩ := edge_increasing he
      dsimp only at hij hjn
      rw [mem_edges hb' hij hjn, adjBits_map_not hb hij.ne (hij.trans hjn) hjn,
        h i ((Finset.mem_insert.1 hi).resolve_left (by omega)) j
          ((Finset.mem_insert.1 hj).resolve_left (by omega)) hij] at he
      simp at he

private theorem dec_inst (n k : ℕ) (bad : ℕ → ℕ → Bool) :
    multiprocessorTaskOpenShopPrecedenceMakespanDec (bitEncode (inst n k bad)) = true ↔
      ∃ T, Good n k bad T := by
  simp only [multiprocessorTaskOpenShopPrecedenceMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed_inst, true_and]
  rw [inst, feasible_iff]
  exact ⟨fun ⟨_, h⟩ => good_of_isSched h, fun ⟨_, h⟩ => isSched_of_good h⟩

/-! ### The reduction on bit strings -/

private abbrev Word := List Bool

/-- The nonadjacent pairs of a CLIQUE instance, with its numbers in binary. -/
private def fields (y : Word) : Word := cliqueToDensest (flipKG y)

private def verts (y : Word) : ℕ := min (decodeNat (firstFrame (fields y))) y.length

private def size (y : Word) : ℕ :=
  min (decodeNat (firstFrame (afterFrame (afterFrame (fields y))))) y.length

private def apart (y : Word) (i j : ℕ) : Bool :=
  anyF pairEqRaw (bitEncode (i, j)) (firstFrame (afterFrame (fields y)))

private def toInst (y : Word) : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  inst (verts y) (size y) (apart y)

private theorem toInst_encodeKG {k n : ℕ} {b : Word} (hb : b.length = (pairs n).length) :
    toInst (encodeKG k n b) =
      inst n k fun i j => decide ((i, j) ∈ edgesOfBits n (b.map not)) := by
  let L := edgesOfBits n (b.map not)
  have hf : fields (encodeKG k n b) = delimit (bitEncode n) ++ (delimit (bitEncode L) ++
      (delimit (bitEncode k) ++ bitEncode (k.choose 2))) := by
    simp only [fields, flipKG, decodeKG_encodeKG, cliqueToDensest, List.length_map, hb, ite_true]
    rfl
  have hl : n ≤ (encodeKG k n b).length ∧ k ≤ (encodeKG k n b).length := by
    simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hv : verts (encodeKG k n b) = n := by
    rw [verts, hf, firstFrame_delimit]
    exact (congrArg (min · _) (decode_encodeNat n)).trans (min_eq_left hl.1)
  have hs : size (encodeKG k n b) = k := by
    rw [size, hf, afterFrame_delimit, afterFrame_delimit, firstFrame_delimit]
    exact (congrArg (min · _) (decode_encodeNat k)).trans (min_eq_left hl.2)
  rw [toInst, hv, hs]
  congr 1
  funext i j
  rw [apart, hf, afterFrame_delimit, firstFrame_delimit,
    anyF_decode (Q := fun e => decide (e = (i, j))) (bitDecode_bitEncode L) fun w e hw => ?_]
  · rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp [L]
  · obtain ⟨h₁, h₂⟩ := decode_pair_fields hw
    change some (decodeNat (firstFrame w)) = some e.1 at h₁
    change some (decodeNat (afterFrame w)) = some e.2 at h₂
    change pairEqRaw (delimit (encodeNat i) ++ encodeNat j) w = _
    rw [pairEqRaw, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decode_encodeNat,
      Option.some.inj h₁, Option.some.inj h₂, Bool.eq_iff_iff]
    simp [Prod.ext_iff]

/-- A number given in binary, cut off at a unary count, can be written in unary. -/
private theorem polyCut {t : Word → ℕ} (ht : PolyCount t) {f : Word → Word} (hf : IsPolyTime f) :
    PolyCount fun y => min (decodeNat (f y)) (t y) := by
  have h := polyFlatMapRange (f := fun y i => if decide (i < decodeNat (f y)) then [false] else [])
    ht (by
      simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat, Function.comp_apply] using
        polyIte (polyNatLt (PolyCount.length polyFirstFrame).binary (polyAfterFrame.comp hf))
          (polyConst [false]) (polyConst []))
  have cut (v t : ℕ) : List.replicate (min v t) false =
      (List.range t).flatMap fun i => if decide (i < v) then [false] else [] := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.flatMap_append, ← ih]
      by_cases h : t < v
      · simp [h, min_eq_right h.le, List.replicate_succ']
      · simp [h, min_eq_left (not_lt.1 h), min_eq_left ((not_lt.1 h).trans t.le_succ)]
  unfold PolyCount
  simpa only [cut] using h

/-! ### Encoded lists -/

private theorem polyNil {α : Type} [MetaMathlibExt.BitstringEncoding α] :
    IsPolyTime fun _ : Word => bitEncode ([] : List α) := polyConst _

private theorem polyCons {α : Type} [MetaMathlibExt.BitstringEncoding α] {a : Word → α}
    {l : Word → List α} (ha : IsPolyTime fun y => bitEncode (a y))
    (hl : IsPolyTime fun y => bitEncode (l y)) : IsPolyTime fun y => bitEncode (a y :: l y) := by
  simp only [bitEncode_cons]
  exact polyPack ha hl

private theorem polyFlatMap {α : Type} [MetaMathlibExt.BitstringEncoding α] {n : Word → ℕ}
    {f : Word → ℕ → List α} (hn : PolyCount n)
    (hf : IsPolyTime fun s => bitEncode (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun y => bitEncode ((List.range (n y)).flatMap (f y)) := by
  have h := polyFlatMapRange (f := fun y i => bitEncode (f y i)) hn hf
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc] at h ⊢
  exact h

private theorem polyMap {α : Type} [MetaMathlibExt.BitstringEncoding α] {n : Word → ℕ}
    {f : Word → ℕ → α} (hn : PolyCount n)
    (hf : IsPolyTime fun s => bitEncode (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun y => bitEncode ((List.range (n y)).map (f y)) := by
  simp only [List.map_eq_flatMap]
  exact polyFlatMap hn (polyCons hf polyNil)

private theorem polyReplicate {α : Type} [MetaMathlibExt.BitstringEncoding α] {n : Word → ℕ}
    {a : Word → α} (hn : PolyCount n) (ha : IsPolyTime fun y => bitEncode (a y)) :
    IsPolyTime fun y => bitEncode (List.replicate (n y) (a y)) := by
  simpa using polyMap (f := fun y _ => a y) hn (polyAfterFrame.comp ha)

/-! ### The reduction is polynomial-time -/

private theorem polySquare {a : Word → ℕ} (ha : PolyCount a) :
    PolyCount fun y => (a y + 1) * (a y + 1) :=
  (ha.add (.const 1)).mul (ha.add (.const 1))

private theorem polyArcs {n k : Word → ℕ} {bad : Word → ℕ → ℕ → Bool} (hn : PolyCount n)
    (hk : PolyCount k) (hbad : IsPolyTime fun s => bad (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length) :
    IsPolyTime fun y => bitEncode (arcs (n y) (k y) (bad y)) := by
  have arc {a b : Word → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
      IsPolyTime fun y => bitEncode (a y, b y) := polyPack ha.binary hb.binary
  -- A loop body reads its index from the first frame and the outer context after it.
  have ctx {a : Word → ℕ} (ha : PolyCount a) : PolyCount fun s => a (afterFrame s) :=
    polyAfterFrame.comp ha
  have idx : PolyCount fun s => (firstFrame s).length := .length polyFirstFrame
  have hs := (polySquare hn).add (polySquare hk)
  have hg : PolyCount fun y => gate (n y) (k y) := hs.add ((PolyCount.const 2).mul hn)
  have hl : PolyCount fun y => late (n y) (k y) := (hg.add (.const 1)).add (polySquare hn)
  have hp : PolyCount fun s => pairJob (n (afterFrame (afterFrame s)))
      (k (afterFrame (afterFrame s))) (firstFrame (afterFrame s)).length (firstFrame s).length :=
    ((ctx (ctx hg)).add (.const 1)).add
      (((ctx idx).mul ((ctx (ctx hn)).add (.const 1))).add idx)
  simp only [arcs, PolyTime.bitEncode_append]
  refine polyAppend (polyFlatMap (hn.add (.const 1)) (polyFlatMap (ctx (hn.add (.const 1)))
    (polyCons (arc (ctx idx) hp) (polyCons (arc idx hp) ?_)))) (polyAppend
      (polyMap (hs.add hn) (arc ((ctx hn).add idx) (ctx hg)))
      (polyMap ((((PolyCount.const 2).mul (polySquare hk)).add hn).add hk)
        (arc (ctx hg) ((ctx hl).add idx))))
  simp only [apply_ite bitEncode]
  exact polyIte hbad (polyCons (arc (ctx (ctx hg)) hp) polyNil) polyNil

private theorem polyToInst : IsPolyTime fun y => bitEncode (toInst y) := by
  have hy : PolyCount fun y => y.length := .length ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hf : IsPolyTime fields := isPolyTime_flipKG.comp isPolyTime_cliqueToDensest
  have hn : PolyCount verts := polyCut hy (hf.comp polyFirstFrame)
  have hk : PolyCount size :=
    polyCut hy (hf.comp (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))
  have hbad : IsPolyTime fun s => apart (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length :=
    polyAnyF polyPairEqRaw
      (polyPack (PolyCount.length (polyAfterFrame.comp polyFirstFrame)).binary
        (PolyCount.length polyFirstFrame).binary)
      (polyAfterFrame.comp (polyAfterFrame.comp (hf.comp (polyAfterFrame.comp polyFirstFrame))))
  have hm : PolyCount fun y => mach (verts y) (size y) :=
    (((polySquare hn).add (polySquare hk)).add hn).add hk
  have hN : PolyCount fun y => 3 * mach (verts y) (size y) := (PolyCount.const 3).mul hm
  exact polyPack hm.binary (polyPack
    (polyMap hm (polyCons (PolyCount.length polyFirstFrame).binary polyNil))
    (polyPack (polyReplicate hN (polyReplicate hm (polyConst _)))
      (polyPack (polyArcs hn hk hbad) hN.binary)))

/-- **SAT reduces to `OMPT|prec; p_ij = 1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker (2004), Chapter 11; Timkovsky (2003); Brucker and
Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopPrecedenceMakespanDec := by
  refine ⟨(fun y => bitEncode (toInst y)) ∘ reduceClique, isPolyTime_reduceClique.comp polyToInst,
    fun x => ?_⟩
  have main {k n : ℕ} {b : Word} (hb : b.length = (pairs n).length) :
      cliqueDec (encodeKG k n b) = multiprocessorTaskOpenShopPrecedenceMakespanDec
        (bitEncode (toInst (encodeKG k n b))) := by
    rw [toInst_encodeKG hb, Bool.eq_iff_iff, dec_inst, exists_good_iff hb, cliqueDec,
      kgDec_encodeKG_eq_true, and_iff_right hb]
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases decodeCNF x with
  | none => exact main rfl
  | some φ => exact main (List.length_map _)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan
