/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks is
# NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE
WEIGHTED TARDINESS (comment: if precedence constraints are added, the problem is NP-complete
even with equal lengths and equal weights, credited to Lenstra and Rinnooy Kan 1978);
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence
constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22
(`1|prec, pⱼ = 1|∑ Tⱼ`).
-/
module

public import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks is
# NP-complete

INSTANCE: a set `T` of tasks, a partial order `<` on `T`, for each task `t ∈ T` a length
`l(t) = 1`, a weight `w(t) = 1` and a deadline `d(t) ∈ ℤ⁺`, and a positive integer `K`.
QUESTION: is there a one-processor schedule `σ` for `T` that obeys the precedence constraints
(`t < t'` implies `σ(t) + l(t) ≤ σ(t')`) such that the sum, taken over all `t ∈ T` satisfying
`σ(t) + l(t) > d(t)`, of `(σ(t) + l(t) - d(t)) · w(t)` is `K` or less?

This is SEQUENCING TO MINIMIZE WEIGHTED TARDINESS ([SS5]) with precedence constraints added and
all lengths and weights equal to `1` (`1|prec, pⱼ = 1|∑ Tⱼ`, the case Lenstra and Rinnooy Kan
prove). The [SS5] instance (tasks as `(l(t), w(t), d(t))` triples and the bound `K`), its
well-formedness, the task accessors and the one-processor schedule predicate are reused from
`SequencingToMinimizeWeightedTardinessDefs`. The partial order is given by the list of its
pairs `(t, t')` with `t < t'`, required to be a strict order (Mathlib's `IsStrictOrder`:
irreflexive and transitive). Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessPrecedenceUnitTaskTardinessMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

open Finset

variable {L M k l : ℕ}

/-! ### Counting tardy tasks -/

-- The tasks are `L` vertices, `m` edges and `M` fillers.
private abbrev Job (L m M : ℕ) := Fin L ⊕ (Fin m ⊕ Fin M)

section Count

-- The endpoints of the edge `e` are `f e` and `g e`.
variable {m : ℕ} {f g : Fin m → Fin L}

-- The latest starting time of an edge or a filler that is not tardy.
private def due (k l : ℕ) : Fin m ⊕ Fin M → ℕ := Sum.elim (fun _ => k + l) (fun r => k + l + r)

-- The total tardiness of the edges and the fillers. The vertices are due too late to matter.
private def cost (k l : ℕ) (σ : Job L m M → ℕ) : ℕ := ∑ j, (σ (.inr j) - due k l j)

-- If no `k` vertices contain `l` edges, then at each of the times `k + l + 1, …, k + l + M` at
-- least `m + 1 - l` tasks are overdue.
private theorem cost_ge {σ : Job L m M → ℕ} (hσ : Function.Injective σ)
    (hp : ∀ e, σ (.inl (f e)) < σ (.inr (.inl e)) ∧ σ (.inl (g e)) < σ (.inr (.inl e)))
    (h : ∀ A : Finset (Fin L), #A ≤ k → #{e | f e ∈ A ∧ g e ∈ A} < l) :
    M * (m + 1 - l) ≤ cost k l σ := by
  have late (r : Fin M) : m + 1 - l ≤
      #{j | due k l j ≤ k + l + r ∧ k + l + r < σ (.inr j)} := by
    let s := k + l + r.val
    let A : Finset (Fin L) := {v | σ (.inl v) ≤ s}
    let W : Finset (Fin m ⊕ Fin M) := univ.disjSum (Iic r)
    have hall : #A + #{j ∈ W | σ (.inr j) ≤ s} ≤ s + 1 := by
      rw [← card_disjSum, ← card_map ⟨σ, hσ⟩, ← card_range (s + 1)]
      refine card_le_card fun t ht => ?_
      obtain ⟨j, hj, rfl⟩ := mem_map.mp ht
      cases j <;> simp_all [A]
    have hfew : #{j ∈ W | σ (.inr j) ≤ s} ≤ l + r := by
      by_cases hA : #A ≤ k
      · have hsub : {j ∈ W | σ (.inr j) ≤ s} ⊆
            ({e | f e ∈ A ∧ g e ∈ A} : Finset (Fin m)).disjSum (Iic r) := by
          rintro (e | i) hj
          · have := hp e
            simp [A, W] at hj ⊢
            omega
          · simp_all [W]
        have hcard := card_le_card hsub
        rw [card_disjSum, Fin.card_Iic] at hcard
        have := h A hA
        omega
      · omega
    have hsplit := card_filter_add_card_filter_not (s := W) (fun j => σ (.inr j) ≤ s)
    have hW : #W = m + (r + 1) := by
      rw [card_disjSum, card_univ, Fintype.card_fin, Fin.card_Iic]
    have hlate : ({j ∈ W | ¬ σ (.inr j) ≤ s} : Finset _) =
        ({j | due k l j ≤ s ∧ s < σ (.inr j)} : Finset _) := by
      ext (e | i) <;> rw [mem_filter, mem_filter] <;> simp [W, due, s]
    rw [← hlate]
    omega
  calc M * (m + 1 - l)
      ≤ ∑ r : Fin M, #{j | due k l j ≤ k + l + r ∧ k + l + r < σ (.inr j)} := by
        simpa using card_nsmul_le_sum univ _ _ fun r _ => late r
    _ = ∑ j, #{r : Fin M | due k l j ≤ k + l + r ∧ k + l + r < σ (.inr j)} := by
        simp_rw [card_filter]; exact sum_comm
    _ ≤ cost k l σ := sum_le_sum fun j _ => by
        rw [← Nat.card_Ico]
        exact card_le_card_of_injOn (fun r => k + l + r) (fun r hr => by simpa using hr)
          (fun a _ b _ hab => Fin.ext (by simpa using hab))

-- Number the members of `S` from `a` on, and send the other points `v` to `b + v`.
private theorem exists_slots {n a b : ℕ} (S : Finset (Fin n)) (h : a + #S ≤ b) :
    ∃ p : Fin n → ℕ, Function.Injective p ∧
      ∀ v, v ∈ S ∧ a ≤ p v ∧ p v < a + #S ∨ v ∉ S ∧ p v = b + v := by
  let p (v : Fin n) : ℕ := if hv : v ∈ S then a + S.equivFin ⟨v, hv⟩ else b + v
  have h₁ (v) (hv : v ∈ S) : p v = a + S.equivFin ⟨v, hv⟩ := dite_eq_left hv
  have h₂ (v) (hv : v ∉ S) : p v = b + v := dite_eq_right hv
  refine ⟨p, fun v w hvw => ?_, fun v => ?_⟩
  · by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp only [h₁, h₂, hv, hw, not_false_iff] at hvw
    · exact congrArg Subtype.val (S.equivFin.injective (Fin.ext (Nat.add_left_cancel hvw)))
    all_goals omega
  · by_cases hv : v ∈ S
    · exact .inl ⟨hv, by rw [h₁ v hv]; omega⟩
    · exact .inr ⟨hv, h₂ v hv⟩

-- Schedule `S`, the edges `T` inside it and the fillers without a gap, then everything else.
private theorem exists_cost_le {S : Finset (Fin L)} {T : Finset (Fin m)} (hS : #S = k)
    (hT : #T = l) (h : ∀ e ∈ T, f e ∈ S ∧ g e ∈ S) :
    ∃ σ : Job L m M → ℕ, Function.Injective σ ∧
      (∀ e, σ (.inl (f e)) < σ (.inr (.inl e)) ∧ σ (.inl (g e)) < σ (.inr (.inl e))) ∧
      (∀ v, σ (.inl v) < k + l + M + L) ∧ cost k l σ ≤ (m - l) * (M + L + m) := by
  obtain ⟨p, hp, hp'⟩ := exists_slots (a := 0) (b := k + l + M) S (by omega)
  obtain ⟨q, hq, hq'⟩ := exists_slots (a := k) (b := k + l + M + L) T (by omega)
  refine ⟨Sum.elim p (Sum.elim q fun r => k + l + r), ?_, fun e => ?_, fun v => ?_, ?_⟩
  · refine hp.sumElim (hq.sumElim (fun a b hab => Fin.ext (by simpa using hab)) fun e r => ?_) ?_
    · have := hq' e
      omega
    · rintro v (e | r) <;> have := hp' v
      · have := hq' e
        simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inr]
        omega
  · have h₁ := hp' (f e)
    have h₂ := hp' (g e)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rcases hq' e with ⟨he, h₃⟩ | ⟨-, h₃⟩
    · simp only [h e he, true_and, not_true, false_and, or_false] at h₁ h₂
      omega
    · omega
  · have := hp' v
    simp only [Sum.elim_inl]
    omega
  · have hc : #Tᶜ = m - l := by rw [card_compl, Fintype.card_fin, hT]
    rw [cost, Fintype.sum_sum_type, ← hc]
    simp only [due, Sum.elim_inl, Sum.elim_inr, Nat.sub_self, sum_const_zero, add_zero]
    rw [← sum_subset (subset_univ Tᶜ) fun e _ he => ?_]
    · refine sum_le_card_nsmul _ _ _ fun e he => ?_
      have := (hq' e).resolve_left fun h => mem_compl.mp he h.1
      omega
    · have := (hq' e).resolve_right fun h => he (mem_compl.mpr h.1)
      omega

end Count

/-! ### The instance -/

open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)
open DensestKSubgraph (DensestKSubgraphInstance DensestKSubgraphFeasible)

-- The tasks for a graph with `n ≤ L` vertices and edge list `es`, in which `k` vertices should
-- contain `l` edges: `L` vertices, the edges, each after its two endpoints, and `M` fillers.
-- If there are fewer than `k` vertices or fewer than `l` edges, then the bound is `0`, which is
-- not allowed.
private def target (L M : ℕ) : DensestKSubgraphInstance → PrecedenceUnitTaskTardinessInstance
  | (n, es, k, l) =>
    ((List.replicate L (1, 1, k + l + M + L) ++ (List.replicate es.length (1, 1, k + l + 1) ++
        (List.range M).map fun r => (1, 1, k + l + r + 1)),
      if k ≤ n then (es.length + 1 - l) * M - 1 else 0),
      es.zipIdx.flatMap fun p => [(p.1.1, L + p.2), (p.1.2, L + p.2)])

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem length_target : (target L M (n, es, k, l)).1.1.length = L + (es.length + M) := by
  simp [target]

private theorem unit_target : ∀ t ∈ (target L M (n, es, k, l)).1.1, t.1 = 1 ∧ t.2.1 = 1 := by
  simp only [target, List.mem_append, List.mem_replicate, List.mem_map]
  rintro t (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨r, -, rfl⟩) <;> exact ⟨rfl, rfl⟩

private def job : Job L es.length M ≃ Task (target L M (n, es, k, l)).1 :=
  (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr length_target.symm)

private theorem val_job (x : Job L es.length M) :
    (job x : Task (target L M (n, es, k, l)).1).val =
      Sum.elim (fun v => v.val) (Sum.elim (fun e => L + e.val) fun r => L + (es.length + r.val))
        x := by
  rcases x with v | e | r <;> rfl

private theorem deadline_job (x : Job L es.length M) :
    deadline (target L M (n, es, k, l)).1 (job x) =
      Sum.elim (fun _ => k + l + M + L) (fun j => due k l j + 1) x := by
  simp only [deadline, List.get_eq_getElem, val_job]
  rcases x with v | e | r <;> simp [target, due]

section Ends

variable {f g : Fin es.length → Fin L} (hf : ∀ e, (f e).val = es[e].1)
  (hg : ∀ e, (g e).val = es[e].2)
include hf hg

private theorem prec_iff {x y : Task (target L M (n, es, k, l)).1} :
    Prec (target L M (n, es, k, l)) x y ↔
      ∃ e, (x = job (.inl (f e)) ∨ x = job (.inl (g e))) ∧ y = job (.inr (.inl e)) := by
  simp only [Fin.ext_iff, val_job, Sum.elim_inl, Sum.elim_inr, hf, hg]
  simp only [Prec, target, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, ← or_and_right]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hp
    exact ⟨⟨p.2, hi⟩, he ▸ h⟩
  · rintro ⟨e, h⟩
    exact ⟨(es[e], e), List.getElem?_eq_getElem e.isLt, h⟩

private theorem wellFormed_iff :
    WellFormed (target L M (n, es, k, l)) ↔ 0 < (target L M (n, es, k, l)).1.2 := by
  have hpos (t) (ht : t ∈ (target L M (n, es, k, l)).1.1) : 0 < t.2.2 := by
    simp only [target, List.mem_append, List.mem_replicate, List.mem_map] at ht
    rcases ht with ⟨h, rfl⟩ | ⟨-, rfl⟩ | ⟨r, -, rfl⟩ <;> dsimp only <;> omega
  have hno {x y z : Task (target L M (n, es, k, l)).1} (h : Prec _ x y) (h' : Prec _ y z) :
      False := by
    obtain ⟨e, -, rfl⟩ := (prec_iff hf hg).mp h
    obtain ⟨e', he | he, -⟩ := (prec_iff hf hg).mp h' <;> cases job.injective he
  refine ⟨fun h => h.1.2, fun h => ⟨⟨fun t ht => ?_, h⟩, unit_target, fun p hp => ?_,
    { irrefl := fun x h => hno h h, trans := fun x y z h h' => (hno h h').elim }⟩⟩
  · obtain ⟨h₁, h₂⟩ := unit_target t ht
    exact ⟨h₁ ▸ Nat.one_pos, h₂ ▸ Nat.one_pos, hpos t ht⟩
  · simp only [target, List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hq
    have h₁ := he ▸ hf ⟨_, hi⟩
    have h₂ := he ▸ hg ⟨_, hi⟩
    rw [length_target]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> omega

private theorem feasible_iff :
    PrecedenceUnitTaskTardinessFeasible (target L M (n, es, k, l)) ↔
      ∃ σ : Job L es.length M → ℕ, Function.Injective σ ∧
        (∀ e, σ (.inl (f e)) < σ (.inr (.inl e)) ∧ σ (.inl (g e)) < σ (.inr (.inl e))) ∧
        ∑ v, (σ (.inl v) + 1 - (k + l + M + L)) + cost k l σ ≤
          (target L M (n, es, k, l)).1.2 := by
  have hlen (t) : taskLength (target L M (n, es, k, l)).1 t = 1 :=
    (unit_target _ (List.get_mem _ _)).1
  have hwt (t) : weight (target L M (n, es, k, l)).1 t = 1 :=
    (unit_target _ (List.get_mem _ _)).2
  have hsum (σ : Task (target L M (n, es, k, l)).1 → ℕ) :
      ∑ t with deadline (target L M (n, es, k, l)).1 t < σ t + taskLength _ t,
          (σ t + taskLength _ t - deadline _ t) * weight _ t =
        ∑ v, (σ (job (.inl v)) + 1 - (k + l + M + L)) + cost k l (σ ∘ job) := by
    rw [sum_filter_of_ne fun t _ h => ?_, ← job.sum_comp, Fintype.sum_sum_type]
    · simp [hlen, hwt, deadline_job, cost]
    · by_contra h'
      exact h (by rw [Nat.sub_eq_zero_of_le (not_lt.mp h'), zero_mul])
  have hlt (a b : ℕ) (t) : a + taskLength (target L M (n, es, k, l)).1 t ≤ b ↔ a < b := by
    rw [hlen]
    exact Nat.succ_le_iff
  constructor
  · rintro ⟨σ, ⟨hσ, -⟩, hp, hK⟩
    exact ⟨σ ∘ job, hσ.comp job.injective,
      fun e => ⟨(hlt _ _ _).mp (hp _ _ ((prec_iff hf hg).mpr ⟨e, .inl rfl, rfl⟩)),
        (hlt _ _ _).mp (hp _ _ ((prec_iff hf hg).mpr ⟨e, .inr rfl, rfl⟩))⟩, hsum σ ▸ hK⟩
  · rintro ⟨σ, hσ, hp, hK⟩
    refine ⟨σ ∘ job.symm, ⟨hσ.comp job.symm.injective, fun t t' h => (hlt _ _ _).mpr h⟩,
      fun x y h => (hlt _ _ _).mpr ?_, ?_⟩
    · obtain ⟨e, rfl | rfl, rfl⟩ := (prec_iff hf hg).mp h
      · simpa using (hp e).1
      · simpa using (hp e).2
    · rw [hsum]
      simpa [Function.comp_def] using hK

end Ends

private theorem card_index (p : ℕ × ℕ → Prop) [DecidablePred p] :
    #{e : Fin es.length | p es[e]} = (es.filter p).length := by
  simpa [List.countP_eq_length_filter] using (List.countP_ofFn es.get (p ·)).symm

private theorem target_correct (hn : n ≤ L)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hM : es.length * (L + es.length) + 2 ≤ M) :
    DensestKSubgraphFeasible (n, es, k, l) ↔
      WellFormed (target L M (n, es, k, l)) ∧
        PrecedenceUnitTaskTardinessFeasible (target L M (n, es, k, l)) := by
  let f (e : Fin es.length) : Fin L := ⟨es[e].1, (he _ (es.getElem_mem _)).1.trans_le hn⟩
  let g (e : Fin es.length) : Fin L := ⟨es[e].2, (he _ (es.getElem_mem _)).2.trans_le hn⟩
  rw [wellFormed_iff (f := f) (g := g) (fun _ => rfl) fun _ => rfl,
    feasible_iff (f := f) (g := g) (fun _ => rfl) fun _ => rfl]
  constructor
  · rintro ⟨S, hS, hSk, E, hE, hEl, hES⟩
    dsimp only at hS hSk hE hEl
    have hkn : k ≤ n := by
      simpa [hSk] using card_le_card fun v hv => mem_range.mpr (hS v hv)
    have hS' (v) (hv : v ∈ S) : v < L := (hS v hv).trans_le hn
    have hl : l ≤ #{e : Fin es.length | es[e].1 ∈ S ∧ es[e].2 ∈ S} := by
      rw [card_index fun e => e.1 ∈ S ∧ e.2 ∈ S]
      refine hEl.trans ?_
      rw [← List.filter_eq_self.mpr fun e h => decide_eq_true (hES e h)]
      exact (hE.filter _).length_le
    obtain ⟨T, hT, hTl⟩ := exists_subset_card_eq hl
    obtain ⟨σ, hσ, hp, hv, hc⟩ := exists_cost_le (M := M) (f := f) (g := g)
      ((card_attachFin S hS').trans hSk) hTl
      fun e h => by simpa [f, g] using (mem_filter.mp (hT h)).2
    have h₁ : (es.length + 1 - l) * M = (es.length - l) * M + M := by
      rw [Nat.sub_add_comm (hEl.trans hE.length_le), Nat.succ_mul]
    have h₂ : (es.length - l) * (L + es.length) ≤ es.length * (L + es.length) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [Nat.add_assoc, Nat.mul_add] at hc
    simp only [target, hkn, ↓reduceIte]
    refine ⟨by omega, σ, hσ, hp, ?_⟩
    rw [sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hv v)]
    omega
  · rintro ⟨hK, σ, hσ, hp, hc⟩
    have hkn : k ≤ n := by
      by_contra h
      simp [target, h] at hK
    simp only [target, hkn, ↓reduceIte] at hK hc
    by_contra hno
    have := cost_ge (l := l) (k := k) hσ hp fun A hA => ?_
    · rw [Nat.mul_comm] at this
      omega
    · by_contra h
      obtain ⟨S, hAS, hSn, hSk⟩ := exists_subsuperset_card_eq (n := k)
        (filter_subset (· ∈ A.map Fin.valEmbedding) (range n))
        ((card_le_card fun v hv => (mem_filter.mp hv).2).trans ((card_map _).trans_le hA))
        (by simpa using hkn)
      refine hno ⟨S, fun v hv => mem_range.mp (hSn hv), hSk,
        es.filter fun e => e.1 ∈ S ∧ e.2 ∈ S, List.filter_sublist, ?_,
        fun e h => by simpa using (List.mem_filter.mp h).2⟩
      dsimp only
      rw [← card_index fun e => e.1 ∈ S ∧ e.2 ∈ S]
      refine (not_lt.mp h).trans (card_le_card fun e hm => ?_)
      have hin (v : Fin L) (hv : v ∈ A) (hvn : v.val < n) : v.val ∈ S :=
        hAS (mem_filter.mpr ⟨mem_range.mpr hvn, mem_map_of_mem _ hv⟩)
      obtain ⟨-, h₁, h₂⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_univ _, hin _ h₁ (he _ (es.getElem_mem _)).1,
        hin _ h₂ (he _ (es.getElem_mem _)).2⟩

/-! ### Polynomial time -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

-- Its length `2|x|²` is the number of fillers.
private def pad (x : List Bool) : List Bool := x.flatMap fun _ => x ++ x

private theorem polyTarget : PolyRaw fun a : List Bool × DensestKSubgraphInstance =>
    target a.1.length (pad a.1).length a.2 := by
  have h : PolyRaw fun a : List Bool × DensestKSubgraphInstance =>
      (((a.1.map fun _ => (1, 1, a.2.2.2.1 + a.2.2.2.2 + (pad a.1).length + a.1.length)) ++
          ((a.2.2.1.map fun _ => (1, 1, a.2.2.2.1 + a.2.2.2.2 + 1)) ++
            (List.range (pad a.1).length).map fun r => (1, 1, a.2.2.2.1 + a.2.2.2.2 + r + 1)),
        if a.2.2.2.1 < a.2.1 + 1 then
          (a.2.2.1.length + 1 - a.2.2.2.2) * (pad a.1).length - 1 else 0),
        a.2.2.1.zipIdx.flatMap fun p =>
          [(p.1.1, a.1.length + p.2), (p.1.2, a.1.length + p.2)]) := by
    unfold pad
    fun_prop
  exact h.congr fun a => by simp [target, List.map_const']

-- The graph of a CLIQUE instance `x` has at most `|x|` vertices and at most `|x| - 2` edges.
private theorem cliqueToDensest_cases (x : List Bool) : cliqueToDensest x = [] ∨
    ∃ i, cliqueToDensest x = bitEncode i ∧ DensestKSubgraph.WellFormed i ∧ i.1 ≤ x.length ∧
      i.2.1.length + 2 ≤ x.length := by
  cases hx : Karp.decodeKG x with
  | none => exact .inl (by rw [cliqueToDensest, hx])
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    by_cases hb : bits.length = (Karp.pairs n).length
    · have hm := (edges_sublist n bits).length_le
      have hl : x.length = k + (n + (bits.length + 1) + 1) := by
        rw [Karp.decodeKG_eq_some_iff.mp hx]
        simp [Karp.encodeKG]
      refine .inr ⟨(n, edgesOfBits n bits, k, k.choose 2), by simp [cliqueToDensest, hx, hb],
        wellFormed_edges n k bits, ?_, ?_⟩ <;> dsimp only <;> omega
    · exact .inl (by simp [cliqueToDensest, hx, hb])

/-- **SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and
unit tasks.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS5]; Lenstra and Rinnooy Kan
(1978). -/
public theorem satDec_polyManyOneRed_precedenceUnitTaskTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceUnitTaskTardinessDec := by
  obtain ⟨F, hF, hFe⟩ := polyTarget
  refine Karp.satDec_polyManyOneRed_cliqueDec.trans ⟨fun x =>
    if (cliqueToDensest x).isEmpty then [] else F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
      ((polyPack polyEncode isPolyTime_cliqueToDensest).comp hF), fun x => ?_⟩
  rw [cliqueDec_eq_densestKSubgraphDec]
  dsimp only
  rcases cliqueToDensest_cases x with h | ⟨⟨n, es, k, l⟩, h, hw, hn, hm⟩
  · rw [h]
    rfl
  have hne : (bitEncode (n, es, k, l)).isEmpty = false := by
    change (delimit (bitEncode n) ++ bitEncode (es, k, l)).isEmpty = false
    cases bitEncode n <;> rfl
  rw [h, hne, ite_eq_right Bool.false_ne_true,
    show delimit (bitEncode x) ++ bitEncode (n, es, k, l) = bitEncode (x, (n, es, k, l)) from rfl,
    hFe]
  simp only [DensestKSubgraph.densestKSubgraphDec, precedenceUnitTaskTardinessDec,
    bitDecode_bitEncode, decide_eq_decide, and_iff_right hw]
  refine target_correct hn (fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩) ?_
  dsimp only at hm
  have h₁ := Nat.mul_le_mul_left es.length
    (show x.length + es.length ≤ x.length + x.length by omega)
  have h₂ := Nat.mul_le_mul_right (x.length + x.length) (show es.length + 1 ≤ x.length by omega)
  rw [Nat.succ_mul] at h₂
  simp only [pad, List.length_flatMap, List.length_append, List.map_const', List.sum_replicate,
    smul_eq_mul]
  omega

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness
