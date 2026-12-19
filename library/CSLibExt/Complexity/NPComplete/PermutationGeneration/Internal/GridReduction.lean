/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PermutationGenerationDefs
import Mathlib.Logic.Equiv.Fintype

/-!
# Internal 3-COLOR grid DAG reduction for PERMUTATION GENERATION

This internal module implements the mathematical reduction from loopless 3-COLOR instances to
PERMUTATION GENERATION, also called the word problem for products of symmetric groups (WPPSG):

- **Abstract subdivided-DAG reduction** (`gjmpPerm`, `gjmpSubsets`, `gjmpInst`,
  `gjmpInst_wellFormed`, `gjmp_sound`, `gjmp_complete`): follows M. R. Garey, D. S. Johnson,
  G. L. Miller, and C. H. Papadimitriou, "The complexity of coloring circular arcs and chords",
  SIAM J. Algebraic Discrete Methods 1 (1980), 216-227, doi:10.1137/0601025, Section 3, Theorem 2,
  pp. 222-224 (published SIAM version, author copy on Gary L. Miller's CMU page). Given a
  topologically ordered subdivided directed acyclic graph with `K` source-sink pairs, the
  construction assigns one subset `{x} ∪ preds x` to each non-source vertex `x` in topological
  order, appends a cleanup subset over all non-sinks, and sets the target permutation to shift
  sources `i < K` to sinks `bSink + i` and non-sources `i ≥ K` to `i - K`.
- **3-COLOR grid DAG construction** (`colPreds`, `colInst`, `colInst_wellFormed`,
  `colInst_feasible_iff`): derived here. Garey, Johnson, Miller, and Papadimitriou (1980),
  Section 3, Theorem 2, pp. 222-224 reduce from directed disjoint connecting paths; here we instead
  construct a subdivided grid DAG directly from any loopless 3-COLOR instance `(n, es)` with
  `0 < n` and `0 < es.length` and prove equivalence with proper 3-colorability.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal

/-! ### Part 1: Abstract GJMP Theorem 2 (subdivided DAG to WPPSG) -/

def gjmpPerm (K bSink : ℕ) : List ℕ :=
  List.range' bSink K ++ List.range bSink

def gjmpSubsets (K bSink : ℕ) (preds : ℕ → List ℕ) : List (List ℕ) :=
  (List.range' K bSink).map (fun x => x :: preds x) ++ [List.range bSink]

def gjmpInst (K bSink : ℕ) (preds : ℕ → List ℕ) : PermutationGenerationInstance :=
  (gjmpPerm K bSink, gjmpSubsets K bSink preds)

private theorem gjmpPerm_length (K bSink : ℕ) :
    (gjmpPerm K bSink).length = bSink + K := by
  simp [gjmpPerm, Nat.add_comm]

private theorem gjmpPerm_getD {K bSink i : ℕ} (hi : i < bSink + K) :
    (gjmpPerm K bSink).getD i 0 = if i < K then bSink + i else i - K := by
  unfold gjmpPerm
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : i < K
  · simp [h]
  · have h' : i - K < bSink := by omega
    simp [h, h']

private theorem gjmpInst_wellFormed {K bSink : ℕ} {preds : ℕ → List ℕ}
    (hK : 0 < K) (h_lt : ∀ x, K ≤ x → x < bSink + K → ∀ y ∈ preds x, y < x) :
    WellFormed (gjmpInst K bSink preds) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gjmpInst, gjmpPerm_length]; omega
  · change (List.range' bSink K ++ List.range bSink).Perm (List.range (gjmpPerm K bSink).length)
    rw [gjmpPerm_length, List.range_add, List.range'_eq_map_range]
    exact List.perm_append_comm
  · simp [gjmpInst, gjmpSubsets]
  · intro s hs x hx
    rw [gjmpInst, gjmpPerm_length]
    simp only [gjmpInst, gjmpSubsets, List.mem_append, List.mem_map, List.mem_range'_1,
      List.mem_singleton] at hs
    rcases hs with ⟨v, ⟨hv1, hv2⟩, rfl⟩ | rfl
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := h_lt v hv1 (by omega) x hx
        omega
    · simp only [List.mem_range] at hx
      omega

private def applySteps {q m : ℕ} (τ : Fin m → Equiv.Perm (Fin q)) (t : ℕ) (x : Fin q) : Fin q :=
  ((List.ofFn τ).take t).foldl (fun y s => s y) x

private theorem applySteps_zero {q m : ℕ} (τ : Fin m → Equiv.Perm (Fin q)) (x : Fin q) :
    applySteps τ 0 x = x := rfl

private theorem applySteps_succ {q m : ℕ} (τ : Fin m → Equiv.Perm (Fin q))
    {t : ℕ} (ht : t < m) (x : Fin q) :
    applySteps τ (t + 1) x = τ ⟨t, ht⟩ (applySteps τ t x) := by
  unfold applySteps
  have htake : (List.ofFn τ).take (t + 1) = (List.ofFn τ).take t ++ [τ ⟨t, ht⟩] := by
    rw [List.take_add_one, List.getElem?_ofFn]
    simp [ht]
  rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem applySteps_full {q m : ℕ} (τ : Fin m → Equiv.Perm (Fin q)) (x : Fin q) :
    applySteps τ m x = (List.ofFn τ).foldl (fun y s => s y) x := by
  rw [applySteps, List.take_of_length_le (by simp)]

private theorem applySteps_inj {q m : ℕ} (τ : Fin m → Equiv.Perm (Fin q)) (t : ℕ) :
    Function.Injective (applySteps τ t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    by_cases ht : t < m
    · intro a b hab
      rw [applySteps_succ τ ht, applySteps_succ τ ht] at hab
      exact ih ((τ ⟨t, ht⟩).injective hab)
    · have htake : (List.ofFn τ).take (t + 1) = (List.ofFn τ).take t := by
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      intro a b hab
      simp only [applySteps, htake] at hab
      exact ih hab

private theorem gjmp_sound {K bSink : ℕ} {preds : ℕ → List ℕ}
    (h_lt : ∀ x, K ≤ x → x < bSink + K → ∀ y ∈ preds x, y < x)
    (h_ns : ∀ x, K ≤ x → x < bSink + K → ∀ y ∈ preds x, y < bSink)
    (h_uniq : ∀ x, K ≤ x → x < bSink + K →
      ∀ y₁ ∈ preds x, ∀ y₂ ∈ preds x, y₁ ≠ y₂ →
      ∀ x', x < x' → x' < bSink + K → y₂ ∉ preds x')
    (hfeas : PermutationGenerationFeasible (gjmpInst K bSink preds)) :
    ∃ pos : Fin (bSink + K) → ℕ → Fin (bSink + K),
      (∀ i, pos i 0 = i) ∧
      (∀ i : Fin (bSink + K), i.val < K → (pos i bSink).val = bSink + i.val) ∧
      (∀ i : Fin (bSink + K), i.val < K → ∀ t < bSink,
        pos i (t + 1) = pos i t ∨
          ((pos i t).val ∈ preds (K + t) ∧ (pos i (t + 1)).val = K + t)) ∧
      (∀ i j : Fin (bSink + K), i.val < K → j.val < K → i ≠ j →
        ∀ t₁ ≤ bSink, ∀ t₂ ≤ bSink, pos i t₁ ≠ pos j t₂) := by
  obtain ⟨τ0, hfix0, hres0⟩ := hfeas
  have hlen1 : (gjmpInst K bSink preds).1.length = bSink + K := gjmpPerm_length K bSink
  have hlen2 : (gjmpInst K bSink preds).2.length = bSink + 1 := by
    simp [gjmpInst, gjmpSubsets]
  let e1 : Fin (bSink + K) ≃ Fin (gjmpInst K bSink preds).1.length := finCongr hlen1.symm
  let e2 : Fin (bSink + 1) ≃ Fin (gjmpInst K bSink preds).2.length := finCongr hlen2.symm
  let τ : Fin (bSink + 1) → Equiv.Perm (Fin (bSink + K)) := fun k =>
    (e1.trans (τ0 (e2 k))).trans e1.symm
  have hfix : ∀ (k : Fin (bSink + 1)) (x : Fin (bSink + K)),
      x.val ∉ (gjmpSubsets K bSink preds).get (e2 k) → τ k x = x := by
    intro k x hx
    apply e1.injective
    simp only [τ, Equiv.trans_apply]
    exact hfix0 (e2 k) (e1 x) hx
  have hfold : ∀ (t : ℕ) (x : Fin (bSink + K)),
      (applySteps τ t x).val = (applySteps τ0 t (e1 x)).val := by
    intro t x
    induction t with
    | zero => rfl
    | succ t ih =>
      by_cases ht : t < bSink + 1
      · have ht' : t < (gjmpInst K bSink preds).2.length := hlen2 ▸ ht
        rw [applySteps_succ τ ht, applySteps_succ τ0 ht']
        have hstep : e1 (applySteps τ t x) = applySteps τ0 t (e1 x) := Fin.ext ih
        have he2 : e2 ⟨t, ht⟩ = ⟨t, ht'⟩ := Fin.ext rfl
        simp only [τ, Equiv.trans_apply, hstep, he2]
        rfl
      · have h1 : (List.ofFn τ).take (t + 1) = (List.ofFn τ).take t := by
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        have h2 : (List.ofFn τ0).take (t + 1) = (List.ofFn τ0).take t := by
          rw [List.take_of_length_le (by simp [hlen2]; omega),
            List.take_of_length_le (by simp [hlen2]; omega)]
        simp only [applySteps, h1, h2]
        exact ih
  have hres : ∀ x : Fin (bSink + K),
      (applySteps τ (bSink + 1) x).val = if x.val < K then bSink + x.val else x.val - K := by
    intro x
    rw [hfold (bSink + 1) x, show bSink + 1 = (gjmpInst K bSink preds).2.length from hlen2.symm,
      applySteps_full, hres0 (e1 x)]
    exact gjmpPerm_getD x.isLt
  have hget_lt : ∀ {t : ℕ} (ht : t < bSink),
      (gjmpSubsets K bSink preds).get (e2 ⟨t, by omega⟩) = (K + t) :: preds (K + t) := by
    intro t ht
    change (gjmpSubsets K bSink preds)[t]'(by simp [gjmpSubsets]; omega) = _
    simp [gjmpSubsets, List.getElem_append_left, ht]
  have hget_last :
      (gjmpSubsets K bSink preds).get (e2 ⟨bSink, by omega⟩) = List.range bSink := by
    change (gjmpSubsets K bSink preds)[bSink]'(by simp [gjmpSubsets]) = _
    simp [gjmpSubsets, List.getElem_append_right]
  have h_end : ∀ i : Fin (bSink + K), i.val < K →
      (applySteps τ bSink i).val = bSink + i.val := by
    intro i hi
    have h1 := hres i
    simp only [hi, ite_true] at h1
    rw [applySteps_succ τ (by omega)] at h1
    by_contra hne
    have hlt : (applySteps τ bSink i).val < bSink := by
      by_contra hge
      have hnotmem : (applySteps τ bSink i).val ∉
          (gjmpSubsets K bSink preds).get (e2 ⟨bSink, by omega⟩) := by
        rw [hget_last, List.mem_range]; omega
      rw [hfix ⟨bSink, by omega⟩ _ hnotmem] at h1
      exact hne h1
    have hfix_sink : ∀ z : Fin (bSink + K), bSink ≤ z.val → τ ⟨bSink, by omega⟩ z = z := by
      intro z hz
      apply hfix ⟨bSink, by omega⟩ z
      rw [hget_last, List.mem_range]; omega
    let tgt : Fin (bSink + K) := ⟨bSink + i.val, by omega⟩
    have hτtgt : τ ⟨bSink, by omega⟩ tgt = tgt := hfix_sink tgt (by simp [tgt])
    have heq : τ ⟨bSink, by omega⟩ (applySteps τ bSink i) = tgt := Fin.ext h1
    have hsame := (τ ⟨bSink, by omega⟩).injective (heq.trans hτtgt.symm)
    have : (applySteps τ bSink i).val = bSink + i.val := congrArg Fin.val hsame
    omega
  have h_bound : ∀ i : Fin (bSink + K), i.val < K → ∀ t ≤ bSink,
      (applySteps τ t i).val < K + t := by
    intro i hi t ht
    induction t with
    | zero => simpa [applySteps_zero] using hi
    | succ t ih =>
      have ht' : t < bSink := by omega
      have hprev := ih (by omega)
      rw [applySteps_succ τ (by omega)]
      by_cases hmem : (applySteps τ t i).val ∈ (gjmpSubsets K bSink preds).get (e2 ⟨t, by omega⟩)
      · have hmem' : (τ ⟨t, by omega⟩ (applySteps τ t i)).val ∈
            (gjmpSubsets K bSink preds).get (e2 ⟨t, by omega⟩) := by
          by_contra hnot
          have hfx := hfix ⟨t, by omega⟩ (τ ⟨t, by omega⟩ (applySteps τ t i)) hnot
          have heq := (τ ⟨t, by omega⟩).injective hfx
          exact hnot (heq.symm ▸ hmem)
        rw [hget_lt ht', List.mem_cons] at hmem'
        rcases hmem' with heq | hpr
        · omega
        · have := h_lt (K + t) (by omega) (by omega) _ hpr
          omega
      · rw [hfix ⟨t, by omega⟩ _ hmem]
        omega
  have h_step : ∀ i : Fin (bSink + K), i.val < K → ∀ t < bSink,
      applySteps τ (t + 1) i = applySteps τ t i ∨
        ((applySteps τ t i).val ∈ preds (K + t) ∧ (applySteps τ (t + 1) i).val = K + t) := by
    intro i hi t ht
    by_cases hmv : applySteps τ (t + 1) i = applySteps τ t i
    · exact Or.inl hmv
    · right
      have h_in_pre : (applySteps τ t i).val ∈ (K + t) :: preds (K + t) := by
        rw [← hget_lt ht]
        by_contra hnot
        apply hmv
        rw [applySteps_succ τ (by omega)]
        exact hfix ⟨t, by omega⟩ _ hnot
      have h_in_post : (applySteps τ (t + 1) i).val ∈ (K + t) :: preds (K + t) := by
        rw [← hget_lt ht, applySteps_succ τ (by omega)]
        by_contra hnot
        have hfx := hfix ⟨t, by omega⟩ (τ ⟨t, by omega⟩ (applySteps τ t i)) hnot
        have heq := (τ ⟨t, by omega⟩).injective hfx
        rw [← applySteps_succ τ (by omega)] at heq
        exact hmv heq
      have hb_pre := h_bound i hi t (by omega)
      have hpre : (applySteps τ t i).val ∈ preds (K + t) := by
        simp only [List.mem_cons] at h_in_pre
        rcases h_in_pre with heq | hpr
        · omega
        · exact hpr
      refine ⟨hpre, ?_⟩
      simp only [List.mem_cons] at h_in_post
      rcases h_in_post with heq | hpr
      · exact heq
      · exfalso
        have hne_val : (applySteps τ t i).val ≠ (applySteps τ (t + 1) i).val :=
          fun h => hmv (Fin.ext h.symm)
        have hstuck : ∀ s, t + 1 ≤ s → s ≤ bSink →
            applySteps τ s i = applySteps τ (t + 1) i := by
          intro s hs1 hs2
          induction s with
          | zero => omega
          | succ s ihs =>
            by_cases hseq : s = t
            · subst hseq; rfl
            · have hprev := ihs (by omega) (by omega)
              rw [applySteps_succ τ (by omega), hprev]
              apply hfix ⟨s, by omega⟩
              rw [hget_lt (by omega), List.mem_cons]
              rintro (heq | hpr')
              · have := h_lt (K + t) (by omega) (by omega) _ hpr
                omega
              · exact h_uniq (K + t) (by omega) (by omega) _ hpre _ hpr hne_val
                  (K + s) (by omega) (by omega) hpr'
        have hend := hstuck bSink (by omega) le_rfl
        have hval := congrArg Fin.val hend
        rw [h_end i hi] at hval
        have hns := h_ns (K + t) (by omega) (by omega) _ hpr
        omega
  have h_disj : ∀ i j : Fin (bSink + K), i.val < K → j.val < K → i ≠ j →
      ∀ t₁ ≤ bSink, ∀ t₂ ≤ bSink, applySteps τ t₁ i ≠ applySteps τ t₂ j := by
    have h_entry : ∀ i : Fin (bSink + K), i.val < K → ∀ t ≤ bSink,
        (K ≤ (applySteps τ t i).val →
          ∃ s < bSink, (applySteps τ t i).val = K + s ∧
            applySteps τ (s + 1) i = applySteps τ t i) ∧
        ((applySteps τ t i).val < K → applySteps τ t i = i) := by
      intro i hi t ht
      induction t with
      | zero =>
        refine ⟨fun h => by simp [applySteps_zero] at h; omega, fun _ => rfl⟩
      | succ t ih =>
        rcases h_step i hi t (by omega) with hsame | ⟨_, hnew⟩
        · rw [hsame]; exact ih (by omega)
        · refine ⟨fun _ => ⟨t, by omega, hnew, rfl⟩, fun hlt => by omega⟩
    intro i j hi hj hij t₁ ht₁ t₂ ht₂ heq
    by_cases hK : K ≤ (applySteps τ t₁ i).val
    · obtain ⟨s₁, hs₁, hv₁, hp₁⟩ := (h_entry i hi t₁ ht₁).1 hK
      obtain ⟨s₂, hs₂, hv₂, hp₂⟩ := (h_entry j hj t₂ ht₂).1 (heq ▸ hK)
      have hs : s₁ = s₂ := by
        have := congrArg Fin.val heq
        omega
      subst hs
      have hsame : applySteps τ (s₁ + 1) i = applySteps τ (s₁ + 1) j :=
        hp₁.trans (heq.trans hp₂.symm)
      exact hij (applySteps_inj τ (s₁ + 1) hsame)
    · have h1 := (h_entry i hi t₁ ht₁).2 (by omega)
      have h2 := (h_entry j hj t₂ ht₂).2 (by rw [← heq]; omega)
      exact hij (h1.symm.trans (heq.trans h2))
  exact ⟨fun i t => applySteps τ t i, fun _ => rfl, h_end, h_step, h_disj⟩

private theorem gjmp_complete {K bSink : ℕ} {preds : ℕ → List ℕ}
    (h_lt : ∀ x, K ≤ x → x < bSink + K → ∀ y ∈ preds x, y < x)
    (active : ℕ → Option ℕ)
    (h_act_mem : ∀ x, K ≤ x → x < bSink + K → ∀ y, active x = some y → y ∈ preds x)
    (h_paths : ∀ i < K, ∃ path : List ℕ,
      path.head? = some i ∧ path.getLast? = some (bSink + i) ∧
      path.Pairwise (· < ·) ∧
      (∀ z ∈ path, z = i ∨ (K ≤ z ∧ z < bSink + K)) ∧
      (∀ a b, (a, b) ∈ path.zip path.tail → K ≤ b ∧ active b = some a) ∧
      (∀ z ∈ path, ∀ x, K ≤ x → x < bSink + K → active x = some z → x ∈ path)) :
    PermutationGenerationFeasible (gjmpInst K bSink preds) := by
  classical
  have hlen1 : (gjmpInst K bSink preds).1.length = bSink + K := gjmpPerm_length K bSink
  have hlen2 : (gjmpInst K bSink preds).2.length = bSink + 1 := by
    simp [gjmpInst, gjmpSubsets]
  let q := bSink + K
  let τstep : Fin bSink → Equiv.Perm (Fin q) := fun t =>
    match h : active (K + t.val) with
    | some y =>
      have hy : y < q := by
        have := h_lt (K + t.val) (by omega) (by omega) y
          (h_act_mem (K + t.val) (by omega) (by omega) y h)
        omega
      Equiv.swap ⟨y, hy⟩ ⟨K + t.val, by omega⟩
    | none => 1
  let prefixPerm : Equiv.Perm (Fin q) :=
    (List.ofFn τstep).foldl (fun acc s => acc.trans s) 1
  have hfold_perm : ∀ (L : List (Equiv.Perm (Fin q))) (p : Equiv.Perm (Fin q)) (x : Fin q),
      (L.foldl (fun acc s => acc.trans s) p) x = L.foldl (fun y s => s y) (p x) := by
    intro L
    induction L with
    | nil => intro p x; rfl
    | cons s L ih => intro p x; exact ih (p.trans s) x
  have hprefix_apply : ∀ x : Fin q,
      prefixPerm x = (List.ofFn τstep).foldl (fun y s => s y) x := fun x =>
    hfold_perm (List.ofFn τstep) 1 x
  -- Track any source `i < K` along its path under `τstep`.
  have h_reach : ∀ i : Fin q, i.val < K → (prefixPerm i).val = bSink + i.val := by
    intro i hi
    obtain ⟨path, hhead, hlast, hpw, hbound, hconsec, huniq⟩ := h_paths i.val hi
    have hstep_at : ∀ t ≤ bSink, ∃ u ∈ path,
        u = ((List.ofFn τstep |>.take t).foldl (fun y s => s y) i).val ∧
        u < K + t ∧
        (∀ w ∈ path, w < K + t → w ≤ u) := by
      intro t ht
      induction t with
      | zero =>
        cases path with
        | nil => simp at hhead
        | cons a ps =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨i.val, by simp, rfl, hi, fun w hw hlt => ?_⟩
          rcases hbound w hw with rfl | ⟨hK, _⟩
          · exact le_rfl
          · omega
      | succ t ih =>
        obtain ⟨u, hu_mem, hu_eq, hu_lt, hu_max⟩ := ih (by omega)
        have htake : (List.ofFn τstep).take (t + 1) =
            (List.ofFn τstep).take t ++ [τstep ⟨t, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_ofFn]
          simp [show t < bSink by omega]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := ((List.ofFn τstep).take t).foldl (fun y s => s y) i
        have hcur : cur.val = u := hu_eq.symm
        by_cases hmem_kt : K + t ∈ path
        · -- `u` must be the immediate predecessor of `K + t` in `path`.
          have hidx : ∃ idx, ∃ h1 : idx + 1 < path.length,
              path[idx]'(by omega) = u ∧ path[idx + 1]'h1 = K + t := by
            obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem_kt
            have hjpos : 0 < j := by
              cases path with
              | nil => simp at hj
              | cons a ps =>
                simp only [List.head?_cons, Option.some.injEq] at hhead
                by_contra h0
                have hj0 : j = 0 := by omega
                subst hj0
                simp only [List.getElem_cons_zero] at hjv
                omega
            refine ⟨j - 1, by omega, ?_, by simpa [show j - 1 + 1 = j by omega] using hjv⟩
            have hprev_lt : path[j - 1]'(by omega) < K + t := by
              rw [← hjv]
              exact List.pairwise_iff_getElem.1 hpw (j - 1) j (by omega) hj (by omega)
            have hle1 : path[j - 1]'(by omega) ≤ u :=
              hu_max _ (List.getElem_mem _) hprev_lt
            obtain ⟨r, hr, hrv⟩ := List.getElem_of_mem hu_mem
            have hr_lt : r < j := by
              by_contra hge
              by_cases hre : r = j
              · subst hre; omega
              · have := List.pairwise_iff_getElem.1 hpw j r hj hr (by omega)
                omega
            have hle2 : u ≤ path[j - 1]'(by omega) := by
              by_cases hre : r = j - 1
              · subst hre; exact le_of_eq hrv.symm
              · rw [← hrv]
                exact Nat.le_of_lt
                  (List.pairwise_iff_getElem.1 hpw r (j - 1) hr (by omega) (by omega))
            omega
          obtain ⟨idx, h1, hpu, hpkt⟩ := hidx
          have hpair : (u, K + t) ∈ path.zip path.tail := by
            rw [← hpu, ← hpkt]
            have hlen_tail : path.tail.length = path.length - 1 := List.length_tail
            have hzip_len : (path.zip path.tail).length = path.length - 1 := by
              simp [List.length_zip, hlen_tail]
            have hidx_lt : idx < (path.zip path.tail).length := by omega
            have hget : (path.zip path.tail)[idx]'hidx_lt =
                (path[idx]'(by omega), path[idx + 1]'h1) := by
              rw [List.getElem_zip, List.getElem_tail]
            rw [← hget]
            exact List.getElem_mem _
          have hact : active (K + t) = some u := (hconsec u (K + t) hpair).2
          have hswap : (τstep ⟨t, by omega⟩ cur).val = K + t := by
            dsimp only [τstep]
            split
            · next y hy =>
              have hyu : y = u := Option.some.inj (hy.symm.trans hact)
              have hcur_eq : cur = ⟨y, by
                  have := h_lt (K + t) (by omega) (by omega) y
                    (h_act_mem (K + t) (by omega) (by omega) y hy)
                  omega⟩ := Fin.ext (hcur.trans hyu.symm)
              rw [hcur_eq, Equiv.swap_apply_left]
            · next hnone => exact absurd (hnone.symm.trans hact) (by simp)
          refine ⟨K + t, hmem_kt, hswap.symm, by omega, fun w hw hlt => by omega⟩
        · -- `K + t ∉ path`, so `active (K + t)` cannot be `some u`, and `cur` stays at `u`.
          have hstay : (τstep ⟨t, by omega⟩ cur).val = u := by
            dsimp only [τstep]
            split
            · next y hy =>
              have hne1 : cur ≠ ⟨y, by
                  have := h_lt (K + t) (by omega) (by omega) y
                    (h_act_mem (K + t) (by omega) (by omega) y hy)
                  omega⟩ := by
                intro heq
                have hyu : y = u := (congrArg Fin.val heq).symm.trans hcur
                exact hmem_kt (huniq u hu_mem (K + t) (by omega) (by omega) (hyu ▸ hy))
              have hne2 : cur ≠ ⟨K + t, by omega⟩ := fun heq => by
                have h1 : K + t = u := (congrArg Fin.val heq).symm.trans hcur
                omega
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hcur]
            · exact hcur
          refine ⟨u, hu_mem, hstay.symm, by omega, fun w hw hlt => ?_⟩
          by_cases hweq : w = K + t
          · exact absurd (hweq ▸ hw) hmem_kt
          · exact hu_max w hw (by omega)
    obtain ⟨u, hu_mem, hu_eq, _, hu_max⟩ := hstep_at bSink le_rfl
    have htk : (List.ofFn τstep).take bSink = List.ofFn τstep :=
      List.take_of_length_le (by simp)
    rw [hprefix_apply, ← htk, ← hu_eq]
    have hlast_mem : bSink + i.val ∈ path := List.mem_of_getLast? hlast
    have hle1 : bSink + i.val ≤ u := hu_max _ hlast_mem (by omega)
    have hle2 : u ≤ bSink + i.val := by
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hu_mem
      have hlast_eq : path[path.length - 1]'(by omega) = bSink + i.val := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hlast
        exact hlast
      by_cases hje : j = path.length - 1
      · subst hje; exact le_of_eq (hjv.symm.trans hlast_eq)
      · rw [← hjv, ← hlast_eq]
        exact Nat.le_of_lt
          (List.pairwise_iff_getElem.1 hpw j (path.length - 1) hj (by omega) (by omega))
    omega
  -- Target permutation `π` as an `Equiv.Perm (Fin q)`.
  let targetPerm : Equiv.Perm (Fin q) :=
    { toFun := fun x =>
        if h : x.val < K then ⟨bSink + x.val, by omega⟩ else ⟨x.val - K, by omega⟩
      invFun := fun y =>
        if h : y.val < bSink then ⟨y.val + K, by omega⟩ else ⟨y.val - bSink, by omega⟩
      left_inv := fun x => by
        ext
        by_cases h : x.val < K
        · simp [h, show ¬ bSink + x.val < bSink by omega]
        · simp [h, show x.val - K < bSink by omega]; omega
      right_inv := fun y => by
        ext
        by_cases h : y.val < bSink
        · simp [h, show ¬ y.val + K < K by omega]
        · simp [h, show y.val - bSink < K by omega]; omega }
  let τclean : Equiv.Perm (Fin q) := prefixPerm.symm.trans targetPerm
  have hclean_fix : ∀ z : Fin q, bSink ≤ z.val → τclean z = z := by
    intro z hz
    let i : Fin q := ⟨z.val - bSink, by omega⟩
    have hi : i.val < K := by simp [i]; omega
    have hpi : prefixPerm i = z := Fin.ext (by rw [h_reach i hi]; simp [i]; omega)
    have hinv : prefixPerm.symm z = i := by rw [← hpi, Equiv.symm_apply_apply]
    simp only [τclean, Equiv.trans_apply, hinv, targetPerm, Equiv.coe_fn_mk, hi, dite_true]
    exact Fin.ext (by simp [i]; omega)
  let e1 : Fin (gjmpInst K bSink preds).1.length ≃ Fin q := finCongr hlen1
  let τfull : Fin (gjmpInst K bSink preds).2.length →
      Equiv.Perm (Fin (gjmpInst K bSink preds).1.length) := fun k =>
    let p : Equiv.Perm (Fin q) :=
      if hk : k.val < bSink then τstep ⟨k.val, hk⟩ else τclean
    (e1.trans p).trans e1.symm
  refine ⟨τfull, ?_, ?_⟩
  · intro k x hx
    apply e1.injective
    simp only [τfull, Equiv.trans_apply]
    by_cases hk : k.val < bSink
    · simp only [hk, dite_true, τstep]
      have hget : (gjmpInst K bSink preds).2.get k = (K + k.val) :: preds (K + k.val) := by
        change (gjmpSubsets K bSink preds)[k.val] = _
        simp [gjmpSubsets, List.getElem_append_left, hk]
      rw [hget] at hx
      split
      · next y hy =>
        have hy_mem := h_act_mem (K + k.val) (by omega) (by omega) y hy
        have hne1 : e1 x ≠ ⟨y, by
            have := h_lt (K + k.val) (by omega) (by omega) y hy_mem; omega⟩ := by
          intro heq
          apply hx
          have : x.val = y := congrArg Fin.val heq
          rw [this]
          exact List.mem_cons_of_mem _ hy_mem
        have hne2 : e1 x ≠ ⟨K + k.val, by omega⟩ := by
          intro heq
          apply hx
          have : x.val = K + k.val := congrArg Fin.val heq
          rw [this]
          exact List.mem_cons_self
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      · rfl
    · simp only [hk, dite_false]
      have hk_eq : k.val = bSink := by have := k.isLt; omega
      have hget : (gjmpInst K bSink preds).2.get k = List.range bSink := by
        change (gjmpSubsets K bSink preds)[k.val] = _
        simp [gjmpSubsets, hk_eq, List.getElem_append_right]
      rw [hget, List.mem_range] at hx
      exact hclean_fix (e1 x) (by change ¬ x.val < bSink at hx; change bSink ≤ x.val; omega)
  · intro x
    have hstep_fold : ∀ (t : ℕ) (ht : t ≤ bSink),
        e1 (((List.ofFn τfull).take t).foldl (fun y s => s y) x) =
          ((List.ofFn τstep).take t).foldl (fun y s => s y) (e1 x) := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have ht' : t < bSink := by omega
        have ht_full : t < (gjmpInst K bSink preds).2.length := by omega
        have h1 : (List.ofFn τfull).take (t + 1) =
            (List.ofFn τfull).take t ++ [τfull ⟨t, ht_full⟩] := by
          rw [List.take_add_one, List.getElem?_ofFn]; simp [ht_full]
        have h2 : (List.ofFn τstep).take (t + 1) =
            (List.ofFn τstep).take t ++ [τstep ⟨t, ht'⟩] := by
          rw [List.take_add_one, List.getElem?_ofFn]; simp [ht']
        rw [h1, h2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
          List.foldl_nil, List.foldl_nil, ← ih (by omega)]
        simp [τfull, ht']
    have hsplit : List.ofFn τfull =
        (List.ofFn τfull).take bSink ++ [τfull ⟨bSink, by omega⟩] := by
      have h := List.take_add_one (l := List.ofFn τfull) (i := bSink)
      rw [List.take_of_length_le (by simp [hlen2]), List.getElem?_ofFn] at h
      simpa [hlen2] using h
    rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hval : (τfull ⟨bSink, by omega⟩
        (((List.ofFn τfull).take bSink).foldl (fun y s => s y) x)).val =
        (targetPerm (e1 x)).val := by
      change (e1 (τfull ⟨bSink, by omega⟩
          (((List.ofFn τfull).take bSink).foldl (fun y s => s y) x))).val = _
      simp only [τfull, Nat.lt_irrefl, dite_false, Equiv.trans_apply]
      rw [hstep_fold bSink le_rfl, List.take_of_length_le (by simp), ← hprefix_apply]
      simp [τclean]
    change _ = (gjmpPerm K bSink).getD x.val 0
    rw [hval, gjmpPerm_getD (by omega)]
    by_cases h : x.val < K <;> simp [targetPerm, e1, h]

/-! ### Part 2: 3-COLOR to WPPSG via the grid DAG (derived here) -/

def colK (n m : ℕ) : ℕ := n + 3 * m
def layerSz (n : ℕ) : ℕ := 6 * n + 12
def layerBase (n m k : ℕ) : ℕ := colK n m + k * layerSz n
def colBEnd (n m : ℕ) : ℕ := colK n m + m * layerSz n
def colBSink (n m : ℕ) : ℕ := colBEnd n m + 3 * n

def sVtx (v : ℕ) : ℕ := v
def sEdge (n m r k : ℕ) : ℕ := n + r * m + k
def vA (n m k r v : ℕ) : ℕ := layerBase n m k + r * n + v
def vB1 (n m k r : ℕ) : ℕ := layerBase n m k + 3 * n + r
def vB2 (n m k r : ℕ) : ℕ := layerBase n m k + 3 * n + 3 + r
def vG (n m k r v : ℕ) : ℕ := layerBase n m k + 3 * n + 6 + r * n + v
def vD1 (n m k r : ℕ) : ℕ := layerBase n m k + 6 * n + 6 + r
def vD2 (n m k r : ℕ) : ℕ := layerBase n m k + 6 * n + 9 + r
def vE (n m r v : ℕ) : ℕ := colBEnd n m + r * n + v
def tVtx (n m v : ℕ) : ℕ := colBSink n m + v
def tEdge (n m r k : ℕ) : ℕ := colBSink n m + n + r * m + k

def colPreds (n : ℕ) (es : List (ℕ × ℕ)) (x : ℕ) : List ℕ :=
  let m := es.length
  let K := colK n m
  let L := layerSz n
  let be := colBEnd n m
  let bs := colBSink n m
  if x < K then []
  else if x < be then
    let k := (x - K) / L
    let off := (x - K) % L
    let e := es.getD k (0, 0)
    if off < 3 * n then
      let r := off / n
      let v := off % n
      if k = 0 then [sVtx v] else [vG n m (k - 1) r v]
    else if off < 3 * n + 3 then
      [sEdge n m (off - 3 * n) k]
    else if off < 3 * n + 6 then
      [sEdge n m (off - (3 * n + 3)) k]
    else if off < 6 * n + 6 then
      let d := off - (3 * n + 6)
      let r := d / n
      let v := d % n
      if v = e.1 then [vA n m k r v, vB1 n m k r]
      else if v = e.2 then [vA n m k r v, vB2 n m k r]
      else [vA n m k r v]
    else if off < 6 * n + 9 then
      [vG n m k (off - (6 * n + 6)) e.1]
    else
      [vG n m k (off - (6 * n + 9)) e.2]
  else if x < bs then
    let d := x - be
    [vG n m (m - 1) (d / n) (d % n)]
  else if x < bs + n then
    let v := x - bs
    [vE n m 0 v, vE n m 1 v, vE n m 2 v]
  else if x < bs + K then
    let d := x - (bs + n)
    [vD1 n m (d % m) (d / m), vD2 n m (d % m) (d / m)]
  else []

def colInst (n : ℕ) (es : List (ℕ × ℕ)) : PermutationGenerationInstance :=
  gjmpInst (colK n es.length) (colBSink n es.length) (colPreds n es)

private theorem edge_getD_lt {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {k : ℕ} (hk : k < es.length) :
    (es.getD k (0, 0)).1 < n ∧ (es.getD k (0, 0)).2 < n ∧
      (es.getD k (0, 0)).1 ≠ (es.getD k (0, 0)).2 := by
  have hmem : es.getD k (0, 0) ∈ es := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  exact hb _ hmem

private theorem layerBase_succ (n m k : ℕ) :
    layerBase n m (k + 1) = layerBase n m k + layerSz n := by
  simp [layerBase, Nat.succ_mul, Nat.add_assoc]

private theorem div_mod_layer {n m k off : ℕ} (hoff : off < layerSz n) :
    (layerBase n m k + off - colK n m) / layerSz n = k ∧
    (layerBase n m k + off - colK n m) % layerSz n = off := by
  have hsub : layerBase n m k + off - colK n m = off + layerSz n * k := by
    simp only [layerBase]; rw [Nat.mul_comm]; omega
  rw [hsub, Nat.add_mul_div_left _ _ (by unfold layerSz; omega),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hoff, Nat.mod_eq_of_lt hoff]
  simp

private theorem mul_add_lt_three {n r v : ℕ} (hr : r < 3) (hv : v < n) :
    r * n + v < 3 * n := by
  rcases r with _ | _ | _ | _ <;> omega

private theorem layer_eq_of_eq {n m k₁ k₂ off₁ off₂ : ℕ}
    (h1 : off₁ < layerSz n) (h2 : off₂ < layerSz n)
    (heq : layerBase n m k₁ + off₁ = layerBase n m k₂ + off₂) :
    k₁ = k₂ ∧ off₁ = off₂ := by
  have hd1 := div_mod_layer (n := n) (m := m) (k := k₁) h1
  have hd2 := div_mod_layer (n := n) (m := m) (k := k₂) h2
  rw [heq] at hd1
  exact ⟨hd1.1.symm.trans hd2.1, hd1.2.symm.trans hd2.2⟩

private theorem block_eq_of_eq {n r₁ r₂ v₁ v₂ : ℕ} (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    (heq : r₁ * n + v₁ = r₂ * n + v₂) : r₁ = r₂ ∧ v₁ = v₂ := by
  have hn : 0 < n := by omega
  have hdiv : (r₁ * n + v₁) / n = (r₂ * n + v₂) / n := congrArg (· / n) heq
  have hmod : (r₁ * n + v₁) % n = (r₂ * n + v₂) % n := congrArg (· % n) heq
  rw [Nat.mul_comm r₁, Nat.mul_comm r₂, Nat.mul_add_div hn, Nat.mul_add_div hn,
    Nat.div_eq_of_lt hv₁, Nat.div_eq_of_lt hv₂, Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod_of_lt hv₁, Nat.mul_add_mod_of_lt hv₂] at hmod
  exact ⟨hdiv, hmod⟩

private theorem layerBase_mono {n m a b : ℕ} (h : a ≤ b) :
    layerBase n m a ≤ layerBase n m b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem layerBase_le_colBEnd {n m k : ℕ} (hk : k ≤ m) :
    layerBase n m k ≤ colBEnd n m :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _

private theorem layer_in_range {n m k off : ℕ} (hk : k < m) (hoff : off < layerSz n) :
    colK n m ≤ layerBase n m k + off ∧ layerBase n m k + off < colBEnd n m := by
  have h1 : layerBase n m (k + 1) ≤ colBEnd n m := layerBase_le_colBEnd hk
  rw [layerBase_succ] at h1
  exact ⟨by simp [layerBase]; omega, by omega⟩

theorem colPreds_vA {n : ℕ} {es : List (ℕ × ℕ)} {k r v : ℕ}
    (hk : k < es.length) (hr : r < 3) (hv : v < n) :
    colPreds n es (vA n es.length k r v) =
      if k = 0 then [sVtx v] else [vG n es.length (k - 1) r v] := by
  have hoff : r * n + v < 3 * n := mul_add_lt_three hr hv
  have hL : r * n + v < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
  have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
  have hdiv : (r * n + v) / n = r := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (r * n + v) % n = v := Nat.mul_add_mod_of_lt hv
  have heq : vA n es.length k r v = layerBase n es.length k + (r * n + v) := by
    simp [vA, Nat.add_assoc]
  unfold colPreds
  simp only [heq, show ¬ layerBase n es.length k + (r * n + v) < colK n es.length by omega,
    hlt, ite_false, ite_true, hdm.1, hdm.2, hoff, hdiv, hmod]

theorem colPreds_vB1 {n : ℕ} {es : List (ℕ × ℕ)} {k r : ℕ}
    (hk : k < es.length) (hr : r < 3) :
    colPreds n es (vB1 n es.length k r) = [sEdge n es.length r k] := by
  have hL : 3 * n + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
  have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
  have heq : vB1 n es.length k r = layerBase n es.length k + (3 * n + r) := by
    simp [vB1, Nat.add_assoc]
  unfold colPreds
  simp only [heq, show ¬ layerBase n es.length k + (3 * n + r) < colK n es.length by omega,
    hlt, hdm.1, hdm.2, show ¬ 3 * n + r < 3 * n by omega,
    show 3 * n + r < 3 * n + 3 by omega, ite_false, ite_true, Nat.add_sub_cancel_left]

theorem colPreds_vB2 {n : ℕ} {es : List (ℕ × ℕ)} {k r : ℕ}
    (hk : k < es.length) (hr : r < 3) :
    colPreds n es (vB2 n es.length k r) = [sEdge n es.length r k] := by
  have hL : 3 * n + 3 + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
  have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
  have heq : vB2 n es.length k r = layerBase n es.length k + (3 * n + 3 + r) := by
    simp [vB2, Nat.add_assoc]
  unfold colPreds
  simp only [heq, show ¬ layerBase n es.length k + (3 * n + 3 + r) < colK n es.length by omega,
    hlt, hdm.1, hdm.2, show ¬ 3 * n + 3 + r < 3 * n by omega,
    show ¬ 3 * n + 3 + r < 3 * n + 3 by omega, show 3 * n + 3 + r < 3 * n + 6 by omega,
    ite_false, ite_true, Nat.add_sub_cancel_left]

theorem colPreds_vG {n : ℕ} {es : List (ℕ × ℕ)} {k r v : ℕ}
    (hk : k < es.length) (hr : r < 3) (hv : v < n) :
    colPreds n es (vG n es.length k r v) =
      if v = (es.getD k (0, 0)).1 then [vA n es.length k r v, vB1 n es.length k r]
      else if v = (es.getD k (0, 0)).2 then [vA n es.length k r v, vB2 n es.length k r]
      else [vA n es.length k r v] := by
  have hrn : r * n + v < 3 * n := mul_add_lt_three hr hv
  have hL : 3 * n + 6 + (r * n + v) < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
  have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
  have hdiv : (r * n + v) / n = r := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (r * n + v) % n = v := Nat.mul_add_mod_of_lt hv
  have heq : vG n es.length k r v = layerBase n es.length k + (3 * n + 6 + (r * n + v)) := by
    simp [vG, Nat.add_assoc]
  unfold colPreds
  simp only [heq,
    show ¬ layerBase n es.length k + (3 * n + 6 + (r * n + v)) < colK n es.length by omega,
    hlt, hdm.1, hdm.2, show ¬ 3 * n + 6 + (r * n + v) < 3 * n by omega,
    show ¬ 3 * n + 6 + (r * n + v) < 3 * n + 3 by omega,
    show ¬ 3 * n + 6 + (r * n + v) < 3 * n + 6 by omega,
    show 3 * n + 6 + (r * n + v) < 6 * n + 6 by omega,
    ite_false, ite_true, Nat.add_sub_cancel_left, hdiv, hmod]

theorem colPreds_vD1 {n : ℕ} {es : List (ℕ × ℕ)} {k r : ℕ}
    (hk : k < es.length) (hr : r < 3) :
    colPreds n es (vD1 n es.length k r) = [vG n es.length k r (es.getD k (0, 0)).1] := by
  have hL : 6 * n + 6 + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
  have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
  have heq : vD1 n es.length k r = layerBase n es.length k + (6 * n + 6 + r) := by
    simp [vD1, Nat.add_assoc]
  unfold colPreds
  simp only [heq, show ¬ layerBase n es.length k + (6 * n + 6 + r) < colK n es.length by omega,
    hlt, hdm.1, hdm.2, show ¬ 6 * n + 6 + r < 3 * n by omega,
    show ¬ 6 * n + 6 + r < 3 * n + 3 by omega, show ¬ 6 * n + 6 + r < 3 * n + 6 by omega,
    show ¬ 6 * n + 6 + r < 6 * n + 6 by omega, show 6 * n + 6 + r < 6 * n + 9 by omega,
    ite_false, ite_true, Nat.add_sub_cancel_left]

theorem colPreds_vD2 {n : ℕ} {es : List (ℕ × ℕ)} {k r : ℕ}
    (hk : k < es.length) (hr : r < 3) :
    colPreds n es (vD2 n es.length k r) = [vG n es.length k r (es.getD k (0, 0)).2] := by
  have hL : 6 * n + 9 + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
  have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
  have heq : vD2 n es.length k r = layerBase n es.length k + (6 * n + 9 + r) := by
    simp [vD2, Nat.add_assoc]
  unfold colPreds
  simp only [heq, show ¬ layerBase n es.length k + (6 * n + 9 + r) < colK n es.length by omega,
    hlt, hdm.1, hdm.2, show ¬ 6 * n + 9 + r < 3 * n by omega,
    show ¬ 6 * n + 9 + r < 3 * n + 3 by omega, show ¬ 6 * n + 9 + r < 3 * n + 6 by omega,
    show ¬ 6 * n + 9 + r < 6 * n + 6 by omega, show ¬ 6 * n + 9 + r < 6 * n + 9 by omega,
    ite_false, ite_true, Nat.add_sub_cancel_left]

theorem colPreds_vE {n : ℕ} {es : List (ℕ × ℕ)} {r v : ℕ}
    (hr : r < 3) (hv : v < n) :
    colPreds n es (vE n es.length r v) = [vG n es.length (es.length - 1) r v] := by
  have hrn : r * n + v < 3 * n := mul_add_lt_three hr hv
  have hdiv : (r * n + v) / n = r := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (r * n + v) % n = v := Nat.mul_add_mod_of_lt hv
  unfold colPreds
  simp only [vE, show ¬ colBEnd n es.length + r * n + v < colK n es.length by
      simp [colBEnd]; omega,
    show ¬ colBEnd n es.length + r * n + v < colBEnd n es.length by omega,
    show colBEnd n es.length + r * n + v < colBSink n es.length by simp [colBSink]; omega,
    ite_false, ite_true,
    show colBEnd n es.length + r * n + v - colBEnd n es.length = r * n + v by omega,
    hdiv, hmod]

theorem colPreds_tVtx {n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ} (hv : v < n) :
    colPreds n es (tVtx n es.length v) =
      [vE n es.length 0 v, vE n es.length 1 v, vE n es.length 2 v] := by
  unfold colPreds
  simp only [tVtx,
    show ¬ colBSink n es.length + v < colK n es.length by simp [colBSink, colBEnd]; omega,
    show ¬ colBSink n es.length + v < colBEnd n es.length by simp [colBSink]; omega,
    show ¬ colBSink n es.length + v < colBSink n es.length by omega,
    show colBSink n es.length + v < colBSink n es.length + n by omega,
    ite_false, ite_true, Nat.add_sub_cancel_left]

theorem colPreds_tEdge {n : ℕ} {es : List (ℕ × ℕ)} {r k : ℕ}
    (hr : r < 3) (hk : k < es.length) :
    colPreds n es (tEdge n es.length r k) = [vD1 n es.length k r, vD2 n es.length k r] := by
  have hrm : r * es.length + k < 3 * es.length := mul_add_lt_three hr hk
  have hdiv : (r * es.length + k) / es.length = r := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (r * es.length + k) % es.length = k := Nat.mul_add_mod_of_lt hk
  unfold colPreds
  simp only [tEdge,
    show ¬ colBSink n es.length + n + r * es.length + k < colK n es.length by
      simp [colBSink, colBEnd]; omega,
    show ¬ colBSink n es.length + n + r * es.length + k < colBEnd n es.length by
      simp [colBSink]; omega,
    show ¬ colBSink n es.length + n + r * es.length + k < colBSink n es.length by omega,
    show ¬ colBSink n es.length + n + r * es.length + k < colBSink n es.length + n by omega,
    show colBSink n es.length + n + r * es.length + k < colBSink n es.length + colK n es.length by
      simp [colK]; omega,
    ite_false, ite_true,
    show colBSink n es.length + n + r * es.length + k - (colBSink n es.length + n) =
      r * es.length + k by omega,
    hdiv, hmod]

private def vertKind (n m x : ℕ) : Fin 11 :=
  if x < n then 0
  else if x < colK n m then 1
  else if x < colBEnd n m then
    let off := (x - colK n m) % layerSz n
    if off < 3 * n then 2
    else if off < 3 * n + 3 then 3
    else if off < 3 * n + 6 then 4
    else if off < 6 * n + 6 then 5
    else if off < 6 * n + 9 then 6
    else 7
  else if x < colBSink n m then 8
  else if x < colBSink n m + n then 9
  else 10

private theorem vertKind_sVtx {n m v : ℕ} (hv : v < n) : vertKind n m (sVtx v) = 0 := by
  simp [vertKind, sVtx, hv]

private theorem vertKind_sEdge {n m r k : ℕ} (hr : r < 3) (hk : k < m) :
    vertKind n m (sEdge n m r k) = 1 := by
  have := mul_add_lt_three hr hk
  unfold vertKind
  simp only [show ¬ sEdge n m r k < n by simp [sEdge]; omega,
    show sEdge n m r k < colK n m by simp [sEdge, colK]; omega, ite_false, ite_true]

private theorem vertKind_vA {n m k r v : ℕ} (hk : k < m) (hr : r < 3) (hv : v < n) :
    vertKind n m (vA n m k r v) = 2 := by
  have hoff := mul_add_lt_three hr hv
  have hL : r * n + v < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := m) hk hL
  have hdm := (div_mod_layer (n := n) (m := m) (k := k) hL).2
  have heq : vA n m k r v = layerBase n m k + (r * n + v) := by simp [vA, Nat.add_assoc]
  unfold vertKind
  simp only [heq, show ¬ layerBase n m k + (r * n + v) < n by simp [colK] at hge; omega,
    show ¬ layerBase n m k + (r * n + v) < colK n m by omega, hlt, hdm, hoff, ite_false, ite_true]

private theorem vertKind_vB1 {n m k r : ℕ} (hk : k < m) (hr : r < 3) :
    vertKind n m (vB1 n m k r) = 3 := by
  have hL : 3 * n + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := m) hk hL
  have hdm := (div_mod_layer (n := n) (m := m) (k := k) hL).2
  have heq : vB1 n m k r = layerBase n m k + (3 * n + r) := by simp [vB1, Nat.add_assoc]
  unfold vertKind
  simp only [heq, show ¬ layerBase n m k + (3 * n + r) < n by simp [colK] at hge; omega,
    show ¬ layerBase n m k + (3 * n + r) < colK n m by omega, hlt, hdm,
    show ¬ 3 * n + r < 3 * n by omega, show 3 * n + r < 3 * n + 3 by omega, ite_false, ite_true]

private theorem vertKind_vB2 {n m k r : ℕ} (hk : k < m) (hr : r < 3) :
    vertKind n m (vB2 n m k r) = 4 := by
  have hL : 3 * n + 3 + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := m) hk hL
  have hdm := (div_mod_layer (n := n) (m := m) (k := k) hL).2
  have heq : vB2 n m k r = layerBase n m k + (3 * n + 3 + r) := by simp [vB2, Nat.add_assoc]
  unfold vertKind
  simp only [heq, show ¬ layerBase n m k + (3 * n + 3 + r) < n by simp [colK] at hge; omega,
    show ¬ layerBase n m k + (3 * n + 3 + r) < colK n m by omega, hlt, hdm,
    show ¬ 3 * n + 3 + r < 3 * n by omega, show ¬ 3 * n + 3 + r < 3 * n + 3 by omega,
    show 3 * n + 3 + r < 3 * n + 6 by omega, ite_false, ite_true]

private theorem vertKind_vG {n m k r v : ℕ} (hk : k < m) (hr : r < 3) (hv : v < n) :
    vertKind n m (vG n m k r v) = 5 := by
  have hrn := mul_add_lt_three hr hv
  have hL : 3 * n + 6 + (r * n + v) < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := m) hk hL
  have hdm := (div_mod_layer (n := n) (m := m) (k := k) hL).2
  have heq : vG n m k r v = layerBase n m k + (3 * n + 6 + (r * n + v)) := by
    simp [vG, Nat.add_assoc]
  unfold vertKind
  simp only [heq,
    show ¬ layerBase n m k + (3 * n + 6 + (r * n + v)) < n by simp [colK] at hge; omega,
    show ¬ layerBase n m k + (3 * n + 6 + (r * n + v)) < colK n m by omega, hlt, hdm,
    show ¬ 3 * n + 6 + (r * n + v) < 3 * n by omega,
    show ¬ 3 * n + 6 + (r * n + v) < 3 * n + 3 by omega,
    show ¬ 3 * n + 6 + (r * n + v) < 3 * n + 6 by omega,
    show 3 * n + 6 + (r * n + v) < 6 * n + 6 by omega, ite_false, ite_true]

private theorem vertKind_vD1 {n m k r : ℕ} (hk : k < m) (hr : r < 3) :
    vertKind n m (vD1 n m k r) = 6 := by
  have hL : 6 * n + 6 + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := m) hk hL
  have hdm := (div_mod_layer (n := n) (m := m) (k := k) hL).2
  have heq : vD1 n m k r = layerBase n m k + (6 * n + 6 + r) := by simp [vD1, Nat.add_assoc]
  unfold vertKind
  simp only [heq, show ¬ layerBase n m k + (6 * n + 6 + r) < n by simp [colK] at hge; omega,
    show ¬ layerBase n m k + (6 * n + 6 + r) < colK n m by omega, hlt, hdm,
    show ¬ 6 * n + 6 + r < 3 * n by omega, show ¬ 6 * n + 6 + r < 3 * n + 3 by omega,
    show ¬ 6 * n + 6 + r < 3 * n + 6 by omega, show ¬ 6 * n + 6 + r < 6 * n + 6 by omega,
    show 6 * n + 6 + r < 6 * n + 9 by omega, ite_false, ite_true]

private theorem vertKind_vD2 {n m k r : ℕ} (hk : k < m) (hr : r < 3) :
    vertKind n m (vD2 n m k r) = 7 := by
  have hL : 6 * n + 9 + r < layerSz n := by unfold layerSz; omega
  have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := m) hk hL
  have hdm := (div_mod_layer (n := n) (m := m) (k := k) hL).2
  have heq : vD2 n m k r = layerBase n m k + (6 * n + 9 + r) := by simp [vD2, Nat.add_assoc]
  unfold vertKind
  simp only [heq, show ¬ layerBase n m k + (6 * n + 9 + r) < n by simp [colK] at hge; omega,
    show ¬ layerBase n m k + (6 * n + 9 + r) < colK n m by omega, hlt, hdm,
    show ¬ 6 * n + 9 + r < 3 * n by omega, show ¬ 6 * n + 9 + r < 3 * n + 3 by omega,
    show ¬ 6 * n + 9 + r < 3 * n + 6 by omega, show ¬ 6 * n + 9 + r < 6 * n + 6 by omega,
    show ¬ 6 * n + 9 + r < 6 * n + 9 by omega, ite_false, ite_true]

private theorem vertKind_vE {n m r v : ℕ} (hr : r < 3) (hv : v < n) :
    vertKind n m (vE n m r v) = 8 := by
  have hrn := mul_add_lt_three hr hv
  unfold vertKind
  simp only [show ¬ vE n m r v < n by simp [vE, colBEnd, colK]; omega,
    show ¬ vE n m r v < colK n m by simp [vE, colBEnd]; omega,
    show ¬ vE n m r v < colBEnd n m by simp [vE]; omega,
    show vE n m r v < colBSink n m by simp [vE, colBSink]; omega, ite_false, ite_true]

private theorem vA_inj {n m k₁ k₂ r₁ r₂ v₁ v₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (h : vA n m k₁ r₁ v₁ = vA n m k₂ r₂ v₂) :
    k₁ = k₂ ∧ r₁ = r₂ ∧ v₁ = v₂ := by
  have h1 := mul_add_lt_three hr₁ hv₁
  have h2 := mul_add_lt_three hr₂ hv₂
  have hdm := layer_eq_of_eq (n := n) (m := m) (off₁ := r₁ * n + v₁) (off₂ := r₂ * n + v₂)
    (by unfold layerSz; omega) (by unfold layerSz; omega) (by simpa [vA, Nat.add_assoc] using h)
  have hblk := block_eq_of_eq hv₁ hv₂ hdm.2
  exact ⟨hdm.1, hblk.1, hblk.2⟩

private theorem vB1_inj {n m k₁ k₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h : vB1 n m k₁ r₁ = vB1 n m k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  have hdm := layer_eq_of_eq (n := n) (m := m) (off₁ := 3 * n + r₁) (off₂ := 3 * n + r₂)
    (by unfold layerSz; omega) (by unfold layerSz; omega) (by simpa [vB1, Nat.add_assoc] using h)
  exact ⟨hdm.1, by omega⟩

private theorem vB2_inj {n m k₁ k₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h : vB2 n m k₁ r₁ = vB2 n m k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  have hdm := layer_eq_of_eq (n := n) (m := m) (off₁ := 3 * n + 3 + r₁) (off₂ := 3 * n + 3 + r₂)
    (by unfold layerSz; omega) (by unfold layerSz; omega) (by simpa [vB2, Nat.add_assoc] using h)
  exact ⟨hdm.1, by omega⟩

private theorem vG_inj {n m k₁ k₂ r₁ r₂ v₁ v₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (h : vG n m k₁ r₁ v₁ = vG n m k₂ r₂ v₂) :
    k₁ = k₂ ∧ r₁ = r₂ ∧ v₁ = v₂ := by
  have h1 := mul_add_lt_three hr₁ hv₁
  have h2 := mul_add_lt_three hr₂ hv₂
  have hdm := layer_eq_of_eq (n := n) (m := m)
    (off₁ := 3 * n + 6 + (r₁ * n + v₁)) (off₂ := 3 * n + 6 + (r₂ * n + v₂))
    (by unfold layerSz; omega) (by unfold layerSz; omega) (by simpa [vG, Nat.add_assoc] using h)
  have hblk := block_eq_of_eq (r₁ := r₁) (r₂ := r₂) hv₁ hv₂ (by have := hdm.2; omega)
  exact ⟨hdm.1, hblk.1, hblk.2⟩

private theorem vD1_inj {n m k₁ k₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h : vD1 n m k₁ r₁ = vD1 n m k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  have hdm := layer_eq_of_eq (n := n) (m := m) (off₁ := 6 * n + 6 + r₁) (off₂ := 6 * n + 6 + r₂)
    (by unfold layerSz; omega) (by unfold layerSz; omega) (by simpa [vD1, Nat.add_assoc] using h)
  exact ⟨hdm.1, by omega⟩

private theorem vD2_inj {n m k₁ k₂ r₁ r₂ : ℕ} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h : vD2 n m k₁ r₁ = vD2 n m k₂ r₂) : k₁ = k₂ ∧ r₁ = r₂ := by
  have hdm := layer_eq_of_eq (n := n) (m := m) (off₁ := 6 * n + 9 + r₁) (off₂ := 6 * n + 9 + r₂)
    (by unfold layerSz; omega) (by unfold layerSz; omega) (by simpa [vD2, Nat.add_assoc] using h)
  exact ⟨hdm.1, by omega⟩

private theorem vE_inj {n m r₁ r₂ v₁ v₂ : ℕ} (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    (h : vE n m r₁ v₁ = vE n m r₂ v₂) : r₁ = r₂ ∧ v₁ = v₂ :=
  block_eq_of_eq hv₁ hv₂ (by simp only [vE] at h; omega)

private theorem sEdge_inj {n m r₁ r₂ k₁ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m)
    (h : sEdge n m r₁ k₁ = sEdge n m r₂ k₂) : r₁ = r₂ ∧ k₁ = k₂ :=
  block_eq_of_eq hk₁ hk₂ (by simp only [sEdge] at h; omega)

private inductive ColVert (n m : ℕ)
  | A (k r v : ℕ) (hk : k < m) (hr : r < 3) (hv : v < n)
  | B1 (k r : ℕ) (hk : k < m) (hr : r < 3)
  | B2 (k r : ℕ) (hk : k < m) (hr : r < 3)
  | G (k r v : ℕ) (hk : k < m) (hr : r < 3) (hv : v < n)
  | D1 (k r : ℕ) (hk : k < m) (hr : r < 3)
  | D2 (k r : ℕ) (hk : k < m) (hr : r < 3)
  | E (r v : ℕ) (hr : r < 3) (hv : v < n)
  | TV (v : ℕ) (hv : v < n)
  | TE (r k : ℕ) (hr : r < 3) (hk : k < m)

private def ColVert.val {n m : ℕ} : ColVert n m → ℕ
  | .A k r v _ _ _ => vA n m k r v
  | .B1 k r _ _ => vB1 n m k r
  | .B2 k r _ _ => vB2 n m k r
  | .G k r v _ _ _ => vG n m k r v
  | .D1 k r _ _ => vD1 n m k r
  | .D2 k r _ _ => vD2 n m k r
  | .E r v _ _ => vE n m r v
  | .TV v _ => tVtx n m v
  | .TE r k _ _ => tEdge n m r k

private theorem colVert_cover {n m x : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h1 : colK n m ≤ x) (h2 : x < colBSink n m + colK n m) :
    ∃ c : ColVert n m, c.val = x := by
  by_cases hbe : x < colBEnd n m
  · let k := (x - colK n m) / layerSz n
    let off := (x - colK n m) % layerSz n
    have hLpos : 0 < layerSz n := by unfold layerSz; omega
    have hxk : x = layerBase n m k + off := by
      simp only [layerBase, k, off]
      have hdm := Nat.div_add_mod (x - colK n m) (layerSz n)
      rw [Nat.mul_comm] at hdm; omega
    have hk : k < m := (Nat.div_lt_iff_lt_mul hLpos).2 (by unfold colBEnd at hbe; omega)
    have hoff_lt : off < layerSz n := Nat.mod_lt _ hLpos
    by_cases h3n : off < 3 * n
    · refine ⟨.A k (off / n) (off % n) hk
        ((Nat.div_lt_iff_lt_mul hn).2 (by omega)) (Nat.mod_lt _ hn), ?_⟩
      simp only [ColVert.val, vA]
      have hdm := Nat.div_add_mod off n; rw [Nat.mul_comm] at hdm; omega
    · by_cases h3n3 : off < 3 * n + 3
      · exact ⟨.B1 k (off - 3 * n) hk (by omega), by simp only [ColVert.val, vB1]; omega⟩
      · by_cases h3n6 : off < 3 * n + 6
        · exact ⟨.B2 k (off - (3 * n + 3)) hk (by omega), by simp only [ColVert.val, vB2]; omega⟩
        · by_cases h6n6 : off < 6 * n + 6
          · let d := off - (3 * n + 6)
            refine ⟨.G k (d / n) (d % n) hk
              ((Nat.div_lt_iff_lt_mul hn).2 (by omega)) (Nat.mod_lt _ hn), ?_⟩
            simp only [ColVert.val, vG]
            have hdm := Nat.div_add_mod d n; rw [Nat.mul_comm] at hdm; omega
          · by_cases h6n9 : off < 6 * n + 9
            · exact ⟨.D1 k (off - (6 * n + 6)) hk (by omega),
                by simp only [ColVert.val, vD1]; omega⟩
            · exact ⟨.D2 k (off - (6 * n + 9)) hk (by unfold layerSz at hoff_lt; omega),
                by simp only [ColVert.val, vD2]; omega⟩
  · by_cases hbs : x < colBSink n m
    · let d := x - colBEnd n m
      have hd : d < 3 * n := by unfold colBSink at hbs; omega
      refine ⟨.E (d / n) (d % n) ((Nat.div_lt_iff_lt_mul hn).2 (by omega))
        (Nat.mod_lt _ hn), ?_⟩
      simp only [ColVert.val, vE]
      have hdm := Nat.div_add_mod d n; rw [Nat.mul_comm] at hdm; omega
    · by_cases htv : x < colBSink n m + n
      · exact ⟨.TV (x - colBSink n m) (by omega), by simp only [ColVert.val, tVtx]; omega⟩
      · let d := x - (colBSink n m + n)
        have hd : d < 3 * m := by unfold colK at h2; omega
        refine ⟨.TE (d / m) (d % m) ((Nat.div_lt_iff_lt_mul hm).2 (by omega))
          (Nat.mod_lt _ hm), ?_⟩
        simp only [ColVert.val, tEdge]
        have hdm := Nat.div_add_mod d m; rw [Nat.mul_comm] at hdm; omega

private inductive ColArc (n : ℕ) (es : List (ℕ × ℕ)) (y x : ℕ) : Type
  | sv_a (r v : ℕ) (hr : r < 3) (hv : v < n) :
      y = sVtx v → x = vA n es.length 0 r v → ColArc n es y x
  | g_a (k r v : ℕ) (hk : k + 1 < es.length) (hr : r < 3) (hv : v < n) :
      y = vG n es.length k r v → x = vA n es.length (k + 1) r v → ColArc n es y x
  | se_b1 (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = sEdge n es.length r k → x = vB1 n es.length k r → ColArc n es y x
  | se_b2 (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = sEdge n es.length r k → x = vB2 n es.length k r → ColArc n es y x
  | a_g (k r v : ℕ) (hk : k < es.length) (hr : r < 3) (hv : v < n) :
      y = vA n es.length k r v → x = vG n es.length k r v → ColArc n es y x
  | b1_g (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = vB1 n es.length k r → x = vG n es.length k r (es.getD k (0, 0)).1 → ColArc n es y x
  | b2_g (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = vB2 n es.length k r → x = vG n es.length k r (es.getD k (0, 0)).2 → ColArc n es y x
  | g_d1 (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = vG n es.length k r (es.getD k (0, 0)).1 → x = vD1 n es.length k r → ColArc n es y x
  | g_d2 (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = vG n es.length k r (es.getD k (0, 0)).2 → x = vD2 n es.length k r → ColArc n es y x
  | g_e (r v : ℕ) (hr : r < 3) (hv : v < n) :
      y = vG n es.length (es.length - 1) r v → x = vE n es.length r v → ColArc n es y x
  | e_tv (r v : ℕ) (hr : r < 3) (hv : v < n) :
      y = vE n es.length r v → x = tVtx n es.length v → ColArc n es y x
  | d1_te (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = vD1 n es.length k r → x = tEdge n es.length r k → ColArc n es y x
  | d2_te (k r : ℕ) (hk : k < es.length) (hr : r < 3) :
      y = vD2 n es.length k r → x = tEdge n es.length r k → ColArc n es y x

private theorem colPreds_mem_arc {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) (hm : 0 < es.length)
    {x y : ℕ} (hx1 : colK n es.length ≤ x) (hx2 : x < colBSink n es.length + colK n es.length)
    (hmem : y ∈ colPreds n es x) : Nonempty (ColArc n es y x) := by
  obtain ⟨c, rfl⟩ := colVert_cover hn hm hx1 hx2
  cases c with
  | A k r v hk hr hv =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_vA hk hr hv] at hmem
    split_ifs at hmem with hk0
    · simp only [List.mem_singleton] at hmem
      exact ⟨.sv_a r v hr hv hmem (by rw [hk0])⟩
    · simp only [List.mem_singleton] at hmem
      exact ⟨.g_a (k - 1) r v (by omega) hr hv hmem (by rw [show k - 1 + 1 = k by omega])⟩
  | B1 k r hk hr =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_vB1 hk hr] at hmem
    simp only [List.mem_singleton] at hmem
    exact ⟨.se_b1 k r hk hr hmem rfl⟩
  | B2 k r hk hr =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_vB2 hk hr] at hmem
    simp only [List.mem_singleton] at hmem
    exact ⟨.se_b2 k r hk hr hmem rfl⟩
  | G k r v hk hr hv =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_vG hk hr hv] at hmem
    split_ifs at hmem with h1 h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact ⟨.a_g k r v hk hr hv h rfl⟩
      · exact ⟨.b1_g k r hk hr h (by rw [h1])⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact ⟨.a_g k r v hk hr hv h rfl⟩
      · exact ⟨.b2_g k r hk hr h (by rw [h2])⟩
    · simp only [List.mem_singleton] at hmem
      exact ⟨.a_g k r v hk hr hv hmem rfl⟩
  | D1 k r hk hr =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_vD1 hk hr] at hmem
    simp only [List.mem_singleton] at hmem
    exact ⟨.g_d1 k r hk hr hmem rfl⟩
  | D2 k r hk hr =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_vD2 hk hr] at hmem
    simp only [List.mem_singleton] at hmem
    exact ⟨.g_d2 k r hk hr hmem rfl⟩
  | E r v hr hv =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_vE hr hv] at hmem
    simp only [List.mem_singleton] at hmem
    exact ⟨.g_e r v hr hv hmem rfl⟩
  | TV v hv =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_tVtx hv] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact ⟨.e_tv 0 v (by omega) hv h rfl⟩
    · exact ⟨.e_tv 1 v (by omega) hv h rfl⟩
    · exact ⟨.e_tv 2 v (by omega) hv h rfl⟩
  | TE r k hr hk =>
    simp only [ColVert.val] at hmem ⊢; rw [colPreds_tEdge hr hk] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact ⟨.d1_te k r hk hr h rfl⟩
    · exact ⟨.d2_te k r hk hr h rfl⟩

private theorem colArc_lt_and_ns {n : ℕ} {es : List (ℕ × ℕ)} (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {y x : ℕ} (ha : ColArc n es y x) :
    y < x ∧ y < colBSink n es.length := by
  cases ha with
  | sv_a r v hr hv hy hx =>
    rw [hy, hx]
    have : colK n es.length ≤ vA n es.length 0 r v := by simp [vA, layerBase]; omega
    have : colK n es.length ≤ colBSink n es.length := by simp [colBSink, colBEnd]; omega
    have : sVtx v < colK n es.length := by simp [sVtx, colK]; omega
    omega
  | g_a k r v hk hr hv hy hx =>
    rw [hy, hx]
    have hrn := mul_add_lt_three hr hv
    have h1 : vG n es.length k r v < layerBase n es.length (k + 1) := by
      simp only [vG, layerBase_succ, layerSz]; omega
    have h2 : layerBase n es.length (k + 1) ≤ colBEnd n es.length :=
      layerBase_le_colBEnd (by omega)
    have h3 : layerBase n es.length (k + 1) ≤ vA n es.length (k + 1) r v := by simp [vA]; omega
    have h4 : colBEnd n es.length ≤ colBSink n es.length := by simp [colBSink]
    omega
  | se_b1 k r hk hr hy hx =>
    rw [hy, hx]
    have hrm := mul_add_lt_three hr hk
    have : sEdge n es.length r k < colK n es.length := by simp [sEdge, colK]; omega
    have : colK n es.length ≤ vB1 n es.length k r := by simp [vB1, layerBase]; omega
    have : colK n es.length ≤ colBSink n es.length := by simp [colBSink, colBEnd]; omega
    omega
  | se_b2 k r hk hr hy hx =>
    rw [hy, hx]
    have hrm := mul_add_lt_three hr hk
    have : sEdge n es.length r k < colK n es.length := by simp [sEdge, colK]; omega
    have : colK n es.length ≤ vB2 n es.length k r := by simp [vB2, layerBase]; omega
    have : colK n es.length ≤ colBSink n es.length := by simp [colBSink, colBEnd]; omega
    omega
  | a_g k r v hk hr hv hy hx =>
    rw [hy, hx]
    have hrn := mul_add_lt_three hr hv
    have h1 : layerBase n es.length (k + 1) ≤ colBEnd n es.length := layerBase_le_colBEnd hk
    rw [layerBase_succ] at h1
    simp only [vA, vG, colBSink, layerSz] at h1 ⊢; omega
  | b1_g k r hk hr hy hx =>
    rw [hy, hx]
    have h1 : layerBase n es.length (k + 1) ≤ colBEnd n es.length := layerBase_le_colBEnd hk
    rw [layerBase_succ] at h1
    simp only [vB1, vG, colBSink, layerSz] at h1 ⊢; omega
  | b2_g k r hk hr hy hx =>
    rw [hy, hx]
    have h1 : layerBase n es.length (k + 1) ≤ colBEnd n es.length := layerBase_le_colBEnd hk
    rw [layerBase_succ] at h1
    simp only [vB2, vG, colBSink, layerSz] at h1 ⊢; omega
  | g_d1 k r hk hr hy hx =>
    rw [hy, hx]
    obtain ⟨hu, _, _⟩ := edge_getD_lt hb hk
    have hrn := mul_add_lt_three hr hu
    have h1 : layerBase n es.length (k + 1) ≤ colBEnd n es.length := layerBase_le_colBEnd hk
    rw [layerBase_succ] at h1
    simp only [vG, vD1, colBSink, layerSz] at h1 ⊢; omega
  | g_d2 k r hk hr hy hx =>
    rw [hy, hx]
    obtain ⟨_, hv, _⟩ := edge_getD_lt hb hk
    have hrn := mul_add_lt_three hr hv
    have h1 : layerBase n es.length (k + 1) ≤ colBEnd n es.length := layerBase_le_colBEnd hk
    rw [layerBase_succ] at h1
    simp only [vG, vD2, colBSink, layerSz] at h1 ⊢; omega
  | g_e r v hr hv hy hx =>
    rw [hy, hx]
    have hrn := mul_add_lt_three hr hv
    have h1 : layerBase n es.length ((es.length - 1) + 1) = colBEnd n es.length := by
      rw [show es.length - 1 + 1 = es.length by omega]; rfl
    rw [layerBase_succ] at h1
    simp only [vG, vE, colBSink, layerSz] at h1 ⊢; omega
  | e_tv r v hr hv hy hx =>
    rw [hy, hx]
    have hrn := mul_add_lt_three hr hv
    simp only [vE, tVtx, colBSink]; omega
  | d1_te k r hk hr hy hx =>
    rw [hy, hx]
    have h1 : layerBase n es.length (k + 1) ≤ colBEnd n es.length := layerBase_le_colBEnd hk
    rw [layerBase_succ] at h1
    simp only [vD1, tEdge, colBSink, layerSz] at h1 ⊢; omega
  | d2_te k r hk hr hy hx =>
    rw [hy, hx]
    have h1 : layerBase n es.length (k + 1) ≤ colBEnd n es.length := layerBase_le_colBEnd hk
    rw [layerBase_succ] at h1
    simp only [vD2, tEdge, colBSink, layerSz] at h1 ⊢; omega

private theorem colArc_sub_unique {n : ℕ} {es : List (ℕ × ℕ)} (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {y x₁ x₂ : ℕ} (h1 : ColArc n es y x₁) (h2 : ColArc n es y x₂)
    (hsub : vertKind n es.length y ∈ ({2, 3, 4, 6, 7, 8} : List (Fin 11))) : x₁ = x₂ := by
  have hkind : ∀ {y' x' : ℕ} (h : ColArc n es y' x'),
      vertKind n es.length y' = match h with
      | .sv_a .. => 0 | .g_a .. => 5 | .se_b1 .. => 1 | .se_b2 .. => 1
      | .a_g .. => 2 | .b1_g .. => 3 | .b2_g .. => 4
      | .g_d1 .. => 5 | .g_d2 .. => 5 | .g_e .. => 5
      | .e_tv .. => 8 | .d1_te .. => 6 | .d2_te .. => 7 := by
    intro y' x' h
    cases h with
    | sv_a r v hr hv hy _ => exact hy ▸ vertKind_sVtx hv
    | g_a k r v hk hr hv hy _ => exact hy ▸ vertKind_vG (by omega) hr hv
    | se_b1 k r hk hr hy _ => exact hy ▸ vertKind_sEdge hr hk
    | se_b2 k r hk hr hy _ => exact hy ▸ vertKind_sEdge hr hk
    | a_g k r v hk hr hv hy _ => exact hy ▸ vertKind_vA hk hr hv
    | b1_g k r hk hr hy _ => exact hy ▸ vertKind_vB1 hk hr
    | b2_g k r hk hr hy _ => exact hy ▸ vertKind_vB2 hk hr
    | g_d1 k r hk hr hy _ => exact hy ▸ vertKind_vG hk hr (edge_getD_lt hb hk).1
    | g_d2 k r hk hr hy _ => exact hy ▸ vertKind_vG hk hr (edge_getD_lt hb hk).2.1
    | g_e r v hr hv hy _ => exact hy ▸ vertKind_vG (by omega) hr hv
    | e_tv r v hr hv hy _ => exact hy ▸ vertKind_vE hr hv
    | d1_te k r hk hr hy _ => exact hy ▸ vertKind_vD1 hk hr
    | d2_te k r hk hr hy _ => exact hy ▸ vertKind_vD2 hk hr
  have hk1 := hkind h1
  have hk2 := hkind h2
  cases h1 with
  | a_g k₁ r₁ v₁ hk₁ hr₁ hv₁ hy₁ hx₁ =>
    cases h2 with
    | a_g k₂ r₂ v₂ hk₂ hr₂ hv₂ hy₂ hx₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := vA_inj hr₁ hr₂ hv₁ hv₂ (hy₁.symm.trans hy₂)
      exact hx₁.trans hx₂.symm
    | _ => exfalso; rw [hk1] at hk2; simp only at hk2; cases hk2
  | b1_g k₁ r₁ hk₁ hr₁ hy₁ hx₁ =>
    cases h2 with
    | b1_g k₂ r₂ hk₂ hr₂ hy₂ hx₂ =>
      obtain ⟨rfl, rfl⟩ := vB1_inj hr₁ hr₂ (hy₁.symm.trans hy₂); exact hx₁.trans hx₂.symm
    | _ => exfalso; rw [hk1] at hk2; simp only at hk2; cases hk2
  | b2_g k₁ r₁ hk₁ hr₁ hy₁ hx₁ =>
    cases h2 with
    | b2_g k₂ r₂ hk₂ hr₂ hy₂ hx₂ =>
      obtain ⟨rfl, rfl⟩ := vB2_inj hr₁ hr₂ (hy₁.symm.trans hy₂); exact hx₁.trans hx₂.symm
    | _ => exfalso; rw [hk1] at hk2; simp only at hk2; cases hk2
  | e_tv r₁ v₁ hr₁ hv₁ hy₁ hx₁ =>
    cases h2 with
    | e_tv r₂ v₂ hr₂ hv₂ hy₂ hx₂ =>
      obtain ⟨_, rfl⟩ := vE_inj hv₁ hv₂ (hy₁.symm.trans hy₂); exact hx₁.trans hx₂.symm
    | _ => exfalso; rw [hk1] at hk2; simp only at hk2; cases hk2
  | d1_te k₁ r₁ hk₁ hr₁ hy₁ hx₁ =>
    cases h2 with
    | d1_te k₂ r₂ hk₂ hr₂ hy₂ hx₂ =>
      obtain ⟨rfl, rfl⟩ := vD1_inj hr₁ hr₂ (hy₁.symm.trans hy₂); exact hx₁.trans hx₂.symm
    | _ => exfalso; rw [hk1] at hk2; simp only at hk2; cases hk2
  | d2_te k₁ r₁ hk₁ hr₁ hy₁ hx₁ =>
    cases h2 with
    | d2_te k₂ r₂ hk₂ hr₂ hy₂ hx₂ =>
      obtain ⟨rfl, rfl⟩ := vD2_inj hr₁ hr₂ (hy₁.symm.trans hy₂); exact hx₁.trans hx₂.symm
    | _ => exfalso; rw [hk1] at hk2; simp only at hk2; cases hk2
  | _ => exfalso; simp only [hk1] at hsub; revert hsub; decide

private theorem colPreds_uniq {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ x, colK n es.length ≤ x → x < colBSink n es.length + colK n es.length →
      ∀ y₁ ∈ colPreds n es x, ∀ y₂ ∈ colPreds n es x, y₁ ≠ y₂ →
      ∀ x', x < x' → x' < colBSink n es.length + colK n es.length →
        y₂ ∉ colPreds n es x' := by
  intro x hx1 hx2 y₁ hy₁ y₂ hy₂ hne x' hxx' hx'2 hmem
  obtain ⟨ha2⟩ := colPreds_mem_arc hn hm hx1 hx2 hy₂
  obtain ⟨ha'⟩ := colPreds_mem_arc hn hm (by omega) hx'2 hmem
  have hsub : vertKind n es.length y₂ ∈ ({2, 3, 4, 6, 7, 8} : List (Fin 11)) := by
    obtain ⟨c, rfl⟩ := colVert_cover hn hm hx1 hx2
    cases c with
    | A k r v hk hr hv =>
      simp only [ColVert.val] at hy₁ hy₂; rw [colPreds_vA hk hr hv] at hy₁ hy₂
      split_ifs at hy₁ hy₂ <;> simp only [List.mem_singleton] at hy₁ hy₂ <;> omega
    | B1 k r hk hr =>
      simp only [ColVert.val] at hy₁ hy₂; rw [colPreds_vB1 hk hr] at hy₁ hy₂
      simp only [List.mem_singleton] at hy₁ hy₂; omega
    | B2 k r hk hr =>
      simp only [ColVert.val] at hy₁ hy₂; rw [colPreds_vB2 hk hr] at hy₁ hy₂
      simp only [List.mem_singleton] at hy₁ hy₂; omega
    | G k r v hk hr hv =>
      simp only [ColVert.val] at hy₁ hy₂; rw [colPreds_vG hk hr hv] at hy₁ hy₂
      split_ifs at hy₁ hy₂ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy₁ hy₂
      · rcases hy₂ with rfl | rfl
        · rw [vertKind_vA hk hr hv]; decide
        · rw [vertKind_vB1 hk hr]; decide
      · rcases hy₂ with rfl | rfl
        · rw [vertKind_vA hk hr hv]; decide
        · rw [vertKind_vB2 hk hr]; decide
      · omega
    | D1 k r hk hr =>
      simp only [ColVert.val] at hy₁ hy₂; rw [colPreds_vD1 hk hr] at hy₁ hy₂
      simp only [List.mem_singleton] at hy₁ hy₂; omega
    | D2 k r hk hr =>
      simp only [ColVert.val] at hy₁ hy₂; rw [colPreds_vD2 hk hr] at hy₁ hy₂
      simp only [List.mem_singleton] at hy₁ hy₂; omega
    | E r v hr hv =>
      simp only [ColVert.val] at hy₁ hy₂; rw [colPreds_vE hr hv] at hy₁ hy₂
      simp only [List.mem_singleton] at hy₁ hy₂; omega
    | TV v hv =>
      simp only [ColVert.val] at hy₂; rw [colPreds_tVtx hv] at hy₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy₂
      rcases hy₂ with rfl | rfl | rfl <;> (rw [vertKind_vE (by omega) hv]; decide)
    | TE r k hr hk =>
      simp only [ColVert.val] at hy₂; rw [colPreds_tEdge hr hk] at hy₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy₂
      rcases hy₂ with rfl | rfl
      · rw [vertKind_vD1 hk hr]; decide
      · rw [vertKind_vD2 hk hr]; decide
  have := colArc_sub_unique hm hb ha2 ha' hsub
  omega

private theorem pos_leaves {K bSink : ℕ} {preds : ℕ → List ℕ}
    {pos : Fin (bSink + K) → ℕ → Fin (bSink + K)}
    (hstep : ∀ i : Fin (bSink + K), i.val < K → ∀ t < bSink,
      pos i (t + 1) = pos i t ∨
        ((pos i t).val ∈ preds (K + t) ∧ (pos i (t + 1)).val = K + t))
    {i : Fin (bSink + K)} (hi : i.val < K) {t : ℕ} (ht : t ≤ bSink)
    (hne : pos i t ≠ pos i bSink) :
    ∃ s, t ≤ s ∧ s < bSink ∧ (pos i t).val ∈ preds (K + s) ∧
      (pos i (s + 1)).val = K + s := by
  have haux : ∀ d, t + d = bSink →
      ∃ s, t ≤ s ∧ s < bSink ∧ (pos i t).val ∈ preds (K + s) ∧
        (pos i (s + 1)).val = K + s := by
    intro d
    induction d generalizing t with
    | zero => intro hd; exfalso; exact hne (by rw [show t = bSink by omega])
    | succ d ih =>
      intro hd
      rcases hstep i hi t (by omega) with hsame | ⟨hpr, hmv⟩
      · obtain ⟨s, hs1, hs2, hpr, hmv⟩ := ih (by omega) (hsame ▸ hne) (by omega)
        exact ⟨s, by omega, hs2, hsame ▸ hpr, hmv⟩
      · exact ⟨t, le_rfl, by omega, hpr, hmv⟩
  exact haux (bSink - t) (by omega)

private theorem colInst_sound {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfeas : PermutationGenerationFeasible (colInst n es)) :
    ∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2 := by
  classical
  set m := es.length
  set K := colK n m
  set bs := colBSink n m
  have hlt : ∀ x, K ≤ x → x < bs + K → ∀ y ∈ colPreds n es x, y < x := fun x h1 h2 y hy =>
    let ⟨ha⟩ := colPreds_mem_arc hn hm h1 h2 hy; (colArc_lt_and_ns hm hb ha).1
  have hns : ∀ x, K ≤ x → x < bs + K → ∀ y ∈ colPreds n es x, y < bs := fun x h1 h2 y hy =>
    let ⟨ha⟩ := colPreds_mem_arc hn hm h1 h2 hy; (colArc_lt_and_ns hm hb ha).2
  have huniq := colPreds_uniq hn hm hb
  obtain ⟨pos, h0, hend, hstep, hdisj⟩ := gjmp_sound hlt hns huniq hfeas
  have hsink_stuck : ∀ (i : Fin (bs + K)), i.val < K → ∀ t ≤ bs,
      bs ≤ (pos i t).val → pos i bs = pos i t := by
    intro i hi t ht hge
    have haux : ∀ d, t + d ≤ bs → pos i (t + d) = pos i t := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        rcases hstep i hi (t + d) (by omega) with hsame | ⟨hpr, _⟩
        · exact hsame.trans hprev
        · exfalso; rw [hprev] at hpr
          have := hns (K + (t + d)) (by omega) (by omega) _ hpr; omega
    simpa [Nat.add_sub_of_le ht] using haux (bs - t) (by omega)
  have hstep_arc : ∀ {i : Fin (bs + K)} (hi : i.val < K) {t : ℕ} (ht : t ≤ bs)
      (hne : pos i t ≠ pos i bs),
      ∃ s, t ≤ s ∧ s < bs ∧ Nonempty (ColArc n es (pos i t).val (K + s)) ∧
        (pos i (s + 1)).val = K + s := by
    intro i hi t ht hne
    obtain ⟨s, hs1, hs2, hpr, hmv⟩ := pos_leaves hstep hi ht hne
    exact ⟨s, hs1, hs2, colPreds_mem_arc hn hm
      (by change colK n es.length ≤ colK n es.length + s; omega)
      (by change colK n es.length + s < colBSink n es.length + colK n es.length
          have : s < colBSink n es.length := hs2; omega) hpr, hmv⟩
  have hkind_arc : ∀ {y x : ℕ}, ColArc n es y x →
      (∀ v < n, y = sVtx v → ∃ r < 3, x = vA n m 0 r v) ∧
      (∀ k < m, ∀ r < 3, ∀ v < n, y = vA n m k r v → x = vG n m k r v) ∧
      (∀ k < m, ∀ r < 3, y = vB1 n m k r → x = vG n m k r (es.getD k (0, 0)).1) ∧
      (∀ k < m, ∀ r < 3, y = vB2 n m k r → x = vG n m k r (es.getD k (0, 0)).2) ∧
      (∀ k < m, ∀ r < 3, (y = vD1 n m k r ∨ y = vD2 n m k r) → x = tEdge n m r k) ∧
      (∀ r < 3, ∀ k < m, y = sEdge n m r k → x = vB1 n m k r ∨ x = vB2 n m k r) ∧
      (∀ k < m, ∀ r < 3, ∀ v < n, y = vG n m k r v →
        (k + 1 < m ∧ x = vA n m (k + 1) r v) ∨ x = vD1 n m k r ∨ x = vD2 n m k r ∨
          (k = m - 1 ∧ x = vE n m r v)) := by
    intro y x ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hy
      have hk0 : vertKind n m y = 0 := hy ▸ vertKind_sVtx hv
      cases ha with
      | sv_a r v' hr hv' hy' hx' =>
        have : v = v' := hy.symm.trans hy'; exact ⟨r, hr, this ▸ hx'⟩
      | g_a k r v' hk hr hv' hy' _ => rw [hy', vertKind_vG (by omega) hr hv'] at hk0; cases hk0
      | se_b1 k r hk hr hy' _ => rw [hy', vertKind_sEdge hr hk] at hk0; cases hk0
      | se_b2 k r hk hr hy' _ => rw [hy', vertKind_sEdge hr hk] at hk0; cases hk0
      | a_g k r v' hk hr hv' hy' _ => rw [hy', vertKind_vA hk hr hv'] at hk0; cases hk0
      | b1_g k r hk hr hy' _ => rw [hy', vertKind_vB1 hk hr] at hk0; cases hk0
      | b2_g k r hk hr hy' _ => rw [hy', vertKind_vB2 hk hr] at hk0; cases hk0
      | g_d1 k r hk hr hy' _ => rw [hy', vertKind_vG hk hr (edge_getD_lt hb hk).1] at hk0; cases hk0
      | g_d2 k r hk hr hy' _ =>
        rw [hy', vertKind_vG hk hr (edge_getD_lt hb hk).2.1] at hk0; cases hk0
      | g_e r v' hr hv' hy' _ => rw [hy', vertKind_vG (by omega) hr hv'] at hk0; cases hk0
      | e_tv r v' hr hv' hy' _ => rw [hy', vertKind_vE hr hv'] at hk0; cases hk0
      | d1_te k r hk hr hy' _ => rw [hy', vertKind_vD1 hk hr] at hk0; cases hk0
      | d2_te k r hk hr hy' _ => rw [hy', vertKind_vD2 hk hr] at hk0; cases hk0
    · intro k hk r hr v hv hy
      exact colArc_sub_unique hm hb ha (.a_g k r v hk hr hv hy rfl)
        (by rw [hy, vertKind_vA hk hr hv]; decide)
    · intro k hk r hr hy
      exact colArc_sub_unique hm hb ha (.b1_g k r hk hr hy rfl)
        (by rw [hy, vertKind_vB1 hk hr]; decide)
    · intro k hk r hr hy
      exact colArc_sub_unique hm hb ha (.b2_g k r hk hr hy rfl)
        (by rw [hy, vertKind_vB2 hk hr]; decide)
    · intro k hk r hr hy
      rcases hy with hy | hy
      · exact colArc_sub_unique hm hb ha (.d1_te k r hk hr hy rfl)
          (by rw [hy, vertKind_vD1 hk hr]; decide)
      · exact colArc_sub_unique hm hb ha (.d2_te k r hk hr hy rfl)
          (by rw [hy, vertKind_vD2 hk hr]; decide)
    · intro r hr k hk hy
      have hk1 : vertKind n m y = 1 := hy ▸ vertKind_sEdge hr hk
      cases ha with
      | se_b1 k' r' hk' hr' hy' hx' =>
        obtain ⟨rfl, rfl⟩ := sEdge_inj hk hk' (hy.symm.trans hy'); exact Or.inl hx'
      | se_b2 k' r' hk' hr' hy' hx' =>
        obtain ⟨rfl, rfl⟩ := sEdge_inj hk hk' (hy.symm.trans hy'); exact Or.inr hx'
      | sv_a r' v' hr' hv' hy' _ => rw [hy', vertKind_sVtx hv'] at hk1; cases hk1
      | g_a k' r' v' hk' hr' hv' hy' _ => rw [hy', vertKind_vG (by omega) hr' hv'] at hk1; cases hk1
      | a_g k' r' v' hk' hr' hv' hy' _ => rw [hy', vertKind_vA hk' hr' hv'] at hk1; cases hk1
      | b1_g k' r' hk' hr' hy' _ => rw [hy', vertKind_vB1 hk' hr'] at hk1; cases hk1
      | b2_g k' r' hk' hr' hy' _ => rw [hy', vertKind_vB2 hk' hr'] at hk1; cases hk1
      | g_d1 k' r' hk' hr' hy' _ =>
        rw [hy', vertKind_vG hk' hr' (edge_getD_lt hb hk').1] at hk1; cases hk1
      | g_d2 k' r' hk' hr' hy' _ =>
        rw [hy', vertKind_vG hk' hr' (edge_getD_lt hb hk').2.1] at hk1; cases hk1
      | g_e r' v' hr' hv' hy' _ => rw [hy', vertKind_vG (by omega) hr' hv'] at hk1; cases hk1
      | e_tv r' v' hr' hv' hy' _ => rw [hy', vertKind_vE hr' hv'] at hk1; cases hk1
      | d1_te k' r' hk' hr' hy' _ => rw [hy', vertKind_vD1 hk' hr'] at hk1; cases hk1
      | d2_te k' r' hk' hr' hy' _ => rw [hy', vertKind_vD2 hk' hr'] at hk1; cases hk1
    · intro k hk r hr v hv hy
      have hk5 : vertKind n m y = 5 := hy ▸ vertKind_vG hk hr hv
      cases ha with
      | g_a k' r' v' hk' hr' hv' hy' hx' =>
        obtain ⟨rfl, rfl, rfl⟩ := vG_inj hr hr' hv hv' (hy.symm.trans hy')
        exact Or.inl ⟨hk', hx'⟩
      | g_d1 k' r' hk' hr' hy' hx' =>
        obtain ⟨rfl, rfl, _⟩ := vG_inj hr hr' hv (edge_getD_lt hb hk').1 (hy.symm.trans hy')
        exact Or.inr (Or.inl hx')
      | g_d2 k' r' hk' hr' hy' hx' =>
        obtain ⟨rfl, rfl, _⟩ := vG_inj hr hr' hv (edge_getD_lt hb hk').2.1 (hy.symm.trans hy')
        exact Or.inr (Or.inr (Or.inl hx'))
      | g_e r' v' hr' hv' hy' hx' =>
        obtain ⟨hkm, rfl, rfl⟩ := vG_inj hr hr' hv hv' (hy.symm.trans hy')
        exact Or.inr (Or.inr (Or.inr ⟨hkm, hx'⟩))
      | sv_a r' v' hr' hv' hy' _ => rw [hy', vertKind_sVtx hv'] at hk5; cases hk5
      | se_b1 k' r' hk' hr' hy' _ => rw [hy', vertKind_sEdge hr' hk'] at hk5; cases hk5
      | se_b2 k' r' hk' hr' hy' _ => rw [hy', vertKind_sEdge hr' hk'] at hk5; cases hk5
      | a_g k' r' v' hk' hr' hv' hy' _ => rw [hy', vertKind_vA hk' hr' hv'] at hk5; cases hk5
      | b1_g k' r' hk' hr' hy' _ => rw [hy', vertKind_vB1 hk' hr'] at hk5; cases hk5
      | b2_g k' r' hk' hr' hy' _ => rw [hy', vertKind_vB2 hk' hr'] at hk5; cases hk5
      | e_tv r' v' hr' hv' hy' _ => rw [hy', vertKind_vE hr' hv'] at hk5; cases hk5
      | d1_te k' r' hk' hr' hy' _ => rw [hy', vertKind_vD1 hk' hr'] at hk5; cases hk5
      | d2_te k' r' hk' hr' hy' _ => rw [hy', vertKind_vD2 hk' hr'] at hk5; cases hk5
  have hlt_bs_layer : ∀ k < m, ∀ off < layerSz n, layerBase n m k + off < bs := by
    intro k hk off hoff
    have := (layer_in_range (n := n) (m := m) hk hoff).2
    simp only [bs, colBSink]; omega
  have hvtx_chain : ∀ v (hv : v < n), ∃ r < 3, ∀ k < m,
      ∃ t ≤ bs, (pos ⟨sVtx v, by simp [sVtx, K, colK]; omega⟩ t).val = vG n m k r v := by
    intro v hv
    let iv : Fin (bs + K) := ⟨sVtx v, by simp [sVtx, K, colK]; omega⟩
    have hiv : iv.val < K := by simp [iv, sVtx, K, colK]; omega
    have hv_end : (pos iv bs).val = tVtx n m v := by simpa [iv, sVtx, tVtx, bs] using hend iv hiv
    have hne_bs : ∀ t, (pos iv t).val < bs → pos iv t ≠ pos iv bs := fun t hlt heq => by
      have := congrArg Fin.val heq; rw [hv_end] at this; simp [tVtx, bs] at this; omega
    obtain ⟨s0, _, hs0, ⟨ha0⟩, hmv0⟩ := hstep_arc hiv (Nat.zero_le _)
      (hne_bs 0 (by rw [h0]; simp [iv, sVtx, bs, colBSink, colBEnd, colK]; omega))
    obtain ⟨r, hr, hx0⟩ := (hkind_arc ha0).1 v hv (by rw [h0])
    refine ⟨r, hr, ?_⟩
    have hvisitA : ∀ k < m, ∃ t ≤ bs, (pos iv t).val = vA n m k r v := by
      intro k
      induction k with
      | zero => intro _; exact ⟨s0 + 1, by omega, hmv0.trans hx0⟩
      | succ k ih =>
        intro hk1
        obtain ⟨tA, htA, hvA⟩ := ih (by omega)
        have hltA : vA n m k r v < bs := by
          have hrn := mul_add_lt_three hr hv
          simpa [vA, Nat.add_assoc] using hlt_bs_layer k (by omega) (r * n + v)
            (by unfold layerSz; omega)
        obtain ⟨sA, _, hsA, ⟨haA⟩, hmvA⟩ := hstep_arc hiv htA (hne_bs tA (hvA ▸ hltA))
        have hvG : (pos iv (sA + 1)).val = vG n m k r v :=
          hmvA.trans ((hkind_arc haA).2.1 k (by omega) r hr v hv hvA)
        have hltG : vG n m k r v < bs := by
          have hrn := mul_add_lt_three hr hv
          simpa [vG, Nat.add_assoc] using hlt_bs_layer k (by omega) (3 * n + 6 + (r * n + v))
            (by unfold layerSz; omega)
        obtain ⟨sG, _, hsG, ⟨haG⟩, hmvG⟩ := hstep_arc hiv (by omega) (hne_bs (sA + 1) (hvG ▸ hltG))
        rcases (hkind_arc haG).2.2.2.2.2.2 k (by omega) r hr v hv hvG with
          ⟨_, hxA'⟩ | hxD | hxD | ⟨hkm, _⟩
        · exact ⟨sG + 1, by omega, hmvG.trans hxA'⟩
        · exfalso
          have hvD : (pos iv (sG + 1)).val = vD1 n m k r := hmvG.trans hxD
          have hltD : vD1 n m k r < bs := by
            simpa [vD1, Nat.add_assoc] using hlt_bs_layer k (by omega) (6 * n + 6 + r)
              (by unfold layerSz; omega)
          obtain ⟨sD, _, hsD, ⟨haD⟩, hmvD⟩ := hstep_arc hiv (by omega)
            (hne_bs (sG + 1) (hvD ▸ hltD))
          have hvTE : (pos iv (sD + 1)).val = tEdge n m r k :=
            hmvD.trans ((hkind_arc haD).2.2.2.2.1 k (by omega) r hr (Or.inl hvD))
          have hval := congrArg Fin.val (hsink_stuck iv hiv (sD + 1) (by omega)
            (by rw [hvTE]; simp [tEdge, bs]; omega))
          rw [hv_end, hvTE] at hval; simp [tVtx, tEdge] at hval; omega
        · exfalso
          have hvD : (pos iv (sG + 1)).val = vD2 n m k r := hmvG.trans hxD
          have hltD : vD2 n m k r < bs := by
            simpa [vD2, Nat.add_assoc] using hlt_bs_layer k (by omega) (6 * n + 9 + r)
              (by unfold layerSz; omega)
          obtain ⟨sD, _, hsD, ⟨haD⟩, hmvD⟩ := hstep_arc hiv (by omega)
            (hne_bs (sG + 1) (hvD ▸ hltD))
          have hvTE : (pos iv (sD + 1)).val = tEdge n m r k :=
            hmvD.trans ((hkind_arc haD).2.2.2.2.1 k (by omega) r hr (Or.inr hvD))
          have hval := congrArg Fin.val (hsink_stuck iv hiv (sD + 1) (by omega)
            (by rw [hvTE]; simp [tEdge, bs]; omega))
          rw [hv_end, hvTE] at hval; simp [tVtx, tEdge] at hval; omega
        · omega
    intro k hk
    obtain ⟨tA, htA, hvA⟩ := hvisitA k hk
    have hltA : vA n m k r v < bs := by
      have hrn := mul_add_lt_three hr hv
      simpa [vA, Nat.add_assoc] using hlt_bs_layer k hk (r * n + v) (by unfold layerSz; omega)
    obtain ⟨sA, _, hsA, ⟨haA⟩, hmvA⟩ := hstep_arc hiv htA (hne_bs tA (hvA ▸ hltA))
    exact ⟨sA + 1, by omega, hmvA.trans ((hkind_arc haA).2.1 k hk r hr v hv hvA)⟩
  choose col hcol_lt hcol_visit using hvtx_chain
  refine ⟨fun v => if hv : v < n then ⟨col v hv, hcol_lt v hv⟩ else 0, ?_⟩
  intro e he
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
  have hget : es.getD k (0, 0) = e := by rw [List.getD_eq_getElem _ _ hk, hke]
  obtain ⟨hu, hv, huv⟩ := hb e he
  simp only [hu, hv, dite_true]
  intro hceq
  have hcol_eq : col e.1 hu = col e.2 hv := congrArg Fin.val hceq
  set r := col e.1 hu
  have hr : r < 3 := hcol_lt e.1 hu
  have hrm : r * m + k < 3 * m := mul_add_lt_three hr hk
  let ie : Fin (bs + K) := ⟨sEdge n m r k, by simp [sEdge, K, colK]; omega⟩
  have hie : ie.val < K := by simp [ie, sEdge, K, colK]; omega
  have he_end : (pos ie bs).val = tEdge n m r k := by
    simpa [ie, sEdge, tEdge, bs, Nat.add_assoc] using hend ie hie
  have hne_bs_e : ∀ t, (pos ie t).val < bs → pos ie t ≠ pos ie bs := fun t hlt heq => by
    have := congrArg Fin.val heq; rw [he_end] at this; simp [tEdge, bs] at this; omega
  obtain ⟨s0, _, hs0, ⟨ha0⟩, hmv0⟩ := hstep_arc hie (Nat.zero_le _)
    (hne_bs_e 0 (by rw [h0]; simp [ie, sEdge, bs, colBSink, colBEnd, colK]; omega))
  rcases (hkind_arc ha0).2.2.2.2.2.1 r hr k hk (by rw [h0]) with hxB1 | hxB2
  · have hvB : (pos ie (s0 + 1)).val = vB1 n m k r := hmv0.trans hxB1
    have hltB : vB1 n m k r < bs := by
      simpa [vB1, Nat.add_assoc] using hlt_bs_layer k hk (3 * n + r) (by unfold layerSz; omega)
    obtain ⟨s1, _, hs1, ⟨ha1⟩, hmv1⟩ := hstep_arc hie (by omega) (hne_bs_e (s0 + 1) (hvB ▸ hltB))
    have hvG : (pos ie (s1 + 1)).val = vG n m k r e.1 := by
      rw [hmv1, (hkind_arc ha1).2.2.1 k hk r hr hvB, hget]
    obtain ⟨tu, htu, hvu⟩ := hcol_visit e.1 hu k hk
    let iu : Fin (bs + K) := ⟨sVtx e.1, by simp [sVtx, K, colK]; omega⟩
    have hne_idx : ie ≠ iu := fun h => by
      have := congrArg Fin.val h; simp [ie, iu, sEdge, sVtx] at this; omega
    exact hdisj ie iu hie (by simp [iu, sVtx, K, colK]; omega) hne_idx
      (s1 + 1) (by omega) tu htu (Fin.ext (hvG.trans hvu.symm))
  · have hvB : (pos ie (s0 + 1)).val = vB2 n m k r := hmv0.trans hxB2
    have hltB : vB2 n m k r < bs := by
      simpa [vB2, Nat.add_assoc] using hlt_bs_layer k hk (3 * n + 3 + r) (by unfold layerSz; omega)
    obtain ⟨s1, _, hs1, ⟨ha1⟩, hmv1⟩ := hstep_arc hie (by omega) (hne_bs_e (s0 + 1) (hvB ▸ hltB))
    have hvG : (pos ie (s1 + 1)).val = vG n m k r e.2 := by
      rw [hmv1, (hkind_arc ha1).2.2.2.1 k hk r hr hvB, hget]
    obtain ⟨tv, htv, hvv⟩ := hcol_visit e.2 hv k hk
    rw [← hcol_eq] at hvv
    let iv : Fin (bs + K) := ⟨sVtx e.2, by simp [sVtx, K, colK]; omega⟩
    have hne_idx : ie ≠ iv := fun h => by
      have := congrArg Fin.val h; simp [ie, iv, sEdge, sVtx] at this; omega
    exact hdisj ie iv hie (by simp [iv, sVtx, K, colK]; omega) hne_idx
      (s1 + 1) (by omega) tv htv (Fin.ext (hvG.trans hvv.symm))

private def colActive (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ → Fin 3) (x : ℕ) : Option ℕ :=
  let m := es.length
  let K := colK n m
  let L := layerSz n
  let be := colBEnd n m
  let bs := colBSink n m
  if x < K then none
  else if x < be then
    let k := (x - K) / L
    let off := (x - K) % L
    let e := es.getD k (0, 0)
    if off < 3 * n then
      let r := off / n
      let v := off % n
      if r = (c v).val then some (if k = 0 then sVtx v else vG n m (k - 1) r v) else none
    else if off < 3 * n + 3 then
      let r := off - 3 * n
      if r ≠ (c e.1).val then some (sEdge n m r k) else none
    else if off < 3 * n + 6 then
      let r := off - (3 * n + 3)
      if r = (c e.1).val then some (sEdge n m r k) else none
    else if off < 6 * n + 6 then
      let d := off - (3 * n + 6)
      let r := d / n
      let v := d % n
      if r = (c v).val then some (vA n m k r v)
      else if v = e.1 then some (vB1 n m k r)
      else if v = e.2 ∧ r = (c e.1).val then some (vB2 n m k r)
      else none
    else if off < 6 * n + 9 then
      let r := off - (6 * n + 6)
      if r ≠ (c e.1).val then some (vG n m k r e.1) else none
    else
      let r := off - (6 * n + 9)
      if r = (c e.1).val then some (vG n m k r e.2) else none
  else if x < bs then
    let d := x - be
    let r := d / n
    let v := d % n
    if r = (c v).val then some (vG n m (m - 1) r v) else none
  else if x < bs + n then
    some (vE n m (c (x - bs)).val (x - bs))
  else if x < bs + K then
    let d := x - (bs + n)
    let r := d / m
    let k := d % m
    some (if r ≠ (c (es.getD k (0, 0)).1).val then vD1 n m k r else vD2 n m k r)
  else none

private theorem colActive_eval {n : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3} :
    (∀ {k r v}, k < es.length → r < 3 → v < n →
      colActive n es c (vA n es.length k r v) =
        if r = (c v).val then some (if k = 0 then sVtx v else vG n es.length (k - 1) r v)
        else none) ∧
    (∀ {k r}, k < es.length → r < 3 →
      colActive n es c (vB1 n es.length k r) =
        if r ≠ (c (es.getD k (0, 0)).1).val then some (sEdge n es.length r k) else none) ∧
    (∀ {k r}, k < es.length → r < 3 →
      colActive n es c (vB2 n es.length k r) =
        if r = (c (es.getD k (0, 0)).1).val then some (sEdge n es.length r k) else none) ∧
    (∀ {k r v}, k < es.length → r < 3 → v < n →
      colActive n es c (vG n es.length k r v) =
        if r = (c v).val then some (vA n es.length k r v)
        else if v = (es.getD k (0, 0)).1 then some (vB1 n es.length k r)
        else if v = (es.getD k (0, 0)).2 ∧ r = (c (es.getD k (0, 0)).1).val then
          some (vB2 n es.length k r)
        else none) ∧
    (∀ {k r}, k < es.length → r < 3 →
      colActive n es c (vD1 n es.length k r) =
        if r ≠ (c (es.getD k (0, 0)).1).val then some (vG n es.length k r (es.getD k (0, 0)).1)
        else none) ∧
    (∀ {k r}, k < es.length → r < 3 →
      colActive n es c (vD2 n es.length k r) =
        if r = (c (es.getD k (0, 0)).1).val then some (vG n es.length k r (es.getD k (0, 0)).2)
        else none) ∧
    (∀ {r v}, r < 3 → v < n →
      colActive n es c (vE n es.length r v) =
        if r = (c v).val then some (vG n es.length (es.length - 1) r v) else none) ∧
    (∀ {v}, v < n →
      colActive n es c (tVtx n es.length v) = some (vE n es.length (c v).val v)) ∧
    (∀ {r k}, r < 3 → k < es.length →
      colActive n es c (tEdge n es.length r k) =
        some (if r ≠ (c (es.getD k (0, 0)).1).val then vD1 n es.length k r
              else vD2 n es.length k r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k r v hk hr hv
    have hoff := mul_add_lt_three hr hv
    have hL : r * n + v < layerSz n := by unfold layerSz; omega
    have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
    have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
    have hdiv : (r * n + v) / n = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (r * n + v) % n = v := Nat.mul_add_mod_of_lt hv
    have heq : vA n es.length k r v = layerBase n es.length k + (r * n + v) := by
      simp [vA, Nat.add_assoc]
    unfold colActive
    simp only [heq, show ¬ layerBase n es.length k + (r * n + v) < colK n es.length by omega,
      hlt, ite_false, ite_true, hdm.1, hdm.2, hoff, hdiv, hmod]
  · intro k r hk hr
    have hL : 3 * n + r < layerSz n := by unfold layerSz; omega
    have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
    have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
    have heq : vB1 n es.length k r = layerBase n es.length k + (3 * n + r) := by
      simp [vB1, Nat.add_assoc]
    unfold colActive
    simp only [heq, show ¬ layerBase n es.length k + (3 * n + r) < colK n es.length by omega,
      hlt, hdm.1, hdm.2, show ¬ 3 * n + r < 3 * n by omega,
      show 3 * n + r < 3 * n + 3 by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
  · intro k r hk hr
    have hL : 3 * n + 3 + r < layerSz n := by unfold layerSz; omega
    have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
    have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
    have heq : vB2 n es.length k r = layerBase n es.length k + (3 * n + 3 + r) := by
      simp [vB2, Nat.add_assoc]
    unfold colActive
    simp only [heq, show ¬ layerBase n es.length k + (3 * n + 3 + r) < colK n es.length by omega,
      hlt, hdm.1, hdm.2, show ¬ 3 * n + 3 + r < 3 * n by omega,
      show ¬ 3 * n + 3 + r < 3 * n + 3 by omega, show 3 * n + 3 + r < 3 * n + 6 by omega,
      ite_false, ite_true, Nat.add_sub_cancel_left]
  · intro k r v hk hr hv
    have hrn := mul_add_lt_three hr hv
    have hL : 3 * n + 6 + (r * n + v) < layerSz n := by unfold layerSz; omega
    have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
    have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
    have hdiv : (r * n + v) / n = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (r * n + v) % n = v := Nat.mul_add_mod_of_lt hv
    have heq : vG n es.length k r v = layerBase n es.length k + (3 * n + 6 + (r * n + v)) := by
      simp [vG, Nat.add_assoc]
    unfold colActive
    simp only [heq,
      show ¬ layerBase n es.length k + (3 * n + 6 + (r * n + v)) < colK n es.length by omega,
      hlt, hdm.1, hdm.2, show ¬ 3 * n + 6 + (r * n + v) < 3 * n by omega,
      show ¬ 3 * n + 6 + (r * n + v) < 3 * n + 3 by omega,
      show ¬ 3 * n + 6 + (r * n + v) < 3 * n + 6 by omega,
      show 3 * n + 6 + (r * n + v) < 6 * n + 6 by omega,
      ite_false, ite_true, Nat.add_sub_cancel_left, hdiv, hmod]
  · intro k r hk hr
    have hL : 6 * n + 6 + r < layerSz n := by unfold layerSz; omega
    have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
    have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
    have heq : vD1 n es.length k r = layerBase n es.length k + (6 * n + 6 + r) := by
      simp [vD1, Nat.add_assoc]
    unfold colActive
    simp only [heq, show ¬ layerBase n es.length k + (6 * n + 6 + r) < colK n es.length by omega,
      hlt, hdm.1, hdm.2, show ¬ 6 * n + 6 + r < 3 * n by omega,
      show ¬ 6 * n + 6 + r < 3 * n + 3 by omega, show ¬ 6 * n + 6 + r < 3 * n + 6 by omega,
      show ¬ 6 * n + 6 + r < 6 * n + 6 by omega, show 6 * n + 6 + r < 6 * n + 9 by omega,
      ite_false, ite_true, Nat.add_sub_cancel_left]
  · intro k r hk hr
    have hL : 6 * n + 9 + r < layerSz n := by unfold layerSz; omega
    have ⟨hge, hlt⟩ := layer_in_range (n := n) (m := es.length) hk hL
    have hdm := div_mod_layer (n := n) (m := es.length) (k := k) hL
    have heq : vD2 n es.length k r = layerBase n es.length k + (6 * n + 9 + r) := by
      simp [vD2, Nat.add_assoc]
    unfold colActive
    simp only [heq, show ¬ layerBase n es.length k + (6 * n + 9 + r) < colK n es.length by omega,
      hlt, hdm.1, hdm.2, show ¬ 6 * n + 9 + r < 3 * n by omega,
      show ¬ 6 * n + 9 + r < 3 * n + 3 by omega, show ¬ 6 * n + 9 + r < 3 * n + 6 by omega,
      show ¬ 6 * n + 9 + r < 6 * n + 6 by omega, show ¬ 6 * n + 9 + r < 6 * n + 9 by omega,
      ite_false, ite_true, Nat.add_sub_cancel_left]
  · intro r v hr hv
    have hrn := mul_add_lt_three hr hv
    have hdiv : (r * n + v) / n = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (r * n + v) % n = v := Nat.mul_add_mod_of_lt hv
    unfold colActive
    simp only [vE, show ¬ colBEnd n es.length + r * n + v < colK n es.length by
        simp [colBEnd]; omega,
      show ¬ colBEnd n es.length + r * n + v < colBEnd n es.length by omega,
      show colBEnd n es.length + r * n + v < colBSink n es.length by simp [colBSink]; omega,
      ite_false, ite_true,
      show colBEnd n es.length + r * n + v - colBEnd n es.length = r * n + v by omega,
      hdiv, hmod]
  · intro v hv
    unfold colActive
    simp only [tVtx,
      show ¬ colBSink n es.length + v < colK n es.length by simp [colBSink, colBEnd]; omega,
      show ¬ colBSink n es.length + v < colBEnd n es.length by simp [colBSink]; omega,
      show ¬ colBSink n es.length + v < colBSink n es.length by omega,
      show colBSink n es.length + v < colBSink n es.length + n by omega,
      ite_false, ite_true, Nat.add_sub_cancel_left]
  · intro r k hr hk
    have hrm := mul_add_lt_three hr hk
    have hdiv : (r * es.length + k) / es.length = r := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (r * es.length + k) % es.length = k := Nat.mul_add_mod_of_lt hk
    unfold colActive
    simp only [tEdge,
      show ¬ colBSink n es.length + n + r * es.length + k < colK n es.length by
        simp [colBSink, colBEnd]; omega,
      show ¬ colBSink n es.length + n + r * es.length + k < colBEnd n es.length by
        simp [colBSink]; omega,
      show ¬ colBSink n es.length + n + r * es.length + k < colBSink n es.length by omega,
      show ¬ colBSink n es.length + n + r * es.length + k < colBSink n es.length + n by omega,
      show colBSink n es.length + n + r * es.length + k <
        colBSink n es.length + colK n es.length by simp [colK]; omega,
      ite_false, ite_true,
      show colBSink n es.length + n + r * es.length + k - (colBSink n es.length + n) =
        r * es.length + k by omega,
      hdiv, hmod]

private theorem colInst_complete {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {c : ℕ → Fin 3} (hc : ∀ e ∈ es, c e.1 ≠ c e.2) :
    PermutationGenerationFeasible (colInst n es) := by
  have hev := colActive_eval (n := n) (es := es) (c := c)
  have hlt : ∀ x, colK n es.length ≤ x → x < colBSink n es.length + colK n es.length →
      ∀ y ∈ colPreds n es x, y < x := fun x h1 h2 y hy =>
    let ⟨ha⟩ := colPreds_mem_arc hn hm h1 h2 hy; (colArc_lt_and_ns hm hb ha).1
  have hact_mem : ∀ x, colK n es.length ≤ x → x < colBSink n es.length + colK n es.length →
      ∀ y, colActive n es c x = some y → y ∈ colPreds n es x := by
    intro x hx1 hx2 y hact
    obtain ⟨cv, rfl⟩ := colVert_cover hn hm hx1 hx2
    cases cv with
    | A k r v hk hr hv =>
      simp only [ColVert.val] at hact ⊢; rw [hev.1 hk hr hv] at hact; rw [colPreds_vA hk hr hv]
      by_cases hcr : r = (c v).val
      · simp only [hcr, ite_true, Option.some.injEq] at hact; subst hact; split_ifs <;> simp [hcr]
      · simp [hcr] at hact
    | B1 k r hk hr =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.1 hk hr] at hact; rw [colPreds_vB1 hk hr]
      split_ifs at hact; simp only [Option.some.injEq] at hact; subst hact; simp
    | B2 k r hk hr =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.2.1 hk hr] at hact; rw [colPreds_vB2 hk hr]
      split_ifs at hact; simp only [Option.some.injEq] at hact; subst hact; simp
    | G k r v hk hr hv =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.2.2.1 hk hr hv] at hact
      rw [colPreds_vG hk hr hv]
      split_ifs at hact with h1 h2 h3
      · simp only [Option.some.injEq] at hact; subst hact; split_ifs <;> simp
      · simp only [Option.some.injEq] at hact; subst hact; simp [h2]
      · simp only [Option.some.injEq] at hact; subst hact; split_ifs <;> simp_all
    | D1 k r hk hr =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.2.2.2.1 hk hr] at hact; rw [colPreds_vD1 hk hr]
      split_ifs at hact; simp only [Option.some.injEq] at hact; subst hact; simp
    | D2 k r hk hr =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.2.2.2.2.1 hk hr] at hact
      rw [colPreds_vD2 hk hr]
      split_ifs at hact; simp only [Option.some.injEq] at hact; subst hact; simp
    | E r v hr hv =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.2.2.2.2.2.1 hr hv] at hact
      rw [colPreds_vE hr hv]
      split_ifs at hact; simp only [Option.some.injEq] at hact; subst hact; simp
    | TV v hv =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.2.2.2.2.2.2.1 hv] at hact
      rw [colPreds_tVtx hv]
      simp only [Option.some.injEq] at hact; subst hact
      have : (c v).val = 0 ∨ (c v).val = 1 ∨ (c v).val = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    | TE r k hr hk =>
      simp only [ColVert.val] at hact ⊢; rw [hev.2.2.2.2.2.2.2.2 hr hk] at hact
      rw [colPreds_tEdge hr hk]; simp only [Option.some.injEq] at hact; subst hact
      split_ifs <;> simp
  -- `colActive` is injective on `some`: no two vertices share the same active predecessor.
  have hact_inj : ∀ x₁ x₂ y, colK n es.length ≤ x₁ → x₁ < colBSink n es.length + colK n es.length →
      colK n es.length ≤ x₂ → x₂ < colBSink n es.length + colK n es.length →
      colActive n es c x₁ = some y → colActive n es c x₂ = some y → x₁ = x₂ := by
    intro x₁ x₂ y h1a h1b h2a h2b ha1 ha2
    have hm1 := hact_mem x₁ h1a h1b y ha1
    have hm2 := hact_mem x₂ h2a h2b y ha2
    obtain ⟨arc1⟩ := colPreds_mem_arc hn hm h1a h1b hm1
    obtain ⟨arc2⟩ := colPreds_mem_arc hn hm h2a h2b hm2
    by_cases hsub : vertKind n es.length y ∈ ({2, 3, 4, 6, 7, 8} : List (Fin 11))
    · exact colArc_sub_unique hm hb arc1 arc2 hsub
    · -- Remaining kinds for `y`: 0 (`sVtx`), 1 (`sEdge`), 5 (`vG`).
      have hprop : ∀ k < es.length, c (es.getD k (0, 0)).1 ≠ c (es.getD k (0, 0)).2 := by
        intro k hk
        have hmem : es.getD k (0, 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        exact hc _ hmem
      -- Show `x` is uniquely determined from `y` and `colActive` for kinds 0, 1, 5.
      have huniq_k0 : ∀ {v x : ℕ}, v < n → colK n es.length ≤ x →
          x < colBSink n es.length + colK n es.length → colActive n es c x = some (sVtx v) →
          x = vA n es.length 0 (c v).val v := by
        intro v x hv hxa hxb ha
        obtain ⟨arc⟩ := colPreds_mem_arc hn hm hxa hxb (hact_mem x hxa hxb _ ha)
        have hk0 : vertKind n es.length (sVtx v) = 0 := vertKind_sVtx hv
        cases arc with
        | sv_a r v' hr hv' hy hx =>
          have : v = v' := hy; subst this
          rw [hx, hev.1 hm hr hv] at ha
          by_cases hcr : r = (c v).val
          · exact hx.trans (by rw [hcr])
          · simp [hcr] at ha
        | g_a k r v' hk hr hv' hy _ => rw [hy, vertKind_vG (by omega) hr hv'] at hk0; cases hk0
        | se_b1 k r hk hr hy _ => rw [hy, vertKind_sEdge hr hk] at hk0; cases hk0
        | se_b2 k r hk hr hy _ => rw [hy, vertKind_sEdge hr hk] at hk0; cases hk0
        | a_g k r v' hk hr hv' hy _ => rw [hy, vertKind_vA hk hr hv'] at hk0; cases hk0
        | b1_g k r hk hr hy _ => rw [hy, vertKind_vB1 hk hr] at hk0; cases hk0
        | b2_g k r hk hr hy _ => rw [hy, vertKind_vB2 hk hr] at hk0; cases hk0
        | g_d1 k r hk hr hy _ =>
          rw [hy, vertKind_vG hk hr (edge_getD_lt hb hk).1] at hk0; cases hk0
        | g_d2 k r hk hr hy _ =>
          rw [hy, vertKind_vG hk hr (edge_getD_lt hb hk).2.1] at hk0; cases hk0
        | g_e r v' hr hv' hy _ => rw [hy, vertKind_vG (by omega) hr hv'] at hk0; cases hk0
        | e_tv r v' hr hv' hy _ => rw [hy, vertKind_vE hr hv'] at hk0; cases hk0
        | d1_te k r hk hr hy _ => rw [hy, vertKind_vD1 hk hr] at hk0; cases hk0
        | d2_te k r hk hr hy _ => rw [hy, vertKind_vD2 hk hr] at hk0; cases hk0
      have huniq_k1 : ∀ {r k x : ℕ}, r < 3 → k < es.length → colK n es.length ≤ x →
          x < colBSink n es.length + colK n es.length →
          colActive n es c x = some (sEdge n es.length r k) →
          x = if r ≠ (c (es.getD k (0, 0)).1).val then vB1 n es.length k r
              else vB2 n es.length k r := by
        intro r k x hr hk hxa hxb ha
        obtain ⟨arc⟩ := colPreds_mem_arc hn hm hxa hxb (hact_mem x hxa hxb _ ha)
        have hk1 : vertKind n es.length (sEdge n es.length r k) = 1 := vertKind_sEdge hr hk
        cases arc with
        | se_b1 k' r' hk' hr' hy hx =>
          obtain ⟨rfl, rfl⟩ := sEdge_inj hk hk' hy
          rw [hx, hev.2.1 hk hr] at ha
          by_cases hcr : r = (c (es.getD k (0, 0)).1).val
          · simp only [hcr, ne_eq, not_true_eq_false, ite_false] at ha; cases ha
          · simp only [hx, hcr, ne_eq, not_false_eq_true, ite_true]
        | se_b2 k' r' hk' hr' hy hx =>
          obtain ⟨rfl, rfl⟩ := sEdge_inj hk hk' hy
          rw [hx, hev.2.2.1 hk hr] at ha
          by_cases hcr : r = (c (es.getD k (0, 0)).1).val
          · simp only [hx, hcr, ne_eq, not_true_eq_false, ite_false]
          · simp only [hcr, ite_false] at ha; cases ha
        | sv_a r' v' hr' hv' hy _ => rw [hy, vertKind_sVtx hv'] at hk1; cases hk1
        | g_a k' r' v' hk' hr' hv' hy _ => rw [hy, vertKind_vG (by omega) hr' hv'] at hk1; cases hk1
        | a_g k' r' v' hk' hr' hv' hy _ => rw [hy, vertKind_vA hk' hr' hv'] at hk1; cases hk1
        | b1_g k' r' hk' hr' hy _ => rw [hy, vertKind_vB1 hk' hr'] at hk1; cases hk1
        | b2_g k' r' hk' hr' hy _ => rw [hy, vertKind_vB2 hk' hr'] at hk1; cases hk1
        | g_d1 k' r' hk' hr' hy _ =>
          rw [hy, vertKind_vG hk' hr' (edge_getD_lt hb hk').1] at hk1; cases hk1
        | g_d2 k' r' hk' hr' hy _ =>
          rw [hy, vertKind_vG hk' hr' (edge_getD_lt hb hk').2.1] at hk1; cases hk1
        | g_e r' v' hr' hv' hy _ => rw [hy, vertKind_vG (by omega) hr' hv'] at hk1; cases hk1
        | e_tv r' v' hr' hv' hy _ => rw [hy, vertKind_vE hr' hv'] at hk1; cases hk1
        | d1_te k' r' hk' hr' hy _ => rw [hy, vertKind_vD1 hk' hr'] at hk1; cases hk1
        | d2_te k' r' hk' hr' hy _ => rw [hy, vertKind_vD2 hk' hr'] at hk1; cases hk1
      have huniq_k5 : ∀ {k r v x : ℕ}, k < es.length → r < 3 → v < n → colK n es.length ≤ x →
          x < colBSink n es.length + colK n es.length →
          colActive n es c x = some (vG n es.length k r v) →
          x = if r = (c v).val then
                if k + 1 < es.length then vA n es.length (k + 1) r v else vE n es.length r v
              else if r ≠ (c (es.getD k (0, 0)).1).val then vD1 n es.length k r
              else vD2 n es.length k r := by
        intro k r v x hk hr hv hxa hxb ha
        obtain ⟨arc⟩ := colPreds_mem_arc hn hm hxa hxb (hact_mem x hxa hxb _ ha)
        have hk5 : vertKind n es.length (vG n es.length k r v) = 5 := vertKind_vG hk hr hv
        cases arc with
        | g_a k' r' v' hk' hr' hv' hy hx =>
          obtain ⟨rfl, rfl, rfl⟩ := vG_inj hr hr' hv hv' hy
          rw [hx, hev.1 hk' hr hv] at ha
          by_cases hcr : r = (c v).val
          · simp [hx, hcr, hk']
          · simp [hcr] at ha
        | g_e r' v' hr' hv' hy hx =>
          obtain ⟨hkm, rfl, rfl⟩ := vG_inj hr hr' hv hv' hy
          rw [hx, hev.2.2.2.2.2.2.1 hr hv] at ha
          by_cases hcr : r = (c v).val
          · simp [hx, hcr, show ¬ k + 1 < es.length by omega]
          · simp [hcr] at ha
        | g_d1 k' r' hk' hr' hy hx =>
          obtain ⟨rfl, rfl, hve⟩ := vG_inj hr hr' hv (edge_getD_lt hb hk').1 hy
          rw [hx, hev.2.2.2.2.1 hk hr] at ha
          by_cases hcr : r = (c (es.getD k (0, 0)).1).val
          · simp only [hcr, ne_eq, not_true_eq_false, ite_false] at ha; cases ha
          · have hne : r ≠ (c v).val := hve ▸ hcr
            simp only [hx, hne, hcr, ne_eq, not_false_eq_true, ite_false, ite_true]
        | g_d2 k' r' hk' hr' hy hx =>
          obtain ⟨rfl, rfl, hve⟩ := vG_inj hr hr' hv (edge_getD_lt hb hk').2.1 hy
          rw [hx, hev.2.2.2.2.2.1 hk hr] at ha
          by_cases hcr : r = (c (es.getD k (0, 0)).1).val
          · have hne : r ≠ (c v).val := fun h =>
              hprop k hk (Fin.ext (by rw [← hcr, h, hve]))
            simp only [hx, hne, ite_false]
            simp only [hcr, ne_eq, not_true_eq_false, ite_false]
          · simp only [hcr, ite_false] at ha; cases ha
        | sv_a r' v' hr' hv' hy _ => rw [hy, vertKind_sVtx hv'] at hk5; cases hk5
        | se_b1 k' r' hk' hr' hy _ => rw [hy, vertKind_sEdge hr' hk'] at hk5; cases hk5
        | se_b2 k' r' hk' hr' hy _ => rw [hy, vertKind_sEdge hr' hk'] at hk5; cases hk5
        | a_g k' r' v' hk' hr' hv' hy _ => rw [hy, vertKind_vA hk' hr' hv'] at hk5; cases hk5
        | b1_g k' r' hk' hr' hy _ => rw [hy, vertKind_vB1 hk' hr'] at hk5; cases hk5
        | b2_g k' r' hk' hr' hy _ => rw [hy, vertKind_vB2 hk' hr'] at hk5; cases hk5
        | e_tv r' v' hr' hv' hy _ => rw [hy, vertKind_vE hr' hv'] at hk5; cases hk5
        | d1_te k' r' hk' hr' hy _ => rw [hy, vertKind_vD1 hk' hr'] at hk5; cases hk5
        | d2_te k' r' hk' hr' hy _ => rw [hy, vertKind_vD2 hk' hr'] at hk5; cases hk5
      cases arc1 with
      | sv_a r v hr hv hy _ =>
        exact (huniq_k0 hv h1a h1b (hy ▸ ha1)).trans (huniq_k0 hv h2a h2b (hy ▸ ha2)).symm
      | se_b1 k r hk hr hy _ =>
        exact (huniq_k1 hr hk h1a h1b (hy ▸ ha1)).trans (huniq_k1 hr hk h2a h2b (hy ▸ ha2)).symm
      | se_b2 k r hk hr hy _ =>
        exact (huniq_k1 hr hk h1a h1b (hy ▸ ha1)).trans (huniq_k1 hr hk h2a h2b (hy ▸ ha2)).symm
      | g_a k r v hk hr hv hy _ =>
        exact (huniq_k5 (by omega) hr hv h1a h1b (hy ▸ ha1)).trans
          (huniq_k5 (by omega) hr hv h2a h2b (hy ▸ ha2)).symm
      | g_d1 k r hk hr hy _ =>
        exact (huniq_k5 hk hr (edge_getD_lt hb hk).1 h1a h1b (hy ▸ ha1)).trans
          (huniq_k5 hk hr (edge_getD_lt hb hk).1 h2a h2b (hy ▸ ha2)).symm
      | g_d2 k r hk hr hy _ =>
        exact (huniq_k5 hk hr (edge_getD_lt hb hk).2.1 h1a h1b (hy ▸ ha1)).trans
          (huniq_k5 hk hr (edge_getD_lt hb hk).2.1 h2a h2b (hy ▸ ha2)).symm
      | g_e r v hr hv hy _ =>
        exact (huniq_k5 (by omega) hr hv h1a h1b (hy ▸ ha1)).trans
          (huniq_k5 (by omega) hr hv h2a h2b (hy ▸ ha2)).symm
      | a_g k r v hk hr hv hy _ => exact absurd (by rw [hy, vertKind_vA hk hr hv]; decide) hsub
      | b1_g k r hk hr hy _ => exact absurd (by rw [hy, vertKind_vB1 hk hr]; decide) hsub
      | b2_g k r hk hr hy _ => exact absurd (by rw [hy, vertKind_vB2 hk hr]; decide) hsub
      | d1_te k r hk hr hy _ => exact absurd (by rw [hy, vertKind_vD1 hk hr]; decide) hsub
      | d2_te k r hk hr hy _ => exact absurd (by rw [hy, vertKind_vD2 hk hr]; decide) hsub
      | e_tv r v hr hv hy _ => exact absurd (by rw [hy, vertKind_vE hr hv]; decide) hsub
  -- From a valid active path with head `i` and last `bs + i`, `h_uniq` follows from `hact_inj`.
  have huniq_of_path : ∀ {i : ℕ} {path : List ℕ},
      path.getLast? = some (colBSink n es.length + i) →
      (∀ z ∈ path, z < colBSink n es.length + colK n es.length) →
      (∀ a b, (a, b) ∈ path.zip path.tail →
        colK n es.length ≤ b ∧ colActive n es c b = some a) →
      ∀ z ∈ path, ∀ x, colK n es.length ≤ x → x < colBSink n es.length + colK n es.length →
        colActive n es c x = some z → x ∈ path := by
    intro i path hlast hbd hconsec z hz x hx1 hx2 hact
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    by_cases hlast_idx : j = path.length - 1
    · exfalso
      have hlast_eq : path[j] = colBSink n es.length + i := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hlast
        subst hlast_idx; exact hlast
      obtain ⟨arc⟩ := colPreds_mem_arc hn hm hx1 hx2 (hact_mem x hx1 hx2 _ hact)
      have := (colArc_lt_and_ns hm hb arc).2
      omega
    · have hj1 : j + 1 < path.length := by omega
      have hpair : (path[j], path[j + 1]) ∈ path.zip path.tail := by
        have hlen_tail : path.tail.length = path.length - 1 := List.length_tail
        have hzip_len : (path.zip path.tail).length = path.length - 1 := by
          simp [List.length_zip, hlen_tail]
        have hjlt : j < (path.zip path.tail).length := by omega
        have hget : (path.zip path.tail)[j]'hjlt = (path[j], path[j + 1]) := by
          rw [List.getElem_zip, List.getElem_tail]
        rw [← hget]
        exact List.getElem_mem hjlt
      obtain ⟨hb1, hb2⟩ := hconsec _ _ hpair
      have hbd1 := hbd _ (List.getElem_mem hj1)
      have heq := hact_inj x path[j + 1] path[j] hx1 hx2 hb1 hbd1 hact hb2
      rw [heq]
      exact List.getElem_mem hj1
  refine gjmp_complete hlt (colActive n es c) hact_mem ?_
  intro i hi
  by_cases hiv : i < n
  · -- Vertex path for `v = i` with color `r = (c i).val`.
    let r := (c i).val
    have hr : r < 3 := (c i).isLt
    let mid : List ℕ := (List.range es.length).flatMap fun k =>
      [vA n es.length k r i, vG n es.length k r i]
    let path : List ℕ := sVtx i :: (mid ++ [vE n es.length r i, tVtx n es.length i])
    have hmid_mem : ∀ z ∈ mid,
        ∃ k < es.length, z = vA n es.length k r i ∨ z = vG n es.length k r i := by
      intro z hz
      simp only [mid, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz
    have hmid_lt_vE : ∀ z ∈ mid, z < vE n es.length r i := by
      intro z hz
      obtain ⟨k, hk, rfl | rfl⟩ := hmid_mem z hz
      · have hrn := mul_add_lt_three hr hiv
        have := (layer_in_range (n := n) (m := es.length) hk (off := r * n + i)
          (by unfold layerSz; omega)).2
        simp only [vA, vE, Nat.add_assoc] at this ⊢; omega
      · have hrn := mul_add_lt_three hr hiv
        have := (layer_in_range (n := n) (m := es.length) hk (off := 3 * n + 6 + (r * n + i))
          (by unfold layerSz; omega)).2
        simp only [vG, vE, Nat.add_assoc] at this ⊢; omega
    have hmid_ge_K : ∀ z ∈ mid, colK n es.length ≤ z := by
      intro z hz
      obtain ⟨k, _, rfl | rfl⟩ := hmid_mem z hz <;> (simp [vA, vG, layerBase]; omega)
    have hmid_pw : mid.Pairwise (· < ·) := by
      have hgen : ∀ l : ℕ, ((List.range l).flatMap fun k =>
          [vA n es.length k r i, vG n es.length k r i]).Pairwise (· < ·) := by
        intro l
        induction l with
        | zero => simp
        | succ l ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
          refine ⟨ih, by simp [vA, vG]; omega, ?_⟩
          intro a ha b hb
          simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false] at ha hb
          obtain ⟨k, hk, rfl | rfl⟩ := ha
          · have hrn := mul_add_lt_three hr hiv
            have h1 : vA n es.length k r i < layerBase n es.length l := by
              have hle := layerBase_mono (n := n) (m := es.length) (a := k + 1) (b := l) hk
              rw [layerBase_succ] at hle; simp only [vA, layerSz] at hle ⊢; omega
            have h2a : layerBase n es.length l ≤ vA n es.length l r i := by simp only [vA]; omega
            have h2g : layerBase n es.length l ≤ vG n es.length l r i := by simp only [vG]; omega
            rcases hb with rfl | rfl <;> omega
          · have hrn := mul_add_lt_three hr hiv
            have h1 : vG n es.length k r i < layerBase n es.length l := by
              have hle := layerBase_mono (n := n) (m := es.length) (a := k + 1) (b := l) hk
              rw [layerBase_succ] at hle; simp only [vG, layerSz] at hle ⊢; omega
            have h2a : layerBase n es.length l ≤ vA n es.length l r i := by simp only [vA]; omega
            have h2g : layerBase n es.length l ≤ vG n es.length l r i := by simp only [vG]; omega
            rcases hb with rfl | rfl <;> omega
      exact hgen es.length
    have hvE_lt_tV : vE n es.length r i < tVtx n es.length i := by
      have hrn := mul_add_lt_three hr hiv
      simp [vE, tVtx, colBSink]; omega
    have hpw : path.Pairwise (· < ·) := by
      simp only [path, List.pairwise_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨?_, ?_⟩
      · intro z hz
        have hiK : sVtx i < colK n es.length := by simp [sVtx, colK]; omega
        rcases hz with hz | rfl | rfl
        · have := hmid_ge_K z hz; omega
        · simp [vE, colBEnd]; omega
        · simp [tVtx, colBSink, colBEnd]; omega
      · rw [List.pairwise_append]
        refine ⟨hmid_pw, by simp [hvE_lt_tV], ?_⟩
        intro a ha b hb
        have hltE := hmid_lt_vE a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> omega
    have hbd : ∀ z ∈ path, z = i ∨
        (colK n es.length ≤ z ∧ z < colBSink n es.length + colK n es.length) := by
      intro z hz
      simp only [path, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hz | rfl | rfl
      · exact Or.inl rfl
      · right
        have h1 := hmid_ge_K z hz
        have h2 := hmid_lt_vE z hz
        have h3 : vE n es.length r i < colBSink n es.length := by
          have := mul_add_lt_three hr hiv; simp [vE, colBSink]; omega
        omega
      · right
        have := mul_add_lt_three hr hiv
        exact ⟨by simp [vE, colBEnd]; omega, by simp [vE, colBSink]; omega⟩
      · right
        exact ⟨by simp [tVtx, colBSink, colBEnd]; omega, by simp [tVtx, colK]; omega⟩
    have hlast : path.getLast? = some (colBSink n es.length + i) := by
      have hne : mid ++ [vE n es.length r i, tVtx n es.length i] ≠ [] := by simp
      change (sVtx i :: (mid ++ [vE n es.length r i, tVtx n es.length i])).getLast? = _
      rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_append_of_ne_nil mid (by simp)]
      simp [tVtx]
    have hmem_zip_ext : ∀ (L : List ℕ) (last x y a b : ℕ),
        L.getLast? = some last →
        (a, b) ∈ (L ++ [x, y]).zip (L ++ [x, y]).tail →
        (a, b) ∈ L.zip L.tail ∨ (a = last ∧ b = x) ∨ (a = x ∧ b = y) := by
      intro L last x y a b hL hmem
      cases L with
      | nil => simp at hL
      | cons u us =>
        induction us generalizing u with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hL; subst hL
          simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons,
            List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hmem
          rcases hmem with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        | cons v vs ihs =>
          simp only [List.cons_append, List.tail_cons, List.zip_cons_cons,
            List.mem_cons, Prod.mk.injEq] at hmem ⊢
          rcases hmem with ⟨rfl, rfl⟩ | hmem
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · have hL' : (v :: vs).getLast? = some last := by
              simpa [List.getLast?_cons_cons] using hL
            rcases ihs v hL' hmem with h | h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
    have hconsec : ∀ a b, (a, b) ∈ path.zip path.tail →
        colK n es.length ≤ b ∧ colActive n es c b = some a := by
      have hmid_zip : ∀ (l : ℕ) (hl : l ≤ es.length) (hlpos : 0 < l),
          let seg := (List.range l).flatMap fun k => [vA n es.length k r i, vG n es.length k r i]
          (sVtx i :: seg).getLast? = some (vG n es.length (l - 1) r i) ∧
          ∀ a b, (a, b) ∈ (sVtx i :: seg).zip (sVtx i :: seg).tail →
            colK n es.length ≤ b ∧ colActive n es c b = some a := by
        intro l
        induction l with
        | zero => intro _ h0; omega
        | succ l ih =>
          intro hl _
          by_cases hl0 : l = 0
          · subst hl0
            have hr1 : List.range 1 = [0] := rfl
            refine ⟨by simp [hr1], ?_⟩
            intro a b hab
            rw [hr1, List.flatMap_singleton] at hab
            simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨by simp [vA, layerBase]; omega,
                by rw [hev.1 (by omega) hr hiv]; simp only [r, ↓reduceIte]; rfl⟩
            · exact ⟨by simp [vG, layerBase]; omega,
                by rw [hev.2.2.2.1 (by omega) hr hiv]; simp only [r, ↓reduceIte]⟩
          · obtain ⟨hlast_l, hzip_l⟩ := ih (by omega) (by omega)
            set seg_l := (List.range l).flatMap fun k =>
              [vA n es.length k r i, vG n es.length k r i]
            have hseg_eq : sVtx i :: (List.range (l + 1)).flatMap
                (fun k => [vA n es.length k r i, vG n es.length k r i]) =
                (sVtx i :: seg_l) ++ [vA n es.length l r i, vG n es.length l r i] := by
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.cons_append]
            refine ⟨by
                rw [hseg_eq, List.getLast?_append_of_ne_nil _ (by simp)]
                simp, ?_⟩
            intro a b hab
            rw [hseg_eq] at hab
            rcases hmem_zip_ext (sVtx i :: seg_l) (vG n es.length (l - 1) r i)
                (vA n es.length l r i) (vG n es.length l r i) a b hlast_l hab with
              h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzip_l a b h
            · exact ⟨by simp [vA, layerBase]; omega,
                by rw [hev.1 (by omega) hr hiv]; simp [r, hl0]⟩
            · exact ⟨by simp [vG, layerBase]; omega,
                by rw [hev.2.2.2.1 (by omega) hr hiv]; simp [r]⟩
      obtain ⟨hlast_m, hzip_m⟩ := hmid_zip es.length le_rfl hm
      have hpath_eq : path = (sVtx i :: mid) ++ [vE n es.length r i, tVtx n es.length i] := by
        simp [path]
      intro a b hab
      rw [hpath_eq] at hab
      rcases hmem_zip_ext (sVtx i :: mid) (vG n es.length (es.length - 1) r i)
          (vE n es.length r i) (tVtx n es.length i) a b hlast_m hab with
        h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzip_m a b h
      · exact ⟨by simp [vE, colBEnd]; omega, by rw [hev.2.2.2.2.2.2.1 hr hiv]; simp [r]⟩
      · exact ⟨by simp [tVtx, colBSink, colBEnd]; omega, by rw [hev.2.2.2.2.2.2.2.1 hiv]⟩
    exact ⟨path, rfl, hlast, hpw, hbd, hconsec, huniq_of_path hlast
      (fun z hz => by rcases hbd z hz with rfl | ⟨_, h2⟩ <;> omega) hconsec⟩
  · -- Edge path for `i = sEdge r k` (`n ≤ i < n + 3 * m`).
    let d := i - n
    have hd : d < 3 * es.length := by unfold colK at hi; omega
    let r := d / es.length
    let k := d % es.length
    have hr : r < 3 := (Nat.div_lt_iff_lt_mul hm).2 (by omega)
    have hk : k < es.length := Nat.mod_lt _ hm
    have hrm : r * es.length + k < 3 * es.length := mul_add_lt_three hr hk
    have hi_eq : i = sEdge n es.length r k := by
      have hdm := Nat.div_add_mod d es.length; rw [Nat.mul_comm] at hdm
      simp only [sEdge, r, k]
      have : n + d = i := by simp only [d]; omega
      omega
    clear_value r k d
    have hte_eq : colBSink n es.length + i = tEdge n es.length r k := by
      rw [hi_eq]; simp [sEdge, tEdge, Nat.add_assoc]
    obtain ⟨hu, hv, huv⟩ := edge_getD_lt hb hk
    have hcuv : c (es.getD k (0, 0)).1 ≠ c (es.getD k (0, 0)).2 := by
      have hmem : es.getD k (0, 0) ∈ es := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      exact hc _ hmem
    have hne_val : (c (es.getD k (0, 0)).1).val ≠ (c (es.getD k (0, 0)).2).val :=
      fun h => hcuv (Fin.ext h)
    have hpw5 : ∀ a₁ a₂ a₃ a₄ a₅ : ℕ, a₁ < a₂ → a₂ < a₃ → a₃ < a₄ → a₄ < a₅ →
        ([a₁, a₂, a₃, a₄, a₅] : List ℕ).Pairwise (· < ·) := by
      intro a₁ a₂ a₃ a₄ a₅ h1 h2 h3 h4
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro x (rfl | rfl | rfl | rfl) <;> omega
      · rintro x (rfl | rfl | rfl) <;> omega
      · rintro x (rfl | rfl) <;> omega
      · rintro x rfl; omega
      · rintro x hx; exact hx.elim
    by_cases hcr : r = (c (es.getD k (0, 0)).1).val
    · let path : List ℕ := [sEdge n es.length r k, vB2 n es.length k r,
        vG n es.length k r (es.getD k (0, 0)).2, vD2 n es.length k r, tEdge n es.length r k]
      have hlt1 : sEdge n es.length r k < vB2 n es.length k r := by
        simp only [sEdge, vB2, layerBase, colK]; omega
      have hlt2 : vB2 n es.length k r < vG n es.length k r (es.getD k (0, 0)).2 := by
        simp only [vB2, vG]; omega
      have hlt3 : vG n es.length k r (es.getD k (0, 0)).2 < vD2 n es.length k r := by
        have := mul_add_lt_three hr hv; simp only [vG, vD2]; omega
      have hlt4 : vD2 n es.length k r < tEdge n es.length r k := by
        have h1 := layerBase_le_colBEnd (n := n) (m := es.length) hk
        rw [layerBase_succ] at h1; simp only [vD2, tEdge, colBSink, layerSz] at h1 ⊢; omega
      have hpw : path.Pairwise (· < ·) := hpw5 _ _ _ _ _ hlt1 hlt2 hlt3 hlt4
      have hbd : ∀ z ∈ path, z = i ∨
          (colK n es.length ≤ z ∧ z < colBSink n es.length + colK n es.length) := by
        intro z hz
        simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hz
        have ht_lt : tEdge n es.length r k < colBSink n es.length + colK n es.length := by
          rw [← hte_eq]; omega
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl hi_eq.symm
        · right; exact ⟨by simp only [vB2, layerBase]; omega, by omega⟩
        · right; exact ⟨by simp only [vG, layerBase]; omega, by omega⟩
        · right; exact ⟨by simp only [vD2, layerBase]; omega, by omega⟩
        · right; exact ⟨by simp only [tEdge, colBSink, colBEnd]; omega, ht_lt⟩
      have hconsec : ∀ a b, (a, b) ∈ path.zip path.tail →
          colK n es.length ≤ b ∧ colActive n es c b = some a := by
        intro a b hab
        simp only [path, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp only [vB2, layerBase]; omega,
            by rw [hev.2.2.1 hk hr]; simp only [hcr, ite_true]⟩
        · exact ⟨by simp only [vG, layerBase]; omega,
            by rw [hev.2.2.2.1 hk hr hv]
               simp only [hcr, hne_val, huv.symm, ite_false, ite_true, and_self]⟩
        · exact ⟨by simp only [vD2, layerBase]; omega,
            by rw [hev.2.2.2.2.2.1 hk hr]; simp only [hcr, ite_true]⟩
        · exact ⟨by simp only [tEdge, colBSink, colBEnd]; omega,
            by rw [hev.2.2.2.2.2.2.2.2 hr hk]
               simp only [hcr, ne_eq, not_true_eq_false, ite_false]⟩
      have hlast : path.getLast? = some (colBSink n es.length + i) := by
        simp only [path, List.getLast?_cons_cons, List.getLast?_singleton, hte_eq]
      exact ⟨path, by simp [path, hi_eq], hlast, hpw, hbd, hconsec,
        huniq_of_path hlast
          (fun z hz => by rcases hbd z hz with rfl | ⟨_, h2⟩ <;> omega) hconsec⟩
    · let path : List ℕ := [sEdge n es.length r k, vB1 n es.length k r,
        vG n es.length k r (es.getD k (0, 0)).1, vD1 n es.length k r, tEdge n es.length r k]
      have hlt1 : sEdge n es.length r k < vB1 n es.length k r := by
        simp only [sEdge, vB1, layerBase, colK]; omega
      have hlt2 : vB1 n es.length k r < vG n es.length k r (es.getD k (0, 0)).1 := by
        simp only [vB1, vG]; omega
      have hlt3 : vG n es.length k r (es.getD k (0, 0)).1 < vD1 n es.length k r := by
        have := mul_add_lt_three hr hu; simp only [vG, vD1]; omega
      have hlt4 : vD1 n es.length k r < tEdge n es.length r k := by
        have h1 := layerBase_le_colBEnd (n := n) (m := es.length) hk
        rw [layerBase_succ] at h1; simp only [vD1, tEdge, colBSink, layerSz] at h1 ⊢; omega
      have hpw : path.Pairwise (· < ·) := hpw5 _ _ _ _ _ hlt1 hlt2 hlt3 hlt4
      have hbd : ∀ z ∈ path, z = i ∨
          (colK n es.length ≤ z ∧ z < colBSink n es.length + colK n es.length) := by
        intro z hz
        simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hz
        have ht_lt : tEdge n es.length r k < colBSink n es.length + colK n es.length := by
          rw [← hte_eq]; omega
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl hi_eq.symm
        · right; exact ⟨by simp only [vB1, layerBase]; omega, by omega⟩
        · right; exact ⟨by simp only [vG, layerBase]; omega, by omega⟩
        · right; exact ⟨by simp only [vD1, layerBase]; omega, by omega⟩
        · right; exact ⟨by simp only [tEdge, colBSink, colBEnd]; omega, ht_lt⟩
      have hconsec : ∀ a b, (a, b) ∈ path.zip path.tail →
          colK n es.length ≤ b ∧ colActive n es c b = some a := by
        intro a b hab
        simp only [path, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp only [vB1, layerBase]; omega,
            by rw [hev.2.1 hk hr]; simp only [hcr, ne_eq, not_false_eq_true, ite_true]⟩
        · exact ⟨by simp only [vG, layerBase]; omega,
            by rw [hev.2.2.2.1 hk hr hu]; simp only [hcr, ite_false, ite_true]⟩
        · exact ⟨by simp only [vD1, layerBase]; omega,
            by rw [hev.2.2.2.2.1 hk hr]; simp only [hcr, ne_eq, not_false_eq_true, ite_true]⟩
        · exact ⟨by simp only [tEdge, colBSink, colBEnd]; omega,
            by rw [hev.2.2.2.2.2.2.2.2 hr hk]
               simp only [hcr, ne_eq, not_false_eq_true, ite_true]⟩
      have hlast : path.getLast? = some (colBSink n es.length + i) := by
        simp only [path, List.getLast?_cons_cons, List.getLast?_singleton, hte_eq]
      exact ⟨path, by simp [path, hi_eq], hlast, hpw, hbd, hconsec,
        huniq_of_path hlast
          (fun z hz => by rcases hbd z hz with rfl | ⟨_, h2⟩ <;> omega) hconsec⟩

theorem colInst_wellFormed {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (colInst n es) :=
  gjmpInst_wellFormed (by simp [colK]; omega) fun x h1 h2 y hy =>
    let ⟨ha⟩ := colPreds_mem_arc hn hm h1 h2 hy; (colArc_lt_and_ns hm hb ha).1

theorem colInst_feasible_iff {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    PermutationGenerationFeasible (colInst n es) ↔
      ∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2 :=
  ⟨colInst_sound hn hm hb, fun ⟨_, hc⟩ => colInst_complete hn hm hb hc⟩


end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration.Internal
