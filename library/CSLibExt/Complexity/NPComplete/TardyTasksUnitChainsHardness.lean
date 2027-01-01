/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS for unit lengths and chains

`satDec_polyManyOneRed_tardyTasksUnitChains` is a polynomial-time many-one reduction from SAT to
SEQUENCING TO MINIMIZE TARDY TASKS with unit lengths and chain precedences, the decision problem
`tardyTasksUnitChainsDec` of `CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains

open BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

/-! ### The instance -/

-- The length of a chain: `k * u + 1` fillers, then a check task for each of the `u` checks.
private def len (k u : ℕ) : ℕ := k * u + 1 + u

-- The deadline of task `t`, which has position `t % len k u` in chain `t / len k u`. Fillers have
-- time to spare. Chain `v < n` stands for vertex `v`, and `C i v` says that `v` takes part in
-- check `i`, which makes its check task due earlier. The check tasks of chain `n` are always tardy.
private def due (k n u : ℕ) (C : ℕ → ℕ → Bool) (t : ℕ) : ℕ :=
  if t % len k u < k * u + 1 then (k + (n + 1)) * len k u
  else if t / len k u = n then 1
  else if C (t % len k u - (k * u + 1)) (t / len k u) then k * (t % len k u) + 1
  else k * (t % len k u + 1) + 1

-- The chains `0, …, n`. All but `k * u` of their `(n + 1) * u` check tasks may be tardy.
private def target (k n u : ℕ) (C : ℕ → ℕ → Bool) : TardyTasksUnitChainsInstance :=
  ((List.range ((n + 1) * len k u)).map (due k n u C),
    (List.range ((n + 1) * len k u)).flatMap fun s =>
      (List.range ((n + 1) * len k u)).flatMap fun t =>
        if s / len k u = t / len k u ∧ s < t then [(s, t)] else [],
    (n + 1 - k) * u)

variable {k n u : ℕ} {C : ℕ → ℕ → Bool}

private theorem len_pos : 0 < len k u := by unfold len; omega

private theorem task_lt (t : Task (target k n u C)) : (t : ℕ) < (n + 1) * len k u := by
  simpa [target] using t.isLt

private theorem deadline_target (t : Task (target k n u C)) :
    deadline (target k n u C) t = due k n u C t :=
  (List.getElem_map ..).trans (congrArg _ (List.getElem_range _))

private theorem prec_iff {s t : Task (target k n u C)} :
    Prec (target k n u C) s t ↔ (s : ℕ) / len k u = t / len k u ∧ (s : ℕ) < t := by
  have hs := task_lt s
  have ht := task_lt t
  simp only [Prec, target, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨a, -, b, -, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨s, hs, t, ht, h, rfl, rfl⟩

private theorem wellFormed_target (hk : k ≤ n) (hu : 0 < u) : WellFormed (target k n u C) := by
  have hlen : 0 < len k u := len_pos
  refine ⟨?_, Nat.mul_pos (by omega) hu, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hd
    unfold due
    split_ifs
    · positivity
    all_goals omega
  · simp only [target, List.length_map, List.length_range]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (by unfold len; omega)
  · rintro ⟨a, b⟩ hp
    simp only [target, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
      List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨s, hs, t, ht, -, rfl, rfl⟩ := hp
    simpa [target] using ⟨hs, ht⟩
  · exact {
      irrefl := fun a h => lt_irrefl _ (prec_iff.mp h).2
      trans := fun a b c h h' => prec_iff.mpr ⟨(prec_iff.mp h).1.trans (prec_iff.mp h').1,
        (prec_iff.mp h).2.trans (prec_iff.mp h').2⟩ }
  · intro t a b ha hb
    have he := (prec_iff.mp ha.1).1.trans (prec_iff.mp hb.1).1.symm
    rcases lt_trichotomy (a : ℕ) b with h | h | h
    · exact (ha.2 b ⟨prec_iff.mpr ⟨he, h⟩, hb.1⟩).elim
    · exact Fin.ext h
    · exact (hb.2 a ⟨prec_iff.mpr ⟨he.symm, h⟩, ha.1⟩).elim
  · intro t a b ha hb
    have he := (prec_iff.mp ha.1).1.symm.trans (prec_iff.mp hb.1).1
    rcases lt_trichotomy (a : ℕ) b with h | h | h
    · exact (hb.2 a ⟨ha.1, prec_iff.mpr ⟨he, h⟩⟩).elim
    · exact Fin.ext h
    · exact (ha.2 b ⟨hb.1, prec_iff.mpr ⟨he.symm, h⟩⟩).elim

/-! ### From a selection to a schedule -/

-- `S` as a list that starts with its only member satisfying `P`, if there is one.
private theorem exists_order {S : Finset ℕ} (hS : S.card = k) (P : ℕ → Prop)
    (hP : ∀ a ∈ S, ∀ b ∈ S, P a → P b → a = b) :
    ∃ l : List ℕ, (∀ v, v ∈ l ↔ v ∈ S) ∧ l.length = k ∧ ∀ v ∈ S, P v → l.idxOf v = 0 := by
  by_cases h : ∃ v ∈ S, P v
  · obtain ⟨v, hv, hPv⟩ := h
    refine ⟨v :: (S.erase v).toList, fun w => ?_, ?_, fun w hw hPw => ?_⟩
    · by_cases hw : w = v <;> simp [hw, hv]
    · have := Finset.card_pos.mpr ⟨v, hv⟩
      rw [List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hv]
      omega
    · rw [hP w hw v hv hPw hPv, List.idxOf_cons_self]
  · exact ⟨S.toList, by simp, by simp [hS], fun v hv hPv => (h ⟨v, hv, hPv⟩).elim⟩

private theorem feasible_of_selection {S : Finset ℕ} (hS : ∀ v ∈ S, v < n) (hc : S.card = k)
    (h1 : ∀ i, ∀ a ∈ S, ∀ b ∈ S, C i a → C i b → a = b) :
    TardyTasksUnitChainsFeasible (target k n u C) := by
  have hlen : 0 < len k u := len_pos
  choose l hl hlk hl0 using fun j => exists_order hc (fun v => C (j - (k * u + 1)) v) (h1 _)
  -- The chains in `S` advance together, one position in each round of `k` time units. The vertex
  -- that takes part in the check of a round goes first. The other chains follow at the end.
  let σ (t : ℕ) : ℕ := if t / len k u ∈ S then
    k * (t % len k u) + (l (t % len k u)).idxOf (t / len k u) else k * len k u + t
  have rank {t : ℕ} (ht : t / len k u ∈ S) :
      (l (t % len k u)).idxOf (t / len k u) < k :=
    (List.idxOf_lt_length_of_mem ((hl _ _).mpr ht)).trans_eq (hlk _)
  have early {t : ℕ} (ht : t / len k u ∈ S) :
      σ t = k * (t % len k u) + (l (t % len k u)).idxOf (t / len k u) := ite_eq_left ht
  have round {t : ℕ} (ht : t / len k u ∈ S) {j : ℕ} (hj : t % len k u < j) :
      σ t < k * j := by
    rw [early ht]
    exact (Nat.add_lt_add_left (rank ht) _).trans_le (Nat.mul_le_mul_left k hj)
  have hmod (t : ℕ) : t % len k u < len k u := Nat.mod_lt _ hlen
  have hdm (t : ℕ) : len k u * (t / len k u) + t % len k u = t := Nat.div_add_mod _ _
  refine ⟨fun t => σ t, ⟨fun s t hst => Fin.ext ?_, fun _ _ h => h⟩, fun s t hst => ?_, ?_⟩
  · change σ s = σ t at hst
    by_cases hs : (s : ℕ) / len k u ∈ S <;> by_cases ht : (t : ℕ) / len k u ∈ S
    · have hk : 0 < k := (Nat.zero_le _).trans_lt (rank hs)
      have hj : (s : ℕ) % len k u = t % len k u := by
        have := congrArg (· / k) (early hs ▸ early ht ▸ hst)
        simpa [Nat.mul_add_div hk, Nat.div_eq_of_lt (rank hs), Nat.div_eq_of_lt (rank ht)]
          using this
      rw [early hs, early ht, hj, Nat.add_left_cancel_iff,
        List.idxOf_inj ((hl _ _).mpr hs)] at hst
      rw [← hdm s, ← hdm t, hst, hj]
    · have := round hs (hmod s)
      simp only [σ, ht, ite_false] at hst this
      omega
    · have := round ht (hmod t)
      simp only [σ, hs, ite_false] at hst this
      omega
    · simpa [σ, hs, ht] using hst
  · obtain ⟨hv, hlt⟩ := prec_iff.mp hst
    change σ s < σ t
    by_cases hs : (s : ℕ) / len k u ∈ S
    · have hj : (s : ℕ) % len k u < t % len k u := by
        have h₁ := hdm s
        have h₂ := hdm t
        rw [hv] at h₁
        omega
      refine (round hs hj).trans_le ?_
      rw [early (hv ▸ hs)]
      omega
    · simp only [σ, hs, hv ▸ hs, ite_false]
      omega
  · have hsub : S ⊆ Finset.range (n + 1) := fun v hv =>
      Finset.mem_range.mpr (Nat.lt_succ_of_lt (hS v hv))
    have hcard : ((Finset.range (n + 1) \ S) ×ˢ
        Finset.Ico (k * u + 1) (len k u)).card = (n + 1 - k) * u := by
      rw [Finset.card_product, Finset.card_sdiff_of_subset hsub, hc, Finset.card_range,
        Nat.card_Ico, len, Nat.add_sub_cancel_left]
    change _ ≤ (n + 1 - k) * u
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun t => ((t : ℕ) / len k u, (t : ℕ) % len k u))
      (fun t ht => ?_) fun s _ t _ hst => ?_
    · have hv : (t : ℕ) / len k u < n + 1 := Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact task_lt t)
      have ht' := (Finset.mem_filter.mp ht).2
      rw [deadline_target] at ht'
      change due k n u C t < σ t + 1 at ht'
      have hσ : σ t < (k + (n + 1)) * len k u := by
        rw [Nat.add_mul]
        by_cases hs : (t : ℕ) / len k u ∈ S
        · exact (round hs (hmod t)).trans_le (Nat.le_add_right _ _)
        · have := task_lt t
          simp only [σ, hs, ite_false]
          omega
      have hj : k * u + 1 ≤ t % len k u := by
        by_contra! hj
        rw [due, ite_eq_left hj] at ht'
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, fun hs => ?_⟩,
        Finset.mem_Ico.mpr ⟨hj, hmod t⟩⟩
      rw [due, ite_eq_right (by omega), ite_eq_right (hS _ hs).ne, early hs] at ht'
      split_ifs at ht' with hC
      · rw [hl0 _ _ hs hC] at ht'
        omega
      · have := rank hs
        rw [Nat.mul_succ] at ht'
        omega
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hst
      exact Fin.ext (by rw [← hdm s, ← hdm t, h₁, h₂])

/-! ### From a schedule to a selection -/

private theorem selection_of_feasible (hk : k ≤ n) (hu : 0 < u)
    (hC : ∀ i v, C i v → 0 < i ∧ i < u) (h : TardyTasksUnitChainsFeasible (target k n u C)) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧
      ∀ i, ∀ a ∈ S, ∀ b ∈ S, C i a → C i b → a = b := by
  obtain ⟨σ, ⟨hinj, -⟩, hprec, hlate⟩ := h
  have hlen : k * u + 1 < len k u := by unfold len; omega
  let task (p : Fin (n + 1) × Fin (len k u)) : Task (target k n u C) :=
    ⟨len k u * p.1 + p.2, by
      have := Nat.mul_le_mul_left (len k u) p.1.isLt
      simp only [target, List.length_map, List.length_range, Nat.mul_comm (n + 1)]
      rw [Nat.mul_succ] at this
      omega⟩
  have hdiv (p) : (task p : ℕ) / len k u = p.1 := by
    simp [task, Nat.mul_add_div (Nat.zero_lt_of_lt hlen), Nat.div_eq_of_lt p.2.isLt]
  have hmod (p) : (task p : ℕ) % len k u = p.2 := by
    simp [task, Nat.mod_eq_of_lt p.2.isLt]
  have htask : Function.Injective task := fun p q h => Prod.ext
    (Fin.ext (by rw [← hdiv p, h, hdiv q])) (Fin.ext (by rw [← hmod p, h, hmod q]))
  let τ p := σ (task p)
  have slots {Q : Finset (Fin (n + 1) × Fin (len k u))} {m : ℕ} (h : ∀ p ∈ Q, τ p < m) :
      Q.card ≤ m := by
    rw [← Finset.card_range m]
    exact Finset.card_le_card_of_injOn τ (fun p hp => Finset.mem_coe.mpr
      (Finset.mem_range.mpr (h p hp))) (hinj.comp htask).injOn
  have mono (v) : StrictMono fun j => τ (v, j) := fun i j hij =>
    hprec _ _ (prec_iff.mpr ⟨by rw [hdiv, hdiv], Nat.add_lt_add_left hij _⟩)
  -- `S`: the chains whose first check task `a` meets the latest deadline of a check task. The
  -- fillers leave room for at most `k` of them.
  let a : Fin (len k u) := ⟨k * u + 1, hlen⟩
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun v => τ (v, a) < k * len k u + 1
  have hle : S.card ≤ k := by
    have hc : (S ×ˢ Finset.Iic a).card ≤ k * len k u + 1 := slots fun p hp => by
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
      exact ((mono p.1).monotone (Finset.mem_Iic.mp h₂)).trans_lt (Finset.mem_filter.mp h₁).2
    rw [Finset.card_product, Fin.card_Iic] at hc
    by_contra! hlt
    have := Nat.mul_le_mul_right (k * u + 1 + 1) hlt
    simp only [a, len] at hc
    nlinarith
  -- The check tasks of the other chains are tardy. They use up the bound, so `S` has `k` members
  -- and none of their check tasks is tardy.
  let W : Finset (Fin (n + 1) × Fin (len k u)) := Sᶜ ×ˢ Finset.Ici a
  let late := Finset.univ.filter fun p => due k n u C (task p) < τ p + 1
  have hW : W.card = (n + 1 - S.card) * u := by
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, Fin.card_Ici]
    exact congrArg _ (Nat.add_sub_cancel_left ..)
  have hlate' : late.card ≤ (n + 1 - k) * u := by
    refine le_trans (Finset.card_le_card_of_injOn task (fun p hp => ?_) htask.injOn) hlate
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [deadline_target]
    exact (Finset.mem_filter.mp hp).2
  have due_le (p) (hp : a ≤ p.2) : due k n u C (task p) ≤ k * (p.2 + 1) + 1 := by
    have hp' : k * u + 1 ≤ p.2 := hp
    rw [due, hmod, hdiv, ite_eq_right (by omega), Nat.mul_succ]
    split_ifs <;> omega
  have hsub : W ⊆ late := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    have hj := Finset.mem_Ici.mp h₂
    have hv : k * len k u + 1 ≤ τ (p.1, a) := by simpa [S] using h₁
    have h₃ : τ (p.1, a) ≤ τ p := (mono p.1).monotone hj
    have h₄ := due_le p hj
    have h₅ := Nat.mul_le_mul_left k (show (p.2 : ℕ) + 1 ≤ len k u from p.2.isLt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hWl := (Finset.card_le_card hsub).trans hlate'
  have hcard : S.card = k := by
    rw [hW] at hWl
    have := Nat.le_of_mul_le_mul_right hWl hu
    omega
  have heq : W = late := Finset.eq_of_subset_of_card_le hsub (by rwa [hW, hcard])
  have early {v} (hv : v ∈ S) {j} (hj : a ≤ j) : τ (v, j) < due k n u C (task (v, j)) := by
    by_contra! hn
    have hm : (v, j) ∈ W := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hn⟩
    exact Finset.mem_compl.mp (Finset.mem_product.mp hm).1 hv
  have hlast (v) (hv : v ∈ S) : (v : ℕ) < n := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt) fun hn => ?_
    have h₁ := early hv le_rfl
    rw [due, hmod, hdiv, ite_eq_right (lt_irrefl _), ite_eq_left hn] at h₁
    have h₂ := mono v (show (⟨0, by omega⟩ : Fin (len k u)) < a from Nat.succ_pos _)
    dsimp only at h₂
    omega
  refine ⟨S.map Fin.valEmbedding, by simpa using hlast, by rw [Finset.card_map, hcard], ?_⟩
  intro i _ hx _ hy hx' hy'
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y, hyS, rfl⟩ := Finset.mem_map.mp hy
  -- If `x` and `y` both take part in check `i`, at position `j`, then the tasks of `S` before `j`
  -- and the two tasks at `j` all start before time `k * j + 1`: one task too many.
  by_contra hne
  obtain ⟨hi0, hiu⟩ := hC i _ hx'
  let j : Fin (len k u) := ⟨k * u + 1 + i, by unfold len; omega⟩
  let j' : Fin (len k u) := ⟨k * u + i, by unfold len; omega⟩
  have hc : ((S ×ˢ Finset.Iic j') ∪ ({x, y} ×ˢ {j})).card ≤ k * j + 1 := slots fun p hp => by
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
      have h₃ : a ≤ j' := show k * u + 1 ≤ k * u + i by omega
      have h₄ : τ p ≤ τ (p.1, j') := (mono p.1).monotone (Finset.mem_Iic.mp h₂)
      exact h₄.trans_lt ((early h₁ h₃).trans_le ((due_le _ h₃).trans_eq (by
        simp only [j, j']
        congr 2
        omega)))
    · obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
      obtain ⟨v, w⟩ := p
      obtain rfl : w = j := Finset.mem_singleton.mp h₂
      have hv : v ∈ S ∧ C i v := by
        rcases Finset.mem_insert.mp h₁ with (rfl : v = x) | h
        · exact ⟨hxS, hx'⟩
        · obtain rfl : v = y := Finset.mem_singleton.mp h
          exact ⟨hyS, hy'⟩
      have h₃ := early hv.1 (show a ≤ j from Nat.le_add_right _ _)
      rwa [due, hmod, hdiv, ite_eq_right (show ¬k * u + 1 + i < k * u + 1 by omega),
        ite_eq_right (hlast v hv.1).ne, Nat.add_sub_cancel_left, ite_eq_left hv.2] at h₃
  rw [Finset.card_union_of_disjoint (by
      refine Finset.disjoint_left.mpr fun p hp hq => ?_
      have h₁ : p.2 ≤ j' := Finset.mem_Iic.mp (Finset.mem_product.mp hp).2
      rw [Finset.mem_singleton.mp (Finset.mem_product.mp hq).2] at h₁
      have h₂ : k * u + 1 + i ≤ k * u + i := h₁
      omega),
    Finset.card_product, Finset.card_product, Fin.card_Iic, Finset.card_pair
      (fun h => hne (congrArg _ h)), Finset.card_singleton, hcard] at hc
  have h₁ : k * (j' + 1) = k * j := congrArg _ (show k * u + i + 1 = k * u + 1 + i by omega)
  omega

/-! ### Selections and cliques -/

-- A vertex pair and its adjacency bit. The two ends of a missing edge take part in its check.
private abbrev Check := (ℕ × ℕ) × Bool

private def conflict (e : Check) (v : ℕ) : Bool :=
  !e.2 && (decide (v = e.1.1) || decide (v = e.1.2))

private def clash (E : List Check) (i v : ℕ) : Bool := E[i]?.any (conflict · v)

-- A check in which no vertex takes part, then one for each vertex pair.
private def checks (n : ℕ) (bits : List Bool) : List Check :=
  ((0, 0), true) :: (pairs n).zip bits

private theorem clash_iff {bits : List Bool} {i v : ℕ} : clash (checks n bits) i v ↔
    ∃ j, i = j + 1 ∧ ∃ e, ((pairs n).zip bits)[j]? = some e ∧ conflict e v := by
  rw [clash, Option.any_eq_true]
  cases i with
  | zero => simp [checks, conflict]
  | succ i => simp [checks]

private theorem clash_bound {bits : List Bool} {i v : ℕ} (h : clash (checks n bits) i v) :
    0 < i ∧ i < (checks n bits).length := by
  obtain ⟨j, rfl, e, he, -⟩ := clash_iff.mp h
  exact ⟨Nat.succ_pos _, Nat.succ_lt_succ (List.getElem?_eq_some_iff.mp he).1⟩

private theorem selection_iff_clique {bits : List Bool} (hl : bits.length = (pairs n).length) :
    (∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧ ∀ i, ∀ a ∈ S, ∀ b ∈ S,
      clash (checks n bits) i a → clash (checks n bits) i b → a = b) ↔
    ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  have key (S : Finset ℕ) : (∀ i, ∀ a ∈ S, ∀ b ∈ S,
      clash (checks n bits) i a → clash (checks n bits) i b → a = b) ↔
      ∀ x y, x < y → y < n → x ∈ S → y ∈ S → adjBits n bits x y = true := by
    have h := KGVerify.all_zip_pairs hl fun p c => decide (∀ a ∈ S, ∀ b ∈ S,
      conflict (p, c) a → conflict (p, c) b → a = b)
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    trans ∀ e ∈ (pairs n).zip bits, ∀ a ∈ S, ∀ b ∈ S,
      conflict e a → conflict e b → a = b
    · constructor
      · intro h' e he a ha b hb ha' hb'
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
        exact h' (j + 1) a ha b hb (clash_iff.mpr ⟨j, rfl, e, hj, ha'⟩)
          (clash_iff.mpr ⟨j, rfl, e, hj, hb'⟩)
      · intro h' i a ha b hb ha' hb'
        obtain ⟨j, rfl, e, he, ha'⟩ := clash_iff.mp ha'
        obtain ⟨j, hj, e', he', hb'⟩ := clash_iff.mp hb'
        obtain rfl := Nat.succ.inj hj
        obtain rfl := Option.some.inj (he.symm.trans he')
        exact h' e (List.mem_of_getElem? he) a ha b hb ha' hb'
    · refine h.trans (forall₄_congr fun x y hxy _ => ?_)
      cases adjBits n bits x y
      · simp only [conflict, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h' hx hy => (hxy.ne (h' x hx y hy (.inl rfl) (.inr rfl))).elim
        · rintro h' a ha b hb (rfl | rfl) (rfl | rfl)
          · rfl
          · simpa using h' ha hb
          · simpa using h' hb ha
          · rfl
      · simp [conflict]
  constructor
  · rintro ⟨S, hS, hc, h⟩
    rw [key] at h
    refine ⟨S.attachFin hS, ?_, by rw [Finset.card_attachFin, hc]⟩
    intro x hx y hy hne
    have hx' : (x : ℕ) ∈ S := (Finset.mem_attachFin hS).mp hx
    have hy' : (y : ℕ) ∈ S := (Finset.mem_attachFin hS).mp hy
    refine ⟨hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact h x y hlt y.isLt hx' hy'
    · rw [adjBits_comm]
      exact h y x hlt x.isLt hy' hx'
  · rintro ⟨s, hs⟩
    refine ⟨s.map Fin.valEmbedding, by simp, by rw [Finset.card_map, hs.card_eq], ?_⟩
    rw [key]
    intro _ _ hxy _ hx hy
    obtain ⟨x, hxs, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y, hys, rfl⟩ := Finset.mem_map.mp hy
    exact (hs.isClique hxs hys fun h => hxy.ne (congrArg _ h)).2

private def fromGraph (k n : ℕ) (bits : List Bool) : TardyTasksUnitChainsInstance :=
  target k n (checks n bits).length (clash (checks n bits))

private theorem fromGraph_correct {bits : List Bool} (hl : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = tardyTasksUnitChainsDec (bitEncode (fromGraph k n bits)) := by
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hl]
  simp only [tardyTasksUnitChainsDec, bitDecode_bitEncode, decide_eq_true_eq]
  by_cases hk : k ≤ n
  · have hu : 0 < (checks n bits).length := Nat.succ_pos _
    rw [fromGraph, and_iff_right (wellFormed_target hk hu), ← selection_iff_clique hl]
    exact ⟨fun ⟨S, hS, hc, h⟩ => feasible_of_selection hS hc h,
      selection_of_feasible hk hu fun _ _ => clash_bound⟩
  · constructor
    · rintro ⟨s, hs⟩
      have := s.card_le_univ
      rw [hs.card_eq, Fintype.card_fin] at this
      omega
    · rintro ⟨hw, -⟩
      have := Nat.pos_of_mul_pos_right hw.2.1
      omega

/-! ### Polynomial time -/

open PolyRaw (pair fst snd natAdd natMul natSub natDiv const singleton)

variable {α : Type} [BitstringEncoding α]

private theorem polyIteLt {β : Type} [BitstringEncoding β] {a b : α → ℕ} {f g : α → β}
    (ha : PolyRaw a) (hb : PolyRaw b) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => if a x < b x then f x else g x := by
  simpa only [decide_eq_true_eq] using ((pair ha hb).comp PolyRaw.natLt).ite hf hg

private theorem polyIteEq {β : Type} [BitstringEncoding β] {a b : α → ℕ} {f g : α → β}
    (ha : PolyRaw a) (hb : PolyRaw b) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => if a x = b x then f x else g x := by
  simpa only [decide_eq_true_eq] using ((pair ha hb).comp PolyRaw.natEq).ite hf hg

private theorem polyClash {E : α → List Check} {i v : α → ℕ} (hE : PolyRaw E) (hi : PolyRaw i)
    (hv : PolyRaw v) : PolyRaw fun x => clash (E x) (i x) (v x) := by
  have same {f : Check → ℕ} (hf : PolyRaw f) :
      PolyRaw fun p : α × Check => decide (v p.1 = f p.2) :=
    (pair (fst.comp hv) (snd.comp hf)).comp PolyRaw.natEq
  have hc : PolyRaw fun p : α × Check => conflict p.2 (v p.1) :=
    PolyRaw.boolOp (fun a b => !a && b) (snd.comp snd)
      (PolyRaw.boolOp or (same (fst.comp fst)) (same (fst.comp snd)))
  have hl := PolyRaw.listFlatMap (f := fun x e => if conflict e (v x) then [true] else [])
    ((pair hE hi).comp PolyRaw.dropTakeOne) (hc.ite (const [true]) (const []))
  refine ((pair (const 0) (hl.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun x => ?_
  simp only [List.take_one, List.head?_drop, clash]
  cases (E x)[i x]? with
  | none => rfl
  | some e => cases h : conflict e (v x) <;> simp [h]

private theorem polyLen {K U : α → ℕ} (hK : PolyRaw K) (hU : PolyRaw U) :
    PolyRaw fun x => len (K x) (U x) :=
  natAdd (natAdd (natMul hK hU) (const 1)) hU

private theorem polyDue {K N T : α → ℕ} {E : α → List Check} (hK : PolyRaw K) (hN : PolyRaw N)
    (hE : PolyRaw E) (hT : PolyRaw T) :
    PolyRaw fun x => due (K x) (N x) (E x).length (clash (E x)) (T x) := by
  have hU := hE.comp PolyRaw.length
  have hL := polyLen hK hU
  have hv := natDiv hT hL
  have hj := (natSub hT (natMul hL hv)).congr fun x => (Nat.mod_def _ _).symm
  have hA := natAdd (natMul hK hU) (const 1)
  exact polyIteLt hj hA (natMul (natAdd hK (natAdd hN (const 1))) hL)
    (polyIteEq hv hN (const 1) ((polyClash hE (natSub hj hA) hv).ite
      (natAdd (natMul hK hj) (const 1)) (natAdd (natMul hK (natAdd hj (const 1))) (const 1))))

private theorem polyTarget {K N : α → ℕ} {E : α → List Check} (hK : PolyRaw K) (hN : PolyRaw N)
    (hE : PolyRaw E)
    (hT : PolyRaw fun x => List.range ((N x + 1) * len (K x) (E x).length)) :
    PolyRaw fun x => target (K x) (N x) (E x).length (clash (E x)) := by
  have hU := hE.comp PolyRaw.length
  have hL := polyLen hK hU
  have hs : PolyRaw fun q : (α × ℕ) × ℕ => q.1.2 := fst.comp snd
  have ht : PolyRaw fun q : (α × ℕ) × ℕ => q.2 := snd
  have hL' := (fst (β := ℕ)).comp ((fst (β := ℕ)).comp hL)
  have hprec : PolyRaw fun x => (target (K x) (N x) (E x).length (clash (E x))).2.1 := by
    simp only [target, ite_and]
    exact PolyRaw.listFlatMap hT (PolyRaw.listFlatMap (h := fun p : α × ℕ => _) (fst.comp hT)
      (polyIteEq (natDiv hs hL') (natDiv ht hL')
        (polyIteLt hs ht (singleton (pair hs ht)) PolyRaw.nil) PolyRaw.nil))
  exact pair (PolyRaw.listMap hT (polyDue (fst.comp hK) (fst.comp hN) (fst.comp hE) snd))
    (pair hprec (natMul (natSub (natAdd hN (const 1)) hK) hU))

private abbrev Bits := List Bool

-- The ones before the first zero of `x`, and the bits after that zero.
private def ones (x : Bits) : Bits := x.takeWhile id

private def rest (x : Bits) : Bits := (x.dropWhile id).tail

private theorem polyOnes : IsPolyTime ones := by
  have h (x : Bits) (q : Bool) : StreamScan.scan (fun q b : Bool =>
      (q && b, if q && b then [b] else [])) (fun _ => []) q x = if q then ones x else [] := by
    induction x generalizing q with
    | nil => cases q <;> rfl
    | cons b x ih => cases q <;> cases b <;> simp_all [StreamScan.scan, ones]
  exact (funext fun x => h x true : _ = ones) ▸ StreamScan.polyScan _ _ _

private theorem polyRest : IsPolyTime rest := by
  have h (x : Bits) (q : Bool) : StreamScan.scan (fun q b : Bool =>
      (q && b, if q then [] else [b])) (fun _ => []) q x = if q then rest x else x := by
    induction x generalizing q with
    | nil => cases q <;> rfl
    | cons b x ih => cases q <;> cases b <;> simp_all [StreamScan.scan, rest]
  exact (funext fun x => h x true : _ = rest) ▸ StreamScan.polyScan _ _ _

private theorem ones_run (m : ℕ) (x : Bits) :
    ones (List.replicate m true ++ false :: x) = List.replicate m true := by
  induction m <;> simp_all [ones, List.replicate_succ]

private theorem rest_run (m : ℕ) (x : Bits) :
    rest (List.replicate m true ++ false :: x) = x := by
  induction m <;> simp_all [rest, List.replicate_succ]

private theorem length_ones_le (x : Bits) : (ones x).length ≤ x.length :=
  (List.takeWhile_prefix _).length_le

private theorem length_rest_le (x : Bits) : (rest x).length ≤ x.length :=
  ((List.tail_suffix _).trans (List.dropWhile_suffix _)).length_le

private theorem pairs_eq (n : ℕ) : pairs n = (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j => if i < n - 1 - j then [(i, n - 1 - j)] else [] := by
  have hr : (List.range n).reverse = (List.range n).map (n - 1 - ·) :=
    List.ext_getElem (by simp) (by simp)
  refine congrArg (List.flatMap · (List.range n)) (funext fun i => ?_)
  rw [hr]
  induction List.range n with
  | nil => rfl
  | cons j l ih => by_cases h : i < n - 1 - j <;> simp_all

private theorem polyFromGraph : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ k n bits, F (encodeKG k n bits) = bitEncode (fromGraph k n bits) := by
  have hK : PolyRaw fun x : Bits => (ones x).length :=
    (PolyRaw.of_bits polyOnes).comp PolyRaw.length
  have hN' : PolyRaw fun x : Bits => ones (rest x) := PolyRaw.of_bits (polyRest.comp polyOnes)
  have hN := hN'.comp PolyRaw.length
  have hP : PolyRaw fun x : Bits => pairs (ones (rest x)).length := by
    simp only [pairs_eq]
    have hR := hN'.comp PolyRaw.rangeLength
    refine PolyRaw.listFlatMap (f := fun (x : Bits) i => _) hR ?_
    refine PolyRaw.listFlatMap (h := fun p : Bits × ℕ => List.range (ones (rest p.1)).length)
      (f := fun p j => _) (fst.comp hR) ?_
    have hj := natSub (natSub (fst.comp (fst.comp hN)) (const 1)) (snd (α := Bits × ℕ) (β := ℕ))
    exact polyIteLt (fst.comp snd) hj (singleton (pair (fst.comp snd) hj)) PolyRaw.nil
  have hE : PolyRaw fun x : Bits => checks (ones (rest x)).length (rest (rest x)) :=
    PolyRaw.cons (const _) ((pair hP (PolyRaw.of_bits (polyRest.comp polyRest))).comp PolyRaw.zip)
  have hU := hE.comp PolyRaw.length
  have hL := polyLen hK hU
  have hT := PolyRaw.range (natMul (natAdd hN (const 1)) hL)
    ((Polynomial.X + 1) * (Polynomial.X * (Polynomial.X + 1) + 1 + (Polynomial.X + 1)))
    fun x => by
      have hx := PolyRaw.length_le_encode_list x
      have h₁ := (length_ones_le x).trans hx
      have h₂ := (length_rest_le x).trans hx
      have h₃ := (length_ones_le (rest x)).trans h₂
      have h₄ : (checks (ones (rest x)).length (rest (rest x))).length ≤
          (bitEncode x).length + 1 := by
        simp only [checks, List.length_cons, List.length_zip]
        exact Nat.succ_le_succ ((min_le_right _ _).trans ((length_rest_le _).trans h₂))
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        len]
      gcongr
  refine ⟨_, (polyTarget hK hN hE hT).isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun k n bits => ?_⟩
  simp only [Function.comp_apply, encodeKG, ones_run, rest_run, List.length_replicate, fromGraph]

/-- **SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS for unit lengths and chains.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS2], comment; Lenstra and
Rinnooy Kan (1980), Theorem 1. -/
public theorem satDec_polyManyOneRed_tardyTasksUnitChains :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tardyTasksUnitChainsDec := by
  obtain ⟨F, hF, he⟩ := polyFromGraph
  refine ⟨F ∘ reduceClique, isPolyTime_reduceClique.comp hF, fun x => ?_⟩
  obtain ⟨k, n, bits, hx, hl⟩ : ∃ k n bits, reduceClique x = encodeKG k n bits ∧
      bits.length = (pairs n).length := by
    unfold reduceClique
    split
    · exact ⟨_, _, _, rfl, by simp [cliqueBits]⟩
    · exact ⟨1, 0, [], rfl, rfl⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, hx, he, fromGraph_correct hl]

end MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
