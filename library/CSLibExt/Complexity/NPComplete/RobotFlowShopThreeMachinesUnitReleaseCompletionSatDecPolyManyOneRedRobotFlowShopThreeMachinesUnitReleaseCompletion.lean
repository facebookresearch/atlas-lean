/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to three-machine robot flow shop with release dates and total completion time

We reduce SAT through SUBSET SUM and PARTITION. For a PARTITION list of sum `B`, the
positive entries become jobs whose first transports take twice their entry values. Two
marker jobs leave two windows of length `B` for these transports. The completion bound
forces the long second transports to run consecutively after the last marker, so the
first transports must fill both windows exactly.

Binary arithmetic and a bounded traversal of the input produce the encoded schedule instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion

open RobotFlowShopThreeMachinesWeightedTardiness
  (RobotFlowShopThreeMachinesWeightedTardinessInstance Job)
open BitstringEncoding ComplexityTheory Computability Function
open Cslib.Complexity Cslib.Complexity.Karp

private theorem disjoint_of_before {s u v t : ℕ} (h : u ≤ v) :
    Disjoint (Finset.Ico s u) (Finset.Ico v t) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    ((Finset.mem_Ico.mp hx).2.trans_le h).not_ge (Finset.mem_Ico.mp hy).1

private theorem before_or_after {s t p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Disjoint (Finset.Ico s (s + p)) (Finset.Ico t (t + q))) :
    s + p ≤ t ∨ t + q ≤ s := by
  by_contra! hn
  have hs : max s t ∈ Finset.Ico s (s + p) :=
    Finset.mem_Ico.mpr ⟨le_max_left s t, max_lt_iff.mpr ⟨by omega, by omega⟩⟩
  have ht : max s t ∈ Finset.Ico t (t + q) :=
    Finset.mem_Ico.mpr ⟨le_max_right s t, max_lt_iff.mpr ⟨by omega, by omega⟩⟩
  exact Finset.disjoint_left.mp h hs ht

private theorem sum_le_window {n : ℕ} {p b : Fin n → ℕ} (S : Finset (Fin n)) {l u : ℕ}
    (h : ∀ j ∈ S, l ≤ b j ∧ b j + p j ≤ u)
    (hd : ∀ j k, j ≠ k →
      Disjoint (Finset.Ico (b j) (b j + p j)) (Finset.Ico (b k) (b k + p k))) :
    ∑ j ∈ S, p j ≤ u - l := by
  let slots := fun j => Finset.Ico (b j) (b j + p j)
  have hsub : S.biUnion slots ⊆ Finset.Ico l u := by
    intro t ht
    obtain ⟨j, hj, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hl, hu⟩ := h j hj
    obtain ⟨htl, htu⟩ := Finset.mem_Ico.mp ht
    exact Finset.mem_Ico.mpr ⟨hl.trans htl, htu.trans_le hu⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion (fun j _ k _ hjk => hd j k hjk)] at hc
  simpa [slots] using hc

private theorem sorted_starts {n H : ℕ} (hH : 0 < H) (e : Fin n → ℕ)
    (hd : ∀ i j, i ≠ j →
      Disjoint (Finset.Ico (e i) (e i + H)) (Finset.Ico (e j) (e j + H))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T, (∀ i, T ≤ e i) →
      ∀ i, T + i.val * H ≤ e (σ i) := by
  have he : Function.Injective e := by
    intro i j hij
    by_contra hne
    rcases before_or_after hH hH (hd i j hne) with h | h <;> omega
  let E := Finset.univ.image e
  have hE : E.card = n := by
    rw [Finset.card_image_of_injective _ he]
    simp
  let τ : Fin n ≃ E := (E.orderIsoOfFin hE).toEquiv
  let ε : Fin n ≃ E := Equiv.ofBijective (fun i => ⟨e i, Finset.mem_image_of_mem e (by simp)⟩)
    ⟨fun _ _ h => he (congrArg Subtype.val h), fun ⟨_, h⟩ => by
      rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩⟩
  let σ := τ.trans ε.symm
  have hσ (i : Fin n) : e (σ i) = (E.orderIsoOfFin hE i).val :=
    congrArg Subtype.val (ε.apply_symm_apply (τ i))
  have hsep (i j : Fin n) (hij : i < j) : e (σ i) + H ≤ e (σ j) := by
    have hlt : e (σ i) < e (σ j) := by
      rw [hσ, hσ]
      exact (E.orderIsoOfFin hE).strictMono hij
    exact (before_or_after hH hH (hd _ _ (fun h => hij.ne (σ.injective h)))).resolve_right
      (by omega)
  refine ⟨σ, fun T hT => ?_⟩
  have bound (k : ℕ) (hk : k < n) : T + k * H ≤ e (σ ⟨k, hk⟩) := by
    induction k with
    | zero => simpa using hT (σ ⟨0, hk⟩)
    | succ k ih =>
      have h := (Nat.add_le_add_right (ih (by omega)) H).trans
        (hsep ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by exact Nat.lt_succ_self k))
      simpa [Nat.succ_mul, Nat.add_assoc] using h
  exact fun i => bound i.val i.isLt

private abbrev Index (n : ℕ) := Fin 2 ⊕ Fin n

private def firstTime {n : ℕ} (p : Fin n → ℕ) : Index n → ℕ :=
  Sum.elim (fun _ => 2) p

private def secondTime (n H : ℕ) : Index n → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => H)

private def release (n B : ℕ) : Index n → ℕ :=
  Sum.elim (fun g => if g = 0 then B else 2 * B + 2) (fun _ => 0)

private def tailStart (B : ℕ) : ℕ := 2 * B + 5

private def halfTail (n B : ℕ) : ℕ := (n + 1) * tailStart B + 1

private def budget (n B : ℕ) : ℕ :=
  (B + 5) + (2 * B + 7) + n * (tailStart B + 1) + n * (n + 1) * halfTail n B

private theorem budget_eq (n B : ℕ) :
    budget n B = (B + 5) + (2 * B + 7) +
      ∑ j : Fin n, (tailStart B + (j.val + 1) * (2 * halfTail n B) + 1) := by
  have h : (∑ j : Fin n, (j.val + 1)) * 2 = n * (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j + 1) n, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.add_mul,
      Finset.sum_range_id_mul_two]
    cases n <;> simp [Nat.succ_mul]
    ring
  have hterms :
      (∑ j : Fin n, (tailStart B + (j.val + 1) * (2 * halfTail n B) + 1)) =
        ∑ j : Fin n, ((tailStart B + 1) + (j.val + 1) * 2 * halfTail n B) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hterms, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h]
  simp [budget, Nat.add_assoc, smul_eq_mul]

private theorem split_of_schedule {n B : ℕ} {p : Fin n → ℕ}
    (hp : ∀ j, 0 < p j) (htotal : ∑ j, p j = 2 * B)
    {b e f : Index n → ℕ}
    (hb : ∀ j, release n B j + 1 ≤ b j)
    (he : ∀ j, b j + firstTime p j + 1 ≤ e j)
    (hf : ∀ j, e j + secondTime n (2 * halfTail n B) j ≤ f j)
    (hbb : ∀ i j, i ≠ j → Disjoint (Finset.Ico (b i) (b i + firstTime p i))
      (Finset.Ico (b j) (b j + firstTime p j)))
    (hee : ∀ i j, i ≠ j →
      Disjoint (Finset.Ico (e i) (e i + secondTime n (2 * halfTail n B) i))
        (Finset.Ico (e j) (e j + secondTime n (2 * halfTail n B) j)))
    (hbe : ∀ i j, Disjoint (Finset.Ico (b i) (b i + firstTime p i))
      (Finset.Ico (e j) (e j + secondTime n (2 * halfTail n B) j)))
    (hcost : ∑ j, (f j + 1) ≤ budget n B) :
    ∃ S : Finset (Fin n), ∑ j ∈ S, p j = B := by
  let T := tailStart B
  let H := 2 * halfTail n B
  let g₀ : Index n := .inl 0
  let g₁ : Index n := .inl 1
  have hH : 0 < H := by dsimp [H, halfTail]; omega
  have hbig : n * T + T < H := by
    simp [H, halfTail, T, Nat.add_mul]
    omega
  have hb₀ : B + 1 ≤ b g₀ := by simpa [release, g₀] using hb g₀
  have hb₁ : 2 * B + 3 ≤ b g₁ := hb g₁
  have hg₀ : b g₀ + 3 ≤ f g₀ := by
    have h := he g₀
    have h' := hf g₀
    change b g₀ + 2 + 1 ≤ e g₀ at h
    change e g₀ + 0 ≤ f g₀ at h'
    omega
  have hg₁ : b g₁ + 3 ≤ f g₁ := by
    have h := he g₁
    have h' := hf g₁
    change b g₁ + 2 + 1 ≤ e g₁ at h
    change e g₁ + 0 ≤ f g₁ at h'
    omega
  obtain ⟨σ, hσ⟩ := sorted_starts hH (fun j => e (.inr j))
    (fun i j hij => hee (.inr i) (.inr j) (by simpa using hij))
  have hcost' : f g₀ + 1 + (f g₁ + 1) + (∑ j, (f (.inr (σ j)) + 1)) ≤ budget n B := by
    rw [Equiv.sum_comp σ (fun j => f (.inr j) + 1)]
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two, g₀, g₁] using hcost
  let C (s : ℕ) (j : Fin n) := s + (j.val + 1) * H + 1
  have hbase (s : ℕ) (hs : ∀ j : Fin n, s ≤ e (.inr j)) (j : Fin n) :
      C s j ≤ f (.inr (σ j)) + 1 := by
    have h := hσ s hs j
    have h' : e (.inr (σ j)) + H ≤ f (.inr (σ j)) := hf _
    simp only [C, Nat.add_mul, one_mul]
    omega
  have hbudget : budget n B = (B + 5) + (2 * B + 7) + ∑ j, C T j := budget_eq n B
  have hshift : (∑ j, C T j) = n * T + ∑ j, C 0 j := by
    calc
      ∑ j, C T j = ∑ j, (T + C 0 j) := by simp [C, Nat.add_assoc]
      _ = _ := by simp [Finset.sum_add_distrib, smul_eq_mul]
  -- Starting a long transport early would delay the last marker by more than
  -- the maximum saving across all item completions.
  have hlate (j : Fin n) : T ≤ e (.inr j) := by
    by_contra! hj
    have hd : Disjoint (Finset.Ico (b g₁) (b g₁ + 2))
        (Finset.Ico (e (.inr j)) (e (.inr j) + H)) := hbe g₁ (.inr j)
    have h := (before_or_after (by decide : 0 < (2 : ℕ)) hH hd).resolve_left (by
      dsimp [T, tailStart] at hj
      omega)
    have hc := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      hbase 0 (fun _ => Nat.zero_le _) k
    rw [hbudget, hshift] at hcost'
    have : n * T + (2 * B + 5) < H := hbig
    omega
  have hpoint := hbase T hlate
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpoint j
  rw [hbudget] at hcost'
  have hb₀' : b g₀ = B + 1 := by omega
  have hb₁' : b g₁ = 2 * B + 3 := by omega
  -- The lower bounds exhaust the budget, so there are no gaps between long transports.
  have heq (j : Fin n) : e (.inr (σ j)) = T + j.val * H := by
    have heqsum : (∑ j, C T j) = ∑ j, (f (.inr (σ j)) + 1) := by omega
    have heqj := (Finset.sum_eq_sum_iff_of_le (fun k _ => hpoint k)).mp heqsum
      j (Finset.mem_univ j)
    have h := hσ T hlate j
    have h' : e (.inr (σ j)) + H ≤ f (.inr (σ j)) := hf _
    simp only [C, Nat.add_mul, one_mul] at heqj
    omega
  have hfinish (j : Fin n) : b (.inr j) + p j ≤ 2 * B + 3 := by
    have hbefore : b (.inr j) < T := by
      by_contra! h
      have hj : b (.inr j) < e (.inr j) := by
        have h' : b (.inr j) + p j + 1 ≤ e (.inr j) := he _
        omega
      -- The first transport would overlap the long transport in slot k.
      let k := (b (.inr j) - T) / H
      have hk : k < (σ.symm j).val := by
        change (b (.inr j) - T) / H < (σ.symm j).val
        rw [Nat.div_lt_iff_lt_mul hH]
        have he' := heq (σ.symm j)
        rw [σ.apply_symm_apply] at he'
        omega
      let i : Fin n := ⟨k, hk.trans (σ.symm j).isLt⟩
      have hlo := Nat.div_mul_le_self (b (.inr j) - T) H
      have hhi := Nat.mod_lt (b (.inr j) - T) hH
      have hmod := Nat.mod_add_div (b (.inr j) - T) H
      rw [Nat.mul_comm H] at hmod
      have hslot : b (.inr j) ∈ Finset.Ico (e (.inr (σ i))) (e (.inr (σ i)) + H) := by
        rw [heq, Finset.mem_Ico]
        change T + k * H ≤ b (.inr j) ∧ b (.inr j) < T + k * H + H
        change k * H ≤ b (.inr j) - T at hlo
        change (b (.inr j) - T) % H + k * H = b (.inr j) - T at hmod
        omega
      have hstart : b (.inr j) ∈ Finset.Ico (b (.inr j)) (b (.inr j) + p j) :=
        Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (hp j)⟩
      exact Finset.disjoint_left.mp (hbe (.inr j) (.inr (σ i))) hstart hslot
    have hsep : Disjoint (Finset.Ico (b (.inr j)) (b (.inr j) + p j))
        (Finset.Ico (b g₁) (b g₁ + 2)) := hbb (.inr j) g₁ (by simp [g₁])
    exact ((before_or_after (hp j) (by decide) hsep).resolve_right
      (by dsimp [T, tailStart] at hbefore; omega)).trans_eq hb₁'
  let S := Finset.univ.filter fun j : Fin n => b (.inr j) + p j ≤ B + 1
  have hd (i j : Fin n) (hij : i ≠ j) :
      Disjoint (Finset.Ico (b (.inr i)) (b (.inr i) + p i))
        (Finset.Ico (b (.inr j)) (b (.inr j) + p j)) :=
    hbb (.inr i) (.inr j) (by simpa using hij)
  have hl : ∑ j ∈ S, p j ≤ B := by
    have h := sum_le_window S (l := 1) (u := B + 1) (fun j hj =>
      ⟨hb (.inr j), (Finset.mem_filter.mp hj).2⟩) hd
    omega
  have hr : ∑ j ∈ Sᶜ, p j ≤ B := by
    have h := sum_le_window Sᶜ (l := B + 3) (u := 2 * B + 3) (fun j hj => by
      have hn : ¬ b (.inr j) + p j ≤ B + 1 := by simpa [S] using hj
      have hsep : Disjoint (Finset.Ico (b (.inr j)) (b (.inr j) + p j))
          (Finset.Ico (b g₀) (b g₀ + 2)) := hbb (.inr j) g₀ (by simp [g₀])
      have hs := (before_or_after (hp j) (by decide) hsep).resolve_left (by rwa [hb₀'])
      exact ⟨by omega, hfinish j⟩) hd
    omega
  have hs := Finset.sum_add_sum_compl S p
  exact ⟨S, by omega⟩

private def marker (r : ℕ) : ℕ × ℕ × ℕ × ℕ := (2, 0, r, 1)

private def item (H w : ℕ) : ℕ × ℕ × ℕ × ℕ := (w, H, 0, 1)

private def instanceOf (xs : List ℕ) (B : ℕ) :
    RobotFlowShopThreeMachinesWeightedTardinessInstance :=
  (marker B :: marker (2 * B + 2) :: xs.map (item (2 * halfTail xs.length B)),
    budget xs.length B)

private def jobEquiv (xs : List ℕ) (B : ℕ) : Index xs.length ≃ Job (instanceOf xs B) :=
  finSumFinEquiv.trans (finCongr (by simp [instanceOf]; omega))

private theorem job_fields (xs : List ℕ) (B : ℕ) (i : Index xs.length) :
    (instanceOf xs B).1.get (jobEquiv xs B i) =
      (firstTime xs.get i, secondTime xs.length (2 * halfTail xs.length B) i,
        release xs.length B i, 1) := by
  rcases i with g | j
  · fin_cases g <;> rfl
  · have hj : j.val + 1 + 1 < (instanceOf xs B).1.length := by
      simp [instanceOf]
    have h : jobEquiv xs B (.inr j) = ⟨j.val + 1 + 1, hj⟩ := by
      apply Fin.ext
      change (jobEquiv xs B (.inr j)).val = j.val + 2
      simp [jobEquiv, finSumFinEquiv_apply_right, Nat.add_comm]
    rw [h]
    simp [instanceOf, List.get_eq_getElem, item, firstTime, secondTime, release]

private theorem schedule_of_split {n B : ℕ} {p : Fin n → ℕ}
    (hp : ∀ j, 0 < p j) (htotal : ∑ j, p j = 2 * B)
    (S : Finset (Fin n)) (hS : ∑ j ∈ S, p j = B) :
    ∃ a b c e f : Index n → ℕ,
      (∀ j, a j + 1 ≤ b j ∧ b j + firstTime p j ≤ c j ∧ c j + 1 ≤ e j ∧
        e j + secondTime n (2 * halfTail n B) j ≤ f j) ∧
      Function.Injective a ∧ Function.Injective c ∧ Function.Injective f ∧
      (∀ i j, i ≠ j → Disjoint (Finset.Ico (b i) (b i + firstTime p i))
        (Finset.Ico (b j) (b j + firstTime p j))) ∧
      (∀ i j, i ≠ j →
        Disjoint (Finset.Ico (e i) (e i + secondTime n (2 * halfTail n B) i))
          (Finset.Ico (e j) (e j + secondTime n (2 * halfTail n B) j))) ∧
      (∀ i j, Disjoint (Finset.Ico (b i) (b i + firstTime p i))
        (Finset.Ico (e j) (e j + secondTime n (2 * halfTail n B) j))) ∧
      (∀ j, release n B j ≤ a j) ∧ ∑ j, (f j + 1) ≤ budget n B := by
  classical
  let T := tailStart B
  let H := 2 * halfTail n B
  have hH : 2 ≤ H := by dsimp [H, halfTail]; omega
  -- Pack each half in index order, leaving exactly the two marker slots free.
  let side (j : Fin n) := if j ∈ S then S else Sᶜ
  let prior (j : Fin n) := (side j).filter (· < j)
  let offset (j : Fin n) := ∑ k ∈ prior j, p k
  have hS' : ∑ j ∈ Sᶜ, p j = B := by
    have h := Finset.sum_add_sum_compl S p
    omega
  have mem_side (j : Fin n) : j ∈ side j := by by_cases hj : j ∈ S <;> simp [side, hj]
  have offset_le (j : Fin n) (A : Finset (Fin n)) (hA : j ∈ A) (hpA : prior j ⊆ A) :
      offset j + p j ≤ ∑ k ∈ A, p k := by
    have hj : j ∉ prior j := by simp [prior]
    calc
      offset j + p j = ∑ k ∈ insert j (prior j), p k := by
        rw [Finset.sum_insert hj, add_comm]
      _ ≤ ∑ k ∈ A, p k :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset hA hpA)
  have hcap (j : Fin n) : offset j + p j ≤ B := by
    have h := offset_le j (side j) (mem_side j) (Finset.filter_subset _ _)
    by_cases hj : j ∈ S <;> simpa [side, hj, hS, hS'] using h
  have before (i j : Fin n) (hij : i < j) (hs : side i = side j) :
      offset i + p i ≤ offset j := by
    apply offset_le i (prior j)
    · exact Finset.mem_filter.mpr ⟨hs ▸ mem_side i, hij⟩
    · intro k hk
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hs ▸ hm, hl.trans hij⟩
  let start (j : Fin n) := if j ∈ S then 1 else B + 3
  let b : Index n → ℕ := Sum.elim (fun g => release n B (.inl g) + 1)
    (fun j => start j + offset j)
  let c (j : Index n) := b j + firstTime p j
  let e : Index n → ℕ := Sum.elim (fun g => c (.inl g) + 1) (fun j => T + j.val * H)
  let f (j : Index n) := e j + secondTime n H j
  have hwindow (j : Fin n) : start j ≤ b (.inr j) ∧ c (.inr j) ≤ start j + B := by
    change start j ≤ start j + offset j ∧ start j + offset j + p j ≤ start j + B
    constructor <;> have := hcap j <;> omega
  have hc (j : Index n) : c j ≤ T := by
    rcases j with g | j
    · fin_cases g <;> simp [c, b, firstTime, release, T, tailStart]
      omega
    · have h := (hwindow j).2
      dsimp [start, T, tailStart] at h ⊢
      split_ifs at h <;> omega
  have hcItem (j : Fin n) : c (.inr j) + 1 ≤ T := by
    have h := (hwindow j).2
    dsimp [start, T, tailStart] at h ⊢
    split_ifs at h <;> omega
  have hbpos (j : Index n) : 0 < b j := by
    rcases j with g | j
    · simp [b]
    · have h := (hwindow j).1
      dsimp [start] at h
      split_ifs at h <;> omega
  have hfirst (j : Index n) : b j < c j := by
    rcases j with g | j
    · change b (.inl g) < b (.inl g) + 2
      omega
    · change b (.inr j) < b (.inr j) + p j
      exact Nat.lt_add_of_pos_right (hp j)
  have hsep : ∀ i j : Index n, i ≠ j → c i ≤ b j ∨ c j ≤ b i := by
    have gate_item (g : Fin 2) (j : Fin n) :
        c (.inl g) ≤ b (.inr j) ∨ c (.inr j) ≤ b (.inl g) := by
      obtain ⟨hl, hu⟩ := hwindow j
      change release n B (.inl g) + 1 + 2 ≤ b (.inr j) ∨
        c (.inr j) ≤ release n B (.inl g) + 1
      by_cases hj : j ∈ S <;> fin_cases g <;>
        simp [start, hj, release] at hl hu ⊢ <;> omega
    rintro (g | i) (h | j) hne
    · fin_cases g <;> fin_cases h <;>
        simp [c, b, firstTime, release] at hne ⊢ <;> omega
    · exact gate_item g j
    · exact (gate_item h i).symm
    · have hij : i ≠ j := fun he => hne (congrArg Sum.inr he)
      have same (hside : side i = side j) (hoff : start i = start j) :
          c (.inr i) ≤ b (.inr j) ∨ c (.inr j) ≤ b (.inr i) := by
        change start i + offset i + p i ≤ start j + offset j ∨
          start j + offset j + p j ≤ start i + offset i
        rcases lt_or_gt_of_ne hij with h | h
        · have := before i j h hside
          omega
        · have := before j i h hside.symm
          omega
      obtain ⟨hil, hiu⟩ := hwindow i
      obtain ⟨hjl, hju⟩ := hwindow j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · exact same (by simp [side, hi, hj]) (by simp [start, hi, hj])
      · simp [start, hi, hj] at hiu hjl
        omega
      · simp [start, hi, hj] at hil hju
        omega
      · exact same (by simp [side, hi, hj]) (by simp [start, hi, hj])
  have tail_before (i j : Fin n) (hij : i < j) :
      T + i.val * H + H ≤ T + j.val * H := by
    have h := Nat.mul_le_mul_right H (show i.val + 1 ≤ j.val from hij)
    simpa [Nat.succ_mul, Nat.add_assoc] using Nat.add_le_add_left h T
  refine ⟨fun j => b j - 1, b, c, e, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨(Nat.sub_add_cancel (hbpos j)).le, le_rfl, ?_, le_rfl⟩
    rcases j with g | j
    · exact le_rfl
    · exact (hcItem j).trans (Nat.le_add_right _ _)
  · intro i j hij
    change b i - 1 = b j - 1 at hij
    have he : b i = b j := by
      have hi := hbpos i
      have hj := hbpos j
      omega
    by_contra hn
    rcases hsep i j hn with h | h
    · exact (hfirst i).not_ge (h.trans_eq he.symm)
    · exact (hfirst j).not_ge (h.trans_eq he)
  · intro i j hij
    by_contra hn
    rcases hsep i j hn with h | h <;> have := hfirst i <;> have := hfirst j <;> omega
  · have gate (g : Fin 2) : f (.inl g) ≤ T + 1 := by
      have h := hc (.inl g)
      change c (.inl g) + 1 + 0 ≤ T + 1
      omega
    rintro (g | i) (h | j) heq
    · fin_cases g <;> fin_cases h <;>
        simp [f, e, c, b, release, firstTime, secondTime] at heq ⊢ <;> omega
    · have hl := gate g
      change f (.inl g) = T + j.val * H + H at heq
      omega
    · have hl := gate h
      change T + i.val * H + H = f (.inl h) at heq
      omega
    · apply congrArg Sum.inr
      by_contra hn
      change T + i.val * H + H = T + j.val * H + H at heq
      rcases lt_or_gt_of_ne hn with h | h
      · have := tail_before i j h
        omega
      · have := tail_before j i h
        omega
  · intro i j h
    exact (hsep i j h).elim disjoint_of_before (fun h => (disjoint_of_before h).symm)
  · rintro (g | i) (h | j) hne
    · simp [secondTime]
    · simp [secondTime]
    · simp [secondTime]
    · have hij : i ≠ j := fun he => hne (congrArg Sum.inr he)
      rcases lt_or_gt_of_ne hij with h | h
      · exact disjoint_of_before (tail_before i j h)
      · exact (disjoint_of_before (tail_before j i h)).symm
  · rintro i (g | j)
    · simp [secondTime]
    · exact disjoint_of_before ((hc i).trans (Nat.le_add_right _ _))
  · rintro (g | j)
    · change release n B (.inl g) ≤ release n B (.inl g) + 1 - 1
      omega
    · exact Nat.zero_le _
  · rw [budget_eq, Fintype.sum_sum_type, Fin.sum_univ_two]
    apply le_of_eq
    apply congrArg₂ Nat.add
    · rfl
    · apply Finset.sum_congr rfl
      intro j _
      change T + j.val * H + H + 1 = T + (j.val + 1) * H + 1
      rw [Nat.add_mul, one_mul, Nat.add_assoc T]

private theorem instanceOf_correct (xs : List ℕ) (B : ℕ)
    (hp : ∀ x ∈ xs, 0 < x) (hs : xs.sum = 2 * B) :
    robotFlowShopThreeMachinesUnitReleaseCompletionDec (bitEncode (instanceOf xs B)) = true ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = B := by
  classical
  let E := jobEquiv xs B
  let I := instanceOf xs B
  have hweight (j : Job I) : (I.1.get j).2.2.2 = 1 := by
    obtain ⟨i, rfl⟩ := E.surjective j
    rw [show I.1.get (E i) = _ from job_fields xs B i]
  have hw : WellFormed I := by
    intro x hx
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hx
    exact hj ▸ hweight j
  have hpos (j : Fin xs.length) : 0 < xs.get j := hp _ (List.get_mem _ _)
  have htotal : ∑ j, xs.get j = 2 * B := (Fin.sum_univ_getElem xs).trans hs
  have hl : (List.finRange xs.length).map xs.get = xs := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hsub : (∃ s : List ℕ, s.Sublist xs ∧ s.sum = B) ↔
      ∃ S : Finset (Fin xs.length), ∑ j ∈ S, xs.get j = B := by
    have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange xs.length) xs.get B
    rw [hl] at hsub
    exact hsub.trans ⟨fun ⟨S, _, hS⟩ => ⟨S, hS⟩,
      fun ⟨S, hS⟩ => ⟨S, fun j _ => List.mem_finRange j, hS⟩⟩
  rw [hsub]
  change robotFlowShopThreeMachinesUnitReleaseCompletionDec (bitEncode I) = true ↔ _
  simp only [robotFlowShopThreeMachinesUnitReleaseCompletionDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and]
  constructor
  · rintro ⟨a, b, c, e, f, ⟨horder, _, _, _, hbb, hee, hbe⟩, hr, hc⟩
    simp only [hweight, one_mul] at hc
    refine split_of_schedule hpos htotal (b := b ∘ E) (e := e ∘ E) (f := f ∘ E)
      (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun i j h => ?_) (fun i j h => ?_)
      (fun i j => ?_) ?_
    · have h := hr (E j)
      change (I.1.get (E j)).2.2.1 ≤ a (E j) at h
      rw [show I.1.get (E j) = _ from job_fields xs B j] at h
      exact (Nat.succ_le_succ h).trans (horder (E j)).1
    · have h := (horder (E j)).2
      rw [show I.1.get (E j) = _ from job_fields xs B j] at h
      exact (Nat.succ_le_succ h.1).trans h.2.1
    · simpa only [Function.comp_apply, E, I, job_fields] using (horder (E j)).2.2.2
    · simpa only [Function.comp_apply, E, I, job_fields] using hbb _ _ (E.injective.ne h)
    · simpa only [Function.comp_apply, E, I, job_fields] using hee _ _ (E.injective.ne h)
    · simpa only [Function.comp_apply, E, I, job_fields] using hbe (E i) (E j)
    · simp only [Function.comp_apply]
      rw [Equiv.sum_comp E (fun j => f j + 1)]
      exact hc
  · rintro ⟨S, hS⟩
    obtain ⟨a, b, c, e, f, ho, ha, hc, hf, hbb, hee, hbe, hr, hcost⟩ :=
      schedule_of_split hpos htotal S hS
    refine ⟨a ∘ E.symm, b ∘ E.symm, c ∘ E.symm, e ∘ E.symm, f ∘ E.symm,
      ⟨?_, ha.comp E.symm.injective, hc.comp E.symm.injective, hf.comp E.symm.injective,
        ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j
      obtain ⟨i, rfl⟩ := E.surjective j
      simpa only [Function.comp_apply, E.symm_apply_apply, E, I, job_fields] using ho i
    · intro j k h
      obtain ⟨i, rfl⟩ := E.surjective j
      obtain ⟨l, rfl⟩ := E.surjective k
      simpa only [Function.comp_apply, E.symm_apply_apply, E, I, job_fields] using
        hbb i l (fun he => h (congrArg E he))
    · intro j k h
      obtain ⟨i, rfl⟩ := E.surjective j
      obtain ⟨l, rfl⟩ := E.surjective k
      simpa only [Function.comp_apply, E.symm_apply_apply, E, I, job_fields] using
        hee i l (fun he => h (congrArg E he))
    · intro j k
      obtain ⟨i, rfl⟩ := E.surjective j
      obtain ⟨l, rfl⟩ := E.surjective k
      simpa only [Function.comp_apply, E.symm_apply_apply, E, I, job_fields] using hbe i l
    · intro j
      obtain ⟨i, rfl⟩ := E.surjective j
      simpa only [releaseDate, Function.comp_apply, E.symm_apply_apply, E, I, job_fields] using hr i
    · simp only [hweight, one_mul, Function.comp_apply]
      rw [Equiv.sum_comp E.symm (fun j => f j + 1)]
      exact hcost

/-! ### Encoding the jobs and the completion bound -/

open PolynomialEncoding.FrameLoop PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open BitstringEncoding (delimit undelimitBlocks)
open DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)

private def jobBits (p q r : Bits) : Bits :=
  delimit (delimit p ++ (delimit q ++ (delimit r ++ encodeNat 1)))

private theorem jobBits_encode (a b c : ℕ) :
    jobBits (encodeNat a) (encodeNat b) (encodeNat c) =
      delimit (bitEncode (a, b, c, (1 : ℕ))) := by
  have pair {α β : Type} [MetaMathlibExt.BitstringEncoding α]
      [MetaMathlibExt.BitstringEncoding β] (x : α) (y : β) :
      bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [jobBits, pair, BinaryNatEncoding.bitEncode_nat]

private theorem polyJobBits {p q r : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q)
    (hr : IsPolyTime r) : IsPolyTime fun x => jobBits (p x) (q x) (r x) :=
  (polyPack hp (polyPack hq (polyPack hr (polyConst (encodeNat 1))))).comp polyDelimit

private def chunk (q p : Bits) : Bits :=
  if p.isEmpty then [] else jobBits p q (encodeNat 0)

private def readChunk (w : Bits) : Bits := chunk (firstFrame w) (firstFrame (afterFrame w))

private theorem polyReadChunk : IsPolyTime readChunk :=
  polyIte ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty) (polyConst [])
    (polyJobBits (polyAfterFrame.comp polyFirstFrame) polyFirstFrame (polyConst (encodeNat 0)))

-- Padding pays for each item that moves from the input queue to the output.
private noncomputable def buffer (P : Polynomial ℕ) (w out : Bits) : Bits :=
  delimit (List.replicate ((Polynomial.X * P).eval w.length) false) ++ (delimit w ++ out)

private def unread (s : Bits) : Bits := firstFrame (afterFrame s)

private def written (s : Bits) : Bits := afterFrame (afterFrame s)

private theorem unread_buffer (P : Polynomial ℕ) (w out : Bits) :
    unread (buffer P w out) = w := by
  simp only [unread, buffer, afterFrame_delimit, firstFrame_delimit]

private theorem written_buffer (P : Polynomial ℕ) (w out : Bits) :
    written (buffer P w out) = out := by
  simp only [written, buffer, afterFrame_delimit]

private noncomputable def writeNext (P : Polynomial ℕ) (s : Bits) : Bits :=
  let w := unread s
  buffer P (delimit (firstFrame w) ++ afterFrame (afterFrame w)) (written s ++ readChunk w)

private noncomputable def writeStep (P : Polynomial ℕ) (s : Bits) : Bits :=
  if (afterFrame (unread s)).isEmpty then s
  else if decide ((writeNext P s).length ≤ s.length) then writeNext P s else s

private theorem polyBuffer (P : Polynomial ℕ) {w out : Bits → Bits} (hw : IsPolyTime w)
    (ho : IsPolyTime out) : IsPolyTime fun s => buffer P (w s) (out s) :=
  polyPack (hw.comp (polySize (Polynomial.X * P))) (polyPack hw ho)

private theorem polyWritten : IsPolyTime written := polyAfterFrame.comp polyAfterFrame

private theorem polyWriteStep (P : Polynomial ℕ) : IsPolyTime (writeStep P) := by
  have hu : IsPolyTime unread := polyAfterFrame.comp polyFirstFrame
  have hn := polyBuffer P (polyPack (hu.comp polyFirstFrame) (hu.comp polyWritten))
    (polyAppend polyWritten (hu.comp polyReadChunk))
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyIte ((hu.comp polyAfterFrame).comp polyIsEmpty) hid
    (polyIte ((polyPair hid hn).comp polyLengthLe) hn hid)

private theorem run_writer (P : Polynomial ℕ)
    (hP : ∀ w, (readChunk w).length ≤ P.eval w.length)
    (q : Bits) (ps : List Bits) (out : Bits) (k : ℕ) (hk : ps.length ≤ k) :
    written ((writeStep P)^[k] (buffer P (delimit q ++ (ps.map delimit).flatten) out)) =
      out ++ ps.flatMap (chunk q) := by
  induction ps generalizing out k with
  | nil =>
    have hs : writeStep P (buffer P (delimit q ++ []) out) =
        buffer P (delimit q ++ []) out := by
      rw [writeStep, unread_buffer, afterFrame_delimit]
      rfl
    rw [List.map_nil, List.flatten_nil, Function.iterate_fixed hs, written_buffer]
    simp
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let w := delimit q ++ (ps.map delimit).flatten
      let v := delimit q ++ (delimit p ++ (ps.map delimit).flatten)
      have hlt : w.length + 1 ≤ v.length := by
        simp only [w, v, List.length_append, length_delimit]
        omega
      have hp : (chunk q p).length ≤ P.eval v.length := by simpa [readChunk, v] using hP v
      have hg := TM2Composition.eval_mono P (show w.length ≤ v.length by omega)
      have hm := Nat.mul_le_mul (show w.length ≤ v.length - 1 by omega) hg
      have hs : (v.length - 1) * P.eval v.length + P.eval v.length =
          v.length * P.eval v.length := by
        rw [← Nat.succ_mul, show (v.length - 1).succ = v.length by omega]
      have hlen : (buffer P w (out ++ chunk q p)).length ≤ (buffer P v out).length := by
        simp only [buffer, length_delimit, List.length_append, List.length_replicate,
          Polynomial.eval_mul, Polynomial.eval_X]
        omega
      have he : writeStep P (buffer P v out) = buffer P w (out ++ chunk q p) := by
        have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
          cases p <;> rfl
        have hn : writeNext P (buffer P v out) = buffer P w (out ++ chunk q p) := by
          simp only [writeNext, unread_buffer, written_buffer, readChunk, v, firstFrame_delimit,
            afterFrame_delimit, w]
        have hmore : (afterFrame v).isEmpty = false := by
          rw [show afterFrame v = _ from afterFrame_delimit q _, hne]
        rw [writeStep, unread_buffer, hmore, hn]
        simp [hlen]
      change written ((writeStep P)^[k + 1] (buffer P v out)) = _
      rw [Function.iterate_succ_apply, he, ih _ _ (by simpa using hk)]
      simp [List.append_assoc]

private def allItems (q w : Bits) : Bits :=
  ((undelimitBlocks w).getD []).flatMap (chunk q)

private theorem polyAllItems {q w : Bits → Bits} (hq : IsPolyTime q) (hw : IsPolyTime w) :
    IsPolyTime fun x => allItems (q x) (w x) := by
  obtain ⟨P, hP⟩ := polyReadChunk.length_bound
  have hi := IsPolyTime.iterate (polyWriteStep P) 0 (fun s => by
    simp only [length_bitEncode_bits, writeStep, decide_eq_true_eq]
    split_ifs <;> omega)
  have h := polyIte (hw.comp polyUndelimitBlocksIsSome)
    (((polyBuffer P (polyPack hq hw) (polyConst [])).comp hi).comp polyWritten)
    (polyConst [])
  convert h using 2 with x
  simp only [Function.comp_apply, allItems]
  cases he : undelimitBlocks (w x) with
  | none => simp
  | some ps =>
    have hframes : w x = (ps.map delimit).flatten :=
      PolynomialEncoding.blocks_decode_sound
        (show undelimitBlocksAux (w x).length (w x) = some ps from he)
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [hframes, run_writer P hP, List.nil_append]
    rw [length_bitEncode_bits]
    have hl := length_le_length_flatten_delimit ps
    simp only [buffer, List.length_append, length_delimit]
    omega

private def targetBits := field true false
private def weightsBits := field false true

private def countOnes := blocks [] (fun _ => []) (fun last =>
  if last.isSome then delimit (encodeNat 1) else [])

private theorem countOnes_encode (as : List ℕ) :
    countOnes (bitEncode as) = bitEncode (List.replicate (as.filter (· != 0)).length (1 : ℕ)) := by
  induction as with
  | nil => simp [countOnes, bitEncode_eq_flatMap]
  | cons a as ih =>
    rw [bitEncode_cons]
    change countOnes (delimit (encodeNat a) ++ bitEncode as) = _
    unfold countOnes at ih ⊢
    rw [blocks_frame, ih]
    by_cases h : a = 0
    · subst a
      simp [show encodeNat 0 = [] from Emit3.encodeNat_eq_nil.mpr rfl]
    · cases he : encodeNat a with
      | nil => exact (h (Emit3.encodeNat_eq_nil.mp he)).elim
      | cons b bs =>
        simp [h, List.replicate_succ, bitEncode_cons, BinaryNatEncoding.bitEncode_nat]

private def listSum (x : Bits) : Bits := targetBits (Partition.reduceToSubsetSum x)

private theorem polyListSum : IsPolyTime listSum :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)

private theorem listSum_encode (xs : List ℕ) : listSum (bitEncode xs) = encodeNat xs.sum := by
  simp [listSum, targetBits, Partition.reduceToSubsetSum, encodeSS, field_delimit]

private def count (x : Bits) : ℕ :=
  decodeNat (listSum (countOnes (weightsBits x)))

private def capacity (x : Bits) : ℕ := decodeNat (targetBits x)

private theorem polyCountBits :
    IsPolyTime fun x => listSum (countOnes (weightsBits x)) :=
  ((polyField false true).comp (show IsPolyTime countOnes from polyBlocks _ _ _)).comp polyListSum

private def BinaryTime (f : Bits → ℕ) : Prop :=
  IsPolyTime fun x => encodeNat (f x)

private theorem BinaryTime.const (n : ℕ) : BinaryTime (fun _ => n) := polyConst _

private theorem BinaryTime.add {f g : Bits → ℕ} (hf : BinaryTime f) (hg : BinaryTime g) :
    BinaryTime fun x => f x + g x := by
  simpa [BinaryTime, Computability.decode_encodeNat] using polyEncodeAdd hf hg

private theorem BinaryTime.mul {f g : Bits → ℕ} (hf : BinaryTime f) (hg : BinaryTime g) :
    BinaryTime fun x => f x * g x := by
  simpa [BinaryTime, Computability.decode_encodeNat] using polyEncodeMul hf hg

private theorem binaryTime_decode {f : Bits → Bits} (hf : IsPolyTime f) :
    BinaryTime fun x => decodeNat (f x) := by
  simpa [BinaryTime, decode_encodeNat] using polyEncodeAdd hf (polyConst (encodeNat 0))

private theorem polyCount : BinaryTime count := binaryTime_decode polyCountBits

private theorem polyCapacity : BinaryTime capacity := binaryTime_decode (polyField true false)

private theorem polyTailStart : BinaryTime fun x => tailStart (capacity x) :=
  ((BinaryTime.const 2).mul polyCapacity).add (BinaryTime.const 5)

private theorem polyHalfTail : BinaryTime fun x => halfTail (count x) (capacity x) :=
  (((polyCount.add (BinaryTime.const 1)).mul polyTailStart).add (BinaryTime.const 1))

private theorem polyBudget : BinaryTime fun x => budget (count x) (capacity x) :=
  (((polyCapacity.add (BinaryTime.const 5)).add
      (((BinaryTime.const 2).mul polyCapacity).add (BinaryTime.const 7))).add
    (polyCount.mul (polyTailStart.add (BinaryTime.const 1)))).add
      ((polyCount.mul (polyCount.add (BinaryTime.const 1))).mul polyHalfTail)

private def reframe (x : Bits) : Bits :=
  let B := capacity x
  let n := count x
  let H := 2 * halfTail n B
  delimit (jobBits (encodeNat 2) (encodeNat 0) (encodeNat B) ++
    (jobBits (encodeNat 2) (encodeNat 0) (encodeNat (2 * B + 2)) ++
      allItems (encodeNat H) (weightsBits x))) ++ encodeNat (budget n B)

private theorem polyReframe : IsPolyTime reframe := by
  have g₀ := polyJobBits (polyConst (encodeNat 2)) (polyConst (encodeNat 0)) polyCapacity
  have g₁ := polyJobBits (polyConst (encodeNat 2)) (polyConst (encodeNat 0))
    (((BinaryTime.const 2).mul polyCapacity).add (BinaryTime.const 2))
  have items := polyAllItems ((BinaryTime.const 2).mul polyHalfTail) (polyField false true)
  exact polyPack (polyAppend g₀ (polyAppend g₁ items)) polyBudget

private theorem allItems_encode (xs : List ℕ) (H : ℕ) :
    allItems (encodeNat H) (bitEncode xs) = bitEncode ((xs.filter (· != 0)).map (item H)) := by
  have h : undelimitBlocks (bitEncode xs) = some (xs.map encodeNat) := by
    change undelimitBlocks (((xs.map encodeNat).map delimit).flatten) = _
    exact undelimitBlocks_flatten_delimit _
  simp only [allItems, h, Option.getD_some]
  clear h
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    by_cases ha : a = 0
    · subst a
      rfl
    · have he : (encodeNat a).isEmpty = false := by
        cases h : encodeNat a with
        | nil => exact (ha (Emit3.encodeNat_eq_nil.mp h)).elim
        | cons b bs => rfl
      have hfilter : (a :: as).filter (· != 0) = a :: as.filter (· != 0) := by
        simp [ha]
      rw [hfilter, List.map_cons, bitEncode_cons]
      simp only [chunk, he, Bool.false_eq_true, ↓reduceIte, jobBits_encode, item]

private theorem reframe_encode (xs : List ℕ) (B : ℕ) :
    reframe (encodeSS xs B) = bitEncode (instanceOf (xs.filter (· != 0)) B) := by
  have h : encodeSS xs B = delimit (encodeNat B) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  have hb : capacity (encodeSS xs B) = B := by
    simp [capacity, targetBits, h, field_delimit, decode_encodeNat]
  have hw : weightsBits (encodeSS xs B) = bitEncode xs := by simp [weightsBits, h, field_delimit]
  have hn : count (encodeSS xs B) = (xs.filter (· != 0)).length := by
    simp [count, hw, countOnes_encode, listSum_encode, List.sum_replicate, smul_eq_mul,
      decode_encodeNat]
  simp only [reframe, hb, hw, hn, allItems_encode, instanceOf]
  have encodeShop (jobs : List (ℕ × ℕ × ℕ × ℕ)) (K : ℕ) :
      bitEncode (jobs, K) = delimit (bitEncode jobs) ++ encodeNat K := rfl
  rw [encodeShop, bitEncode_cons, bitEncode_cons]
  simp only [jobBits_encode, marker]

private theorem reframe_correct (as : List ℕ) :
    Partition.partitionDec (bitEncode as) =
      robotFlowShopThreeMachinesUnitReleaseCompletionDec (reframe (Partition.reduceToSubsetSum
        (bitEncode as))) := by
  let ws := as.map (· * 2)
  have hp : ∀ x ∈ ws.filter (· != 0), 0 < x := fun x hx =>
    Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp hx).2)
  have hs : (ws.filter (· != 0)).sum = 2 * as.sum := by
    have hsum : ws.sum = as.sum * 2 := by
      simpa [ws] using List.sum_map_mul_right as id 2
    rw [List.sum_filter_bne_zero, hsum, Nat.mul_comm]
  rw [Partition.reduceToSubsetSum, bitDecode_bitEncode, reframe_encode]
  change _ = robotFlowShopThreeMachinesUnitReleaseCompletionDec
    (bitEncode (instanceOf (ws.filter (· != 0)) as.sum))
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode, Partition.feasible_iff_doubled_sublist,
    instanceOf_correct _ _ hp hs]
  constructor
  · rintro ⟨s, h, hs⟩
    exact ⟨s.filter (· != 0), h.filter _, (List.sum_filter_bne_zero s).trans hs⟩
  · rintro ⟨s, h, hs⟩
    exact ⟨s, h.trans List.filter_sublist, hs⟩

private theorem subsetSum_reduction :
    PolyManyOneRed subsetSumDec robotFlowShopThreeMachinesUnitReleaseCompletionDec := by
  refine ⟨reframe ∘ Partition.reduceToSubsetSum ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyReframe), ?_⟩
  intro x
  obtain ⟨as, he⟩ : ∃ as : List ℕ, Partition.reduceFromSubsetSum x = bitEncode as := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  simpa only [Function.comp_apply, he, Partition.reduceFromSubsetSum_correct x] using
    reframe_correct as

/-- **SAT reduces to ROBOT FLOW SHOP, TOTAL COMPLETION TIME WITH RELEASE DATES
`F3;R1|p_ij=1;t_ik;r_i|ΣC_i`.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem satDec_polyManyOneRed_robotFlowShopThreeMachinesUnitReleaseCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesUnitReleaseCompletionDec
    := by
  exact (subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans subsetSum_reduction

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion
