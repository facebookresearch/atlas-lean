/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RegularPairing
import MathlibExt.NumberTheory.DivisorCountParity
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Kernel vectors with bounded support in a regular pairing

A nonempty support and all its incident edges use strictly fewer vertices than edges:
outside the support every vertex they touch is hit at least twice. Count such configurations
by first specifying the vertices and then the labelled stubs inside them.
-/

namespace MathlibExt.Combinatorics.RegularPairing

open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted Finset Equiv

private abbrev H (n d : ℕ) := HalfEdge (fun _ : Fin n ↦ d)
private abbrev P (n d : ℕ) := Matching (fun _ : Fin n ↦ d)
variable {n d m r p : ℕ}

private def slots (d : ℕ) (T : Finset (Fin n)) : Finset (H n d) := T.sigma fun _ ↦ univ

private lemma mem_slots (T : Finset (Fin n)) (x : H n d) : x ∈ slots d T ↔ x.1 ∈ T := by
  simp [slots]

private lemma card_slots (d : ℕ) (T : Finset (Fin n)) : #(slots d T) = #T * d := by
  simp [slots]

private def closed (U : Finset (H n d)) (σ : P n d) := ∀ x ∈ U, σ.val x ∈ U

variable [NeZero p]

private def supp (x : Fin n → ZMod p) := univ.filter (fun i ↦ x i ≠ 0)

private lemma witness (hd : 3 ≤ d) {σ : P n d} {x : Fin n → ZMod p}
    (hx : x ∈ kernel p σ) (hne : x ≠ 0) :
    ∃ U : Finset (H n d), closed U σ ∧ supp x ⊆ U.image Sigma.fst ∧
      #(U.image Sigma.fst) * 2 < #U ∧ #U ≤ 2 * (#(supp x) * d) := by
  let V := slots d (supp x)
  let U := V ∪ V.image σ.val
  let T := U.image Sigma.fst
  have mem (y : H n d) : y ∈ V ↔ x y.1 ≠ 0 := by simp [V, mem_slots, supp]
  have pair : closed U σ := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    rw [(σ.prop z).2]; exact mem_union_left _ hz
  have sub : supp x ⊆ T := fun i hi ↦ mem_image.mpr
    ⟨⟨i, ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) hd⟩⟩, mem_union_left _
      ((mem_slots _ _).mpr hi), rfl⟩
  refine ⟨U, pair, sub, ?_, ?_⟩
  · have count (i : Fin n) (hi : i ∈ T) :
        2 + (if i ∈ supp x then 1 else 0) ≤ #(U.filter fun y ↦ y.1 = i) := by
      by_cases h : i ∈ supp x
      · rw [ite_eq_left h]
        have le : slots d {i} ⊆ U.filter (fun y ↦ y.1 = i) := by
          intro y hy
          have e := mem_singleton.mp ((mem_slots _ _).mp hy)
          exact mem_filter.mpr ⟨mem_union_left _ ((mem_slots _ _).mpr (e.symm ▸ h)), e⟩
        exact le_trans (by simpa [card_slots] using hd) (card_le_card le)
      rw [ite_eq_right h, add_zero]
      obtain ⟨⟨a, t⟩, ht, rfl⟩ := mem_image.mp hi
      have nonzero : x (σ.val ⟨a, t⟩).1 ≠ 0 := by
        rcases mem_union.mp ht with hv | hv
        · exact (h ((mem_slots _ _).mp hv)).elim
        obtain ⟨z, hz, he⟩ := mem_image.mp hv
        rw [← he, (σ.prop z).2]; exact (mem z).mp hz
      by_contra! lt
      have small : #(U.filter fun y ↦ y.1 = a) ≤ 1 := Nat.le_of_lt_succ lt
      apply nonzero
      have row := (mem_filter.mp hx).2 a
      rw [sum_eq_single t] at row
      · exact row
      · intro j _ hj; by_contra h'
        have hu := pair _ (mem_union_left _ ((mem _).mpr h'))
        rw [(σ.prop _).2] at hu
        have eq := card_le_one_iff.mp small (mem_filter.mpr ⟨hu, rfl⟩) (mem_filter.mpr ⟨ht, rfl⟩)
        exact hj (by simpa using eq)
      · simp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have pos : 0 < #(supp x) := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have lower := sum_le_sum count
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole,
      show T.filter (· ∈ supp x) = supp x by
        ext; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h ↦ sub h,
      ← card_eq_sum_card_fiberwise (f := Sigma.fst) (s := U) (t := T)
        (fun _ hy ↦ mem_image_of_mem _ hy)] at lower
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) lower
  · apply (card_union_le ..).trans
    rw [card_image_of_injective _ σ.val.injective, two_mul, show #V = _ from card_slots _ _]

open Classical in
private lemma closed_count [NeZero n] (size : ∑ _i : Fin n, d = 2 * m)
    (hs : 2 * r + n ≤ 2 * m) {U : Finset (H n d)} (hu : #U = 2 * r) :
    #(univ.filter (closed U)) * n ^ r ≤ (2 * r).factorial * Fintype.card (P n d) := by
  obtain ⟨μ, he, _⟩ := (undirectedConfigurationModel (fun _ : Fin n ↦ d) m size).property
  let A := univ.filter (fun π : Perm U ↦ ∀ x, π x ≠ x ∧ π (π x) = x)
  let B := fun π : Perm U ↦ univ.filter (fun σ : P n d ↦ ∀ x : U, σ.val x.val = (π x).val)
  have sub : univ.filter (closed U) ⊆ A.biUnion B := by
    intro σ h
    let f : U → U := fun x ↦ ⟨σ.val x.val, (mem_filter.mp h).2 _ x.prop⟩
    have inv : Function.Involutive f := fun x ↦ Subtype.ext (σ.prop _).2
    exact mem_biUnion.mpr ⟨inv.toPerm f, mem_filter.mpr ⟨mem_univ _, fun x ↦
      ⟨fun eq ↦ (σ.prop x.val).1 (congrArg Subtype.val eq), inv x⟩⟩,
      mem_filter.mpr ⟨mem_univ _, fun _ ↦ rfl⟩⟩
  have count (π) (hp : π ∈ A) : #(B π) * n ^ r ≤ Fintype.card (P n d) := by
    obtain ⟨total, num, _⟩ := configurationModel_prescribed_pairs _ m size U r hu π
      (mem_filter.mp hp).2 μ he
    simp only [decide_eq_true_eq] at num
    have hnum : #(B π) = ∏ j ∈ range (m - r), (2 * j + 1) := by
      refine Eq.trans ?_ num; unfold B; congr 2
    rw [hnum, total]
    conv_rhs => arg 1; rw [show m = m - r + r by omega]
    dsimp only
    rw [prod_range_add]
    refine Nat.mul_le_mul_left _ ?_
    calc
      n ^ r = ∏ _i ∈ range r, n := by simp
      _ ≤ _ := prod_le_prod fun i _ ↦ by omega
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ count).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans (by
    rw [card_univ, Fintype.card_perm, Fintype.card_coe, hu]))

private def supported (p : ℕ) [NeZero p] (T : Finset (Fin n)) : Finset (Fin n → ZMod p) :=
  univ.filter fun x ↦ supp x ⊆ T

private lemma card_supported (T : Finset (Fin n)) : #(supported p T) ≤ p ^ #T := by
  let f (x : Fin n → ZMod p) (i : T) := x i
  have sub (x) (h : x ∈ supported p T) (i : Fin n) (hi : i ∉ T) : x i = 0 := by
    by_contra ne; exact hi ((mem_filter.mp h).2 (mem_filter.mpr ⟨mem_univ _, ne⟩))
  have inj : Set.InjOn f ↑(supported p T) := by
    intro x hx y hy h
    funext i
    by_cases hi : i ∈ T
    · exact congrFun h ⟨i, hi⟩
    · exact (sub x hx i hi).trans (sub y hy i hi).symm
  simpa [Fintype.card_fun, ZMod.card] using
    (card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) inj)

private lemma union_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {b l : ℕ} (h : ∀ i ∈ s, #(f i) * l ≤ b) : #(s.biUnion f) * l ≤ #s * b := by
  apply le_trans (Nat.mul_le_mul_right l card_biUnion_le)
  rw [sum_mul, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

private def cost (d p t : ℕ) := 2 ^ (t * d) * ((2 * (t + 1)).factorial * p ^ t)

open Classical in
private noncomputable def cert (n d p : ℕ) [NeZero p] (t : ℕ) :
    Finset (Σ _ : P n d, Fin n → ZMod p) :=
  (univ.powersetCard t).biUnion fun T : Finset (Fin n) ↦
    ((slots d T).powersetCard (2 * (t + 1))).biUnion fun U ↦
      (univ.filter (closed U)).sigma fun _ ↦ supported p T

private lemma count_cert [NeZero n] (size : ∑ _i : Fin n, d = 2 * m)
    (hs : 2 * (r + 1) + n ≤ 2 * m) :
    #(cert n d p r) * n ≤ cost d p r * Fintype.card (P n d) := by
  classical
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (NeZero.pos n) r)
  rw [mul_assoc, ← pow_succ']
  have aux (T : Finset (Fin n)) (ht : T ∈ univ.powersetCard r) :
      #(((slots d T).powersetCard (2 * (r + 1))).biUnion fun U ↦
        (univ.filter (closed U)).sigma fun _ ↦ supported p T) * n ^ (r + 1) ≤
      cost d p r * Fintype.card (P n d) := by
    have et := (mem_powersetCard.mp ht).2
    have c : #((slots d T).powersetCard (2 * (r + 1))) ≤ 2 ^ (r * d) := by
      refine (card_le_card (t := (slots d T).powerset) (fun _ h ↦
        mem_powerset.mpr (mem_powersetCard.mp h).1)).trans_eq ?_
      rw [card_powerset, card_slots, et]
    unfold cost
    rw [mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right _ c)
    apply union_bound
    intro U hu
    rw [card_sigma, sum_const, smul_eq_mul, mul_right_comm, mul_right_comm _ (p ^ r)]
    exact Nat.mul_le_mul (closed_count size hs (mem_powersetCard.mp hu).2)
      (by simpa [et] using card_supported (p := p) T)
  unfold cert
  refine (union_bound _ _ aux).trans ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

/-- Fix `d ≥ 3`, a modulus `p > 0`, and a support bound `K`. For all sufficiently large `n`
with `nd` even, the expected number of nonzero kernel vectors over `ZMod p` supported on at most
`K` vertices in a uniform pairing is at most one. -/
public theorem sparse (d p K : ℕ) [NeZero p] (hd : 3 ≤ d) :
    ∀ᶠ n in Filter.atTop, Even (n * d) →
      (∑ σ : Matching (fun _ : Fin n ↦ d),
        #((kernel p σ).filter fun x ↦ x ≠ 0 ∧ #(univ.filter fun i ↦ x i ≠ 0) ≤ K)) ≤
          Fintype.card (Matching (fun _ : Fin n ↦ d)) := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (K * d + 1),
    Filter.eventually_ge_atTop (∑ t ∈ range (K * d), cost d p t)] with n hn hc he
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm⟩ := he
  have size : ∑ _i : Fin n, d = 2 * m := by simp [hm, two_mul]
  let S := univ.sigma fun σ : P n d ↦ (kernel p σ).filter fun x ↦ x ≠ 0 ∧ #(supp x) ≤ K
  have sub : S ⊆ (range (K * d)).biUnion (cert n d p) := by
    rintro ⟨σ, x⟩ hx
    obtain ⟨hk, hne, ht⟩ := mem_filter.mp (mem_sigma.mp hx).2
    obtain ⟨U, hU, hu, small, le⟩ := witness hd hk hne
    obtain ⟨r, hr⟩ := even_card_of_involution hU (fun y _ ↦ (σ.prop y).2) (fun y _ ↦ (σ.prop y).1)
    have bound := Nat.mul_le_mul_right d ht
    obtain _ | r := r
    · omega
    obtain ⟨T, subT, _, ht⟩ := exists_subsuperset_card_eq (subset_univ (U.image Sigma.fst))
      (show #(U.image Sigma.fst) ≤ r by omega) (by simp; omega)
    have inc : U ⊆ slots d T := fun y hy ↦ (mem_slots _ _).mpr (subT (mem_image_of_mem _ hy))
    exact mem_biUnion.mpr ⟨r, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨T, mem_powersetCard.mpr ⟨subset_univ _, ht⟩, mem_biUnion.mpr
        ⟨U, mem_powersetCard.mpr ⟨inc, by omega⟩, mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hU⟩, mem_filter.mpr ⟨mem_univ _, hu.trans subT⟩⟩⟩⟩⟩
  change (∑ σ : P n d, #((kernel p σ).filter fun x ↦ x ≠ 0 ∧ #(supp x) ≤ K)) ≤ _
  rw [← card_sigma]
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos n)
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul, mul_comm _ n]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [sum_mul]
  refine sum_le_sum fun r hr ↦ count_cert size ?_
  have := Nat.mul_le_mul_left n hd
  have := mem_range.mp hr
  omega

end MathlibExt.Combinatorics.RegularPairing
