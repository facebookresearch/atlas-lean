/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsBasis

/-!
# Minimal permutations with `d` descents of size `2 d`

Following M. Bouvel and E. Pergola, *Posets and permutations in the duplication-loss model:
minimal permutations with d descents*, Theoretical Computer Science 411 (2010), 2487–2501
(arXiv:0806.1494), Section 3: write a permutation of `Fin (2 d)` as `a₁ b₁ a₂ b₂ ⋯ a_d b_d`. It is
minimal with `d` descents exactly when `b_j < a_j`, `a_j < a_{j+1}` and `b_j < b_{j+1}`
(`isMinimalWithDescents_iff_isLadderLabelling`), that is, when it is a linear extension of the
ladder poset with `d` steps (`isLadderLabelling_iff_reflTransGen`, Proposition 3); there are
`catalan d` of them (`natCard_isMinimalWithDescents_two_mul`, Theorem 5), by the source's bijection
with Dyck paths: the up steps are the values `b_j` and the down steps the values `a_j`.

`pieceIso s t` is the permutation that maps `s` increasingly onto `t` and the complement of `s`
increasingly onto that of `t`; a permutation with these properties is unique (`eq_pieceIso`).
-/

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

variable {d : ℕ}

namespace MinimalDescentPermutations

/-! ### Piecewise increasing permutations -/

section PieceIso

variable {N : ℕ}

theorem card_compl_eq_card_compl {s t : Finset (Fin N)} (h : s.card = t.card) :
    sᶜ.card = tᶜ.card := by
  rw [Finset.card_compl, Finset.card_compl, h]

-- The permutation of `Fin N` mapping `s` increasingly onto `t` and the complement of `s`
-- increasingly onto the complement of `t`.
noncomputable def pieceIso (s t : Finset (Fin N)) (h : s.card = t.card) : Equiv.Perm (Fin N) :=
  ((Equiv.sumCompl (· ∈ s)).symm.trans
    (Equiv.sumCongr ((s.orderIsoOfFin h).symm.trans (t.orderIsoOfFin rfl)).toEquiv
      (((Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm).trans
        ((sᶜ.orderIsoOfFin (card_compl_eq_card_compl h)).symm.trans
          (tᶜ.orderIsoOfFin rfl)).toEquiv).trans
        (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)))).trans
    (Equiv.sumCompl (· ∈ t))

theorem pieceIso_apply_of_mem {s t : Finset (Fin N)} (h : s.card = t.card) {p : Fin N}
    (hp : p ∈ s) :
    pieceIso s t h p = ((t.orderIsoOfFin rfl) ((s.orderIsoOfFin h).symm ⟨p, hp⟩) : Fin N) := by
  simp [pieceIso, Equiv.sumCompl_symm_apply_of_pos hp]

theorem pieceIso_apply_of_not_mem {s t : Finset (Fin N)} (h : s.card = t.card) {p : Fin N}
    (hp : p ∉ s) :
    pieceIso s t h p = ((tᶜ.orderIsoOfFin rfl)
      ((sᶜ.orderIsoOfFin (card_compl_eq_card_compl h)).symm ⟨p, Finset.mem_compl.2 hp⟩) :
        Fin N) := by
  simp [pieceIso, Equiv.sumCompl_symm_apply_of_neg hp]
  rfl

theorem pieceIso_mem {s t : Finset (Fin N)} (h : s.card = t.card) {p : Fin N} (hp : p ∈ s) :
    pieceIso s t h p ∈ t := by
  rw [pieceIso_apply_of_mem h hp]
  exact Subtype.prop _

theorem pieceIso_not_mem {s t : Finset (Fin N)} (h : s.card = t.card) {p : Fin N}
    (hp : p ∉ s) : pieceIso s t h p ∉ t := by
  rw [pieceIso_apply_of_not_mem h hp]
  exact Finset.mem_compl.1 (Subtype.prop _)

theorem pieceIso_lt_of_mem {s t : Finset (Fin N)} (h : s.card = t.card) {p q : Fin N}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p < q) : pieceIso s t h p < pieceIso s t h q := by
  rw [pieceIso_apply_of_mem h hp, pieceIso_apply_of_mem h hq, Subtype.coe_lt_coe,
    OrderIso.lt_iff_lt, OrderIso.lt_iff_lt]
  exact hpq

theorem pieceIso_lt_of_not_mem {s t : Finset (Fin N)} (h : s.card = t.card) {p q : Fin N}
    (hp : p ∉ s) (hq : q ∉ s) (hpq : p < q) : pieceIso s t h p < pieceIso s t h q := by
  rw [pieceIso_apply_of_not_mem h hp, pieceIso_apply_of_not_mem h hq, Subtype.coe_lt_coe,
    OrderIso.lt_iff_lt, OrderIso.lt_iff_lt]
  exact hpq

-- Two maps that send `s` into `t`, with `s` and `t` of the same size, and increase on `s` agree on
-- `s`.
theorem eqOn_of_strictMonoOn {s t : Finset (Fin N)} (h : s.card = t.card) {f g : Fin N → Fin N}
    (hf : ∀ p ∈ s, f p ∈ t) (hg : ∀ p ∈ s, g p ∈ t)
    (hfm : ∀ p ∈ s, ∀ q ∈ s, p < q → f p < f q) (hgm : ∀ p ∈ s, ∀ q ∈ s, p < q → g p < g q) :
    ∀ p ∈ s, f p = g p := by
  intro p hp
  obtain ⟨i, rfl⟩ : ∃ i, s.orderEmbOfFin rfl i = p := by
    have : p ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hp
    exact this
  have h1 := Finset.orderEmbOfFin_unique (s := t) h.symm (f := f ∘ s.orderEmbOfFin rfl)
    (fun x => hf _ (s.orderEmbOfFin_mem rfl x))
    (fun a b hab => hfm _ (s.orderEmbOfFin_mem rfl a) _ (s.orderEmbOfFin_mem rfl b)
      ((s.orderEmbOfFin rfl).strictMono hab))
  have h2 := Finset.orderEmbOfFin_unique (s := t) h.symm (f := g ∘ s.orderEmbOfFin rfl)
    (fun x => hg _ (s.orderEmbOfFin_mem rfl x))
    (fun a b hab => hgm _ (s.orderEmbOfFin_mem rfl a) _ (s.orderEmbOfFin_mem rfl b)
      ((s.orderEmbOfFin rfl).strictMono hab))
  exact congrFun (h1.trans h2.symm) i

-- A permutation mapping `s` increasingly onto `t` and the complement of `s` increasingly onto that
-- of `t` is `pieceIso s t`.
theorem eq_pieceIso {s t : Finset (Fin N)} (h : s.card = t.card) (τ : Equiv.Perm (Fin N))
    (hst : ∀ p ∈ s, τ p ∈ t) (hsc : ∀ p, p ∉ s → τ p ∉ t)
    (hm : ∀ p ∈ s, ∀ q ∈ s, p < q → τ p < τ q)
    (hmc : ∀ p, p ∉ s → ∀ q, q ∉ s → p < q → τ p < τ q) : τ = pieceIso s t h := by
  ext1 p
  by_cases hp : p ∈ s
  · exact eqOn_of_strictMonoOn h hst (fun q hq => pieceIso_mem h hq) hm
      (fun _ hp _ hq hpq => pieceIso_lt_of_mem h hp hq hpq) p hp
  · refine eqOn_of_strictMonoOn (s := sᶜ) (t := tᶜ) (card_compl_eq_card_compl h)
      (fun q hq => Finset.mem_compl.2 (hsc q (Finset.mem_compl.1 hq)))
      (fun q hq => Finset.mem_compl.2 (pieceIso_not_mem h (Finset.mem_compl.1 hq)))
      (fun q hq r hr hqr => hmc q (Finset.mem_compl.1 hq) r (Finset.mem_compl.1 hr) hqr)
      (fun q hq r hr hqr => pieceIso_lt_of_not_mem h (Finset.mem_compl.1 hq)
        (Finset.mem_compl.1 hr) hqr) p (Finset.mem_compl.2 hp)

end PieceIso

/-! ### Alternating lists -/

section Alternating

variable {α : Type*} [LinearOrder α]

theorem listDescents_of_alternating (l : List α)
    (h : ∀ i a b, l[i]? = some a → l[i + 1]? = some b → (b < a ↔ i % 2 = 0)) :
    listDescents l = l.length / 2 := by
  induction hN : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
  match l, h, hN with
  | [], _, hN => simp only [List.length_nil] at hN; subst hN; rfl
  | [a], _, hN => simp only [List.length_cons, List.length_nil] at hN; subst hN; rfl
  | [a, b], h, hN =>
    simp only [List.length_cons, List.length_nil] at hN
    subst hN
    have := (h 0 a b rfl rfl).2 rfl
    simp [listDescents_cons_cons, this]
  | a :: b :: c :: t, h, hN =>
    have hba := (h 0 a b rfl rfl).2 rfl
    have hcb : ¬ c < b := fun hc => by simpa using (h 1 b c rfl rfl).1 hc
    have IH := ih (c :: t).length (by simp at hN ⊢; omega) (c :: t)
      (fun i x y hx hy => by
        have := h (i + 2) x y hx hy
        rw [this]
        omega) rfl
    rw [listDescents_cons_cons, listDescents_cons_cons, IH]
    simp only [hba, hcb, ↓reduceIte, List.length_cons] at hN ⊢
    omega

end Alternating

/-! ### Ladder labellings -/


-- `σ`, read as `a₁ b₁ a₂ b₂ ⋯ a_d b_d` with `a_{j+1} = σ (2 j)` and `b_{j+1} = σ (2 j + 1)`, has
-- `b_j < a_j`, `a_j < a_{j+1}` and `b_j < b_{j+1}`.
def IsLadderLabelling (σ : Equiv.Perm (Fin (2 * d))) : Prop :=
  (∀ j (h : 2 * j + 1 < 2 * d), σ ⟨2 * j + 1, h⟩ < σ ⟨2 * j, by omega⟩) ∧
    ∀ j (h : 2 * j + 3 < 2 * d),
      σ ⟨2 * j, by omega⟩ < σ ⟨2 * j + 2, by omega⟩ ∧ σ ⟨2 * j + 1, by omega⟩ < σ ⟨2 * j + 3, h⟩

theorem perm_mk_congr {N : ℕ} (σ : Equiv.Perm (Fin N)) {a b : ℕ} (ha : a < N) (hb : b < N)
    (h : a = b) : σ ⟨a, ha⟩ = σ ⟨b, hb⟩ := by
  subst h
  rfl

-- In a ladder labelling the entries at positions of the same parity increase.
theorem IsLadderLabelling.lt_of_parity {σ : Equiv.Perm (Fin (2 * d))}
    (hσ : IsLadderLabelling σ) (p q : Fin (2 * d)) (hpq' : p.val % 2 = q.val % 2) (hpq : p < q) :
    σ p < σ q := by
  obtain ⟨q, hqlt⟩ := q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  rw [Fin.lt_def] at hpq
  simp only at hpq hpq'
  have hstep : σ ⟨q - 2, by omega⟩ < σ ⟨q, hqlt⟩ := by
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq
    · have := (hσ.2 ((q - 2) / 2) (by omega)).1
      exact (perm_mk_congr σ _ _ (by omega)).trans_lt
        (this.trans_eq (perm_mk_congr σ _ _ (by omega)))
    · have := (hσ.2 ((q - 3) / 2) (by omega)).2
      exact (perm_mk_congr σ _ _ (by omega)).trans_lt
        (this.trans_eq (perm_mk_congr σ _ _ (by omega)))
  by_cases hp : p.val = q - 2
  · have : p = ⟨q - 2, by omega⟩ := Fin.ext hp
    rw [this]
    exact hstep
  · exact (ih (q - 2) (by omega) (by omega) (by simp only; omega)
      (by rw [Fin.lt_def]; simp only; omega)).trans hstep

end MinimalDescentPermutations

open MinimalDescentPermutations

theorem isMinimalWithDescents_iff_isLadderLabelling (σ : Equiv.Perm (Fin (2 * d))) :
    IsMinimalWithDescents d σ ↔ IsLadderLabelling σ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine iff_of_true ⟨?_, fun k _ hk => absurd hk (by omega)⟩ ⟨fun j h => absurd h (by omega),
      fun j h => absurd h (by omega)⟩
    rw [permDescents_eq_listDescents]
    simp
  rw [isMinimalWithDescents_iff_ascentsAreDiamonds hd]
  have hnd := List.nodup_ofFn.2 σ.injective
  have hval : ∀ (i : ℕ) (h : i < 2 * d), (List.ofFn σ)[i]? = some (σ ⟨i, h⟩) :=
    fun i h => getElem?_ofFn_eq_some.2 ⟨h, rfl⟩
  constructor
  · rintro ⟨h1, A⟩
    have alt := (length_le_two_mul_listDescents (List.ofFn σ) hnd (by simp; omega)
      A.followed).2 (by simp [h1])
    refine ⟨fun j h => (alt (2 * j) _ _ (hval _ (by omega)) (hval _ h)).2 (by omega),
      fun j h => ?_⟩
    have hasc : σ ⟨2 * j + 1, by omega⟩ < σ ⟨2 * j + 2, by omega⟩ := by
      rcases lt_or_gt_of_ne (σ.injective.ne (show (⟨2 * j + 1, by omega⟩ : Fin (2 * d)) ≠
        ⟨2 * j + 2, by omega⟩ from fun e => by simp [Fin.ext_iff] at e)) with h' | h'
      · exact h'
      · exact absurd ((alt (2 * j + 1) _ _ (hval _ (by omega)) (hval _ (by omega))).1 h')
          (by omega)
    obtain ⟨-, c, e, hc, he, H⟩ := A (2 * j + 1) _ _ (hval _ (by omega)) (hval _ (by omega)) hasc
    rw [show 2 * j + 1 - 1 = 2 * j by omega, hval _ (by omega), Option.some.injEq] at hc
    rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, hval _ h, Option.some.injEq] at he
    subst hc he
    rcases H with H | H
    · exact ⟨H.2.1.trans H.2.2, H.1.trans H.2.1⟩
    · exact ⟨H.2.2, H.1⟩
  · intro hσ
    have alt : ∀ i a b, (List.ofFn σ)[i]? = some a → (List.ofFn σ)[i + 1]? = some b →
        (b < a ↔ i % 2 = 0) := by
      intro i a b ha hb
      obtain ⟨hi, rfl⟩ := getElem?_ofFn_eq_some.1 ha
      obtain ⟨hi', rfl⟩ := getElem?_ofFn_eq_some.1 hb
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · refine iff_of_true ?_ h
        have := hσ.1 (i / 2) (by omega)
        exact (perm_mk_congr σ _ _ (by omega)).trans_lt
          (this.trans_eq (perm_mk_congr σ _ _ (by omega)))
      · refine iff_of_false (not_lt.2 (le_of_lt ?_)) (by omega)
        have h1 := hσ.1 (i / 2) (by omega)
        have h2 := (hσ.2 (i / 2) (by omega)).1
        exact (perm_mk_congr σ _ _ (by omega)).trans_lt
          ((h1.trans h2).trans_eq (perm_mk_congr σ _ _ (by omega)))
    refine ⟨by rw [listDescents_of_alternating _ alt]; simp, ?_⟩
    intro i a b ha hb hab
    obtain ⟨hi, rfl⟩ := getElem?_ofFn_eq_some.1 ha
    obtain ⟨hi', rfl⟩ := getElem?_ofFn_eq_some.1 hb
    have hodd : i % 2 = 1 := by
      by_contra h
      exact absurd hab (not_lt.2 ((alt i _ _ ha hb).2 (by omega)).le)
    refine ⟨by omega, σ ⟨i - 1, by omega⟩, σ ⟨i + 2, by omega⟩, hval _ _, hval _ _, ?_⟩
    have r1 : σ ⟨i, hi⟩ < σ ⟨i - 1, by omega⟩ := by
      have := hσ.1 (i / 2) (by omega)
      exact (perm_mk_congr σ _ _ (by omega)).trans_lt
        (this.trans_eq (perm_mk_congr σ _ _ (by omega)))
    have r2 : σ ⟨i + 2, by omega⟩ < σ ⟨i + 1, hi'⟩ := by
      have := hσ.1 (i / 2 + 1) (by omega)
      exact (perm_mk_congr σ _ _ (by omega)).trans_lt
        (this.trans_eq (perm_mk_congr σ _ _ (by omega)))
    have c1 : σ ⟨i - 1, by omega⟩ < σ ⟨i + 1, hi'⟩ :=
      hσ.lt_of_parity _ _ (by simp only; omega) (by rw [Fin.lt_def]; simp only; omega)
    have c2 : σ ⟨i, hi⟩ < σ ⟨i + 2, by omega⟩ :=
      hσ.lt_of_parity _ _ (by simp only; omega) (by rw [Fin.lt_def]; simp only; omega)
    rcases lt_or_gt_of_ne (σ.injective.ne (show (⟨i - 1, by omega⟩ : Fin (2 * d)) ≠
        ⟨i + 2, by omega⟩ from fun e => by simp [Fin.ext_iff] at e; omega)) with h | h
    · exact Or.inl ⟨r1, h, r2⟩
    · exact Or.inr ⟨c2, h, c1⟩

/-! ### The ladder poset -/

namespace MinimalDescentPermutations

-- The covering relations of the ladder poset with `d` steps, on the positions of
-- `a₁ b₁ ⋯ a_d b_d`: `b_j < a_j`, `a_j < a_{j+1}` and `b_j < b_{j+1}`.
def LadderCover (d : ℕ) (p q : Fin (2 * d)) : Prop :=
  (p.val % 2 = 1 ∧ q.val + 1 = p.val) ∨ q.val = p.val + 2

end MinimalDescentPermutations

-- Ladder labellings are the linear extensions of the ladder poset (the source's Proposition 3).
theorem isLadderLabelling_iff_reflTransGen (σ : Equiv.Perm (Fin (2 * d))) :
    IsLadderLabelling σ ↔ ∀ p q, Relation.ReflTransGen (LadderCover d) p q → σ p ≤ σ q := by
  constructor
  · intro hσ p q hpq
    induction hpq with
    | refl => exact le_rfl
    | tail _ hqr ih =>
      refine ih.trans (le_of_lt ?_)
      rename_i q r _
      rcases hqr with ⟨hq, hr⟩ | hr
      · have := hσ.1 (r.val / 2) (by omega)
        exact (perm_mk_congr σ _ _ (by omega)).trans_lt
          (this.trans_eq (perm_mk_congr σ _ _ (by omega)))
      · exact hσ.lt_of_parity _ _ (by omega) (by rw [Fin.lt_def]; omega)
  · intro h
    have key : ∀ p q : Fin (2 * d), LadderCover d p q → σ p < σ q := fun p q hpq =>
      lt_of_le_of_ne (h p q (Relation.ReflTransGen.single hpq)) fun e => by
        have := σ.injective e
        rcases hpq with ⟨_, h'⟩ | h' <;> (subst this; omega)
    refine ⟨fun j hj => key _ _ (Or.inl ⟨by simp only; omega, by simp only⟩),
      fun j hj => ⟨key _ _ (Or.inr (by simp only)), key _ _ (Or.inr (by simp only))⟩⟩

/-! ### Counting with Dyck words -/

namespace MinimalDescentPermutations

theorem count_take_ofFn {β : Type*} [DecidableEq β] {N : ℕ} (f : Fin N → β) (i : ℕ) (b : β) :
    ((List.ofFn f).take i).count b =
      (Finset.univ.filter fun v : Fin N => v.val < i ∧ f v = b).card := by
  induction N generalizing i with
  | zero => simp
  | succ N ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.ofFn_succ, List.take_succ_cons, List.count_cons, ih (fun v => f v.succ) i,
        Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
      congr 1
      · simp [beq_iff_eq]
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp [Fin.val_succ]

theorem count_take_eq_card {β : Type*} [DecidableEq β] {N : ℕ} (l : List β) (hl : l.length = N)
    (i : ℕ) (b : β) :
    (l.take i).count b =
      (Finset.univ.filter fun v : Fin N => v.val < i ∧ l[v.val]? = some b).card := by
  have hf : List.ofFn (fun v : Fin N => l[v.val]'(hl ▸ v.isLt)) = l :=
    List.ext_getElem (by simp [hl]) fun _ _ _ => by simp
  have := count_take_ofFn (fun v : Fin N => l[v.val]'(hl ▸ v.isLt)) i b
  rw [hf] at this
  rw [this]
  congr 1
  ext v
  simp [List.getElem?_eq_getElem (hl ▸ v.isLt : v.val < l.length)]

-- The odd positions of `Fin (2 * d)`, those of the entries `b_j`.
def oddPositions (d : ℕ) : Finset (Fin (2 * d)) := Finset.univ.filter fun p => p.val % 2 = 1

theorem card_oddPositions : (oddPositions d).card = d := by
  have h : (Finset.univ : Finset (Fin d)).card = (oddPositions d).card := by
    apply Finset.card_nbij' (fun j : Fin d => (⟨2 * j.val + 1, by omega⟩ : Fin (2 * d)))
      (fun p => ⟨p.val / 2, by omega⟩)
    · intro j _
      simp [oddPositions]
    · intro p _
      simp
    · intro j _
      ext
      simp only
      omega
    · intro p hp
      simp only [oddPositions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      ext
      simp only
      omega
  rw [← h, Finset.card_univ, Fintype.card_fin]

theorem card_filter_odd (σ : Equiv.Perm (Fin (2 * d))) (m : ℕ) :
    (Finset.univ.filter fun v : Fin (2 * d) => v.val < m ∧ σ.symm v ∈ oddPositions d).card =
      (Finset.univ.filter fun j : Fin d => (σ ⟨2 * j.val + 1, by omega⟩ : ℕ) < m).card := by
  symm
  apply Finset.card_nbij' (fun j : Fin d => σ ⟨2 * j.val + 1, by omega⟩)
    (fun v => ⟨(σ.symm v).val / 2, by have := (σ.symm v).isLt; omega⟩)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp [hj, oddPositions]
  · intro v hv
    simp only [oddPositions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv ⊢
    have : (⟨2 * ((σ.symm v).val / 2) + 1, by have := (σ.symm v).isLt; omega⟩ : Fin (2 * d)) =
        σ.symm v := Fin.ext (by simp only; omega)
    rw [this, Equiv.apply_symm_apply]
    exact hv.1
  · intro j _
    ext
    simp only [Equiv.symm_apply_apply]
    omega
  · intro v hv
    simp only [oddPositions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    have : (⟨2 * ((σ.symm v).val / 2) + 1, by have := (σ.symm v).isLt; omega⟩ : Fin (2 * d)) =
        σ.symm v := Fin.ext (by simp only; omega)
    simp only [this, Equiv.apply_symm_apply]

theorem card_filter_even (σ : Equiv.Perm (Fin (2 * d))) (m : ℕ) :
    (Finset.univ.filter fun v : Fin (2 * d) => v.val < m ∧ σ.symm v ∉ oddPositions d).card =
      (Finset.univ.filter fun j : Fin d => (σ ⟨2 * j.val, by omega⟩ : ℕ) < m).card := by
  symm
  apply Finset.card_nbij' (fun j : Fin d => σ ⟨2 * j.val, by omega⟩)
    (fun v => ⟨(σ.symm v).val / 2, by have := (σ.symm v).isLt; omega⟩)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simp [hj, oddPositions]
  · intro v hv
    simp only [oddPositions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv ⊢
    have : (⟨2 * ((σ.symm v).val / 2), by have := (σ.symm v).isLt; omega⟩ : Fin (2 * d)) =
        σ.symm v := Fin.ext (by simp only; omega)
    rw [this, Equiv.apply_symm_apply]
    exact hv.1
  · intro j _
    ext
    simp
  · intro v hv
    simp only [oddPositions, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    have : (⟨2 * ((σ.symm v).val / 2), by have := (σ.symm v).isLt; omega⟩ : Fin (2 * d)) =
        σ.symm v := Fin.ext (by simp only; omega)
    simp only [this, Equiv.apply_symm_apply]

-- The word of `σ`: the `v`-th step goes up when the value `v` is some `b_j`, and down when it
-- is some `a_j`.
def ladderWord (σ : Equiv.Perm (Fin (2 * d))) : List DyckStep :=
  List.ofFn fun v => if σ.symm v ∈ oddPositions d then DyckStep.U else DyckStep.D

theorem count_take_ladderWord_U (σ : Equiv.Perm (Fin (2 * d))) (m : ℕ) :
    ((ladderWord σ).take m).count DyckStep.U =
      (Finset.univ.filter fun j : Fin d => (σ ⟨2 * j.val + 1, by omega⟩ : ℕ) < m).card := by
  rw [ladderWord, count_take_ofFn, ← card_filter_odd]
  congr 1
  ext v
  by_cases h : σ.symm v ∈ oddPositions d <;> simp [h]

theorem count_take_ladderWord_D (σ : Equiv.Perm (Fin (2 * d))) (m : ℕ) :
    ((ladderWord σ).take m).count DyckStep.D =
      (Finset.univ.filter fun j : Fin d => (σ ⟨2 * j.val, by omega⟩ : ℕ) < m).card := by
  rw [ladderWord, count_take_ofFn, ← card_filter_even]
  congr 1
  ext v
  by_cases h : σ.symm v ∈ oddPositions d <;> simp [h]

theorem length_ladderWord (σ : Equiv.Perm (Fin (2 * d))) : (ladderWord σ).length = 2 * d := by
  simp [ladderWord]

theorem count_ladderWord_U (σ : Equiv.Perm (Fin (2 * d))) :
    (ladderWord σ).count DyckStep.U = d := by
  have := count_take_ladderWord_U σ (2 * d)
  rw [List.take_of_length_le (by simp [length_ladderWord]),
    Finset.filter_true_of_mem fun j _ => (σ _).isLt] at this
  simpa using this

theorem count_ladderWord_D (σ : Equiv.Perm (Fin (2 * d))) :
    (ladderWord σ).count DyckStep.D = d := by
  have := count_take_ladderWord_D σ (2 * d)
  rw [List.take_of_length_le (by simp [length_ladderWord]),
    Finset.filter_true_of_mem fun j _ => (σ _).isLt] at this
  simpa using this

-- The Dyck word of a ladder labelling.
def toDyckWord (σ : Equiv.Perm (Fin (2 * d))) (hσ : IsLadderLabelling σ) : DyckWord where
  toList := ladderWord σ
  count_U_eq_count_D := by rw [count_ladderWord_U, count_ladderWord_D]
  count_D_le_count_U i := by
    rw [count_take_ladderWord_U, count_take_ladderWord_D]
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans (Fin.lt_def.1 (hσ.1 j (by omega))) hj

theorem semilength_toDyckWord (σ : Equiv.Perm (Fin (2 * d))) (hσ : IsLadderLabelling σ) :
    (toDyckWord σ hσ).semilength = d :=
  count_ladderWord_U σ

-- The values of the up steps of a Dyck word.
def upSet (w : DyckWord) (d : ℕ) : Finset (Fin (2 * d)) :=
  Finset.univ.filter fun v => w.toList[v.val]? = some DyckStep.U

theorem length_of_semilength {w : DyckWord} (hw : w.semilength = d) :
    w.toList.length = 2 * d := by
  rw [← w.two_mul_semilength_eq_length, hw]

theorem count_eq_card {β : Type*} [DecidableEq β] {N : ℕ} (l : List β) (hl : l.length = N)
    (b : β) : l.count b = (Finset.univ.filter fun v : Fin N => l[v.val]? = some b).card := by
  have := count_take_eq_card l hl N b
  rw [List.take_of_length_le (by omega)] at this
  rw [this]
  congr 1
  ext v
  simp

theorem card_upSet {w : DyckWord} (hw : w.semilength = d) : (upSet w d).card = d := by
  have h1 := count_eq_card w.toList (length_of_semilength hw) DyckStep.U
  have h2 : w.toList.count DyckStep.U = d := hw
  rw [upSet, ← h1, h2]

-- The ladder labelling of a Dyck word of semilength `d`.
noncomputable def ofDyckWord (w : DyckWord) (hw : w.semilength = d) :
    Equiv.Perm (Fin (2 * d)) :=
  pieceIso (oddPositions d) (upSet w d) (card_oddPositions.trans (card_upSet hw).symm)

theorem mem_oddPositions_ofDyckWord_symm_iff {w : DyckWord} (hw : w.semilength = d)
    (v : Fin (2 * d)) : (ofDyckWord w hw).symm v ∈ oddPositions d ↔ v ∈ upSet w d := by
  have h := card_oddPositions.trans (card_upSet hw).symm
  have e : pieceIso (oddPositions d) (upSet w d) h ((ofDyckWord w hw).symm v) = v :=
    (ofDyckWord w hw).apply_symm_apply v
  constructor
  · intro h'
    have := pieceIso_mem h h'
    rwa [e] at this
  · intro h'
    by_contra h''
    have := pieceIso_not_mem h h''
    rw [e] at this
    exact this h'

theorem getElem?_eq_some_D_iff {w : DyckWord} (hw : w.semilength = d) (v : Fin (2 * d)) :
    w.toList[v.val]? = some DyckStep.D ↔ v ∉ upSet w d := by
  have hv : v.val < w.toList.length := by rw [length_of_semilength hw]; exact v.isLt
  rw [upSet, Finset.mem_filter, List.getElem?_eq_getElem hv]
  rcases DyckStep.dichotomy w.toList[v.val] with h | h <;> simp [h]

theorem isLadderLabelling_ofDyckWord (w : DyckWord) (hw : w.semilength = d) :
    IsLadderLabelling (ofDyckWord w hw) := by
  set τ := ofDyckWord w hw with hτ
  have h := card_oddPositions.trans (card_upSet hw).symm
  have hodd : ∀ p q : Fin (2 * d), p.val % 2 = 1 → q.val % 2 = 1 → p < q → τ p < τ q :=
    fun p q hp hq hpq => pieceIso_lt_of_mem h (by simp [oddPositions, hp])
      (by simp [oddPositions, hq]) hpq
  have heven : ∀ p q : Fin (2 * d), p.val % 2 = 0 → q.val % 2 = 0 → p < q → τ p < τ q :=
    fun p q hp hq hpq => pieceIso_lt_of_not_mem h (by simp [oddPositions, hp])
      (by simp [oddPositions, hq]) hpq
  refine ⟨fun j hj => ?_, fun j hj => ⟨heven _ _ (by simp only; omega) (by simp only; omega)
    (by rw [Fin.lt_def]; simp only; omega), hodd _ _ (by simp only; omega)
      (by simp only; omega) (by rw [Fin.lt_def]; simp only; omega)⟩⟩
  by_contra hcon
  have hlt : τ ⟨2 * j, by omega⟩ < τ ⟨2 * j + 1, hj⟩ :=
    lt_of_le_of_ne (not_lt.1 hcon) fun e => by
      have := congrArg Fin.val (τ.injective e)
      simp at this
  set m := (τ ⟨2 * j, by omega⟩ : ℕ) + 1 with hm
  have hD := count_take_eq_card w.toList (length_of_semilength hw) m DyckStep.D
  have hU := count_take_eq_card w.toList (length_of_semilength hw) m DyckStep.U
  have hle := w.count_D_le_count_U m
  rw [hD, hU] at hle
  have hD' : (Finset.univ.filter fun v : Fin (2 * d) =>
      v.val < m ∧ w.toList[v.val]? = some DyckStep.D) =
      Finset.univ.filter fun v : Fin (2 * d) => v.val < m ∧ τ.symm v ∉ oddPositions d := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, getElem?_eq_some_D_iff hw,
      hτ, mem_oddPositions_ofDyckWord_symm_iff hw]
  have hU' : (Finset.univ.filter fun v : Fin (2 * d) =>
      v.val < m ∧ w.toList[v.val]? = some DyckStep.U) =
      Finset.univ.filter fun v : Fin (2 * d) => v.val < m ∧ τ.symm v ∈ oddPositions d := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτ,
      mem_oddPositions_ofDyckWord_symm_iff hw, upSet]
  rw [hD', hU', card_filter_even, card_filter_odd] at hle
  have h1 : Finset.Iic (⟨j, by omega⟩ : Fin d) ⊆
      Finset.univ.filter fun i : Fin d => (τ ⟨2 * i.val, by omega⟩ : ℕ) < m := by
    intro i hi
    simp only [Finset.mem_Iic, Fin.le_def] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm]
    rcases lt_or_eq_of_le hi with hi | hi
    · have := heven ⟨2 * i.val, by omega⟩ ⟨2 * j, by omega⟩ (by simp only; omega)
        (by simp only; omega) (by rw [Fin.lt_def]; simp only; omega)
      rw [Fin.lt_def] at this
      omega
    · have : (⟨2 * i.val, by omega⟩ : Fin (2 * d)) = ⟨2 * j, by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [this]
      omega
  have h2 : (Finset.univ.filter fun i : Fin d => (τ ⟨2 * i.val + 1, by omega⟩ : ℕ) < m) ⊆
      Finset.Iio (⟨j, by omega⟩ : Fin d) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm] at hi
    simp only [Finset.mem_Iio, Fin.lt_def]
    by_contra hij
    rcases lt_or_eq_of_le (not_lt.1 hij) with hij | hij
    · have := hodd ⟨2 * j + 1, hj⟩ ⟨2 * i.val + 1, by omega⟩ (by simp only; omega)
        (by simp only; omega) (by rw [Fin.lt_def]; simp only; omega)
      rw [Fin.lt_def] at this hlt
      omega
    · have : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * d)) = ⟨2 * j + 1, hj⟩ :=
        Fin.ext (by simp only; omega)
      rw [this] at hi
      rw [Fin.lt_def] at hlt
      omega
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Fin.card_Iic] at c1
  rw [Fin.card_Iio] at c2
  simp only at c1 c2
  omega

theorem toDyckWord_ofDyckWord (w : DyckWord) (hw : w.semilength = d) :
    toDyckWord (ofDyckWord w hw) (isLadderLabelling_ofDyckWord w hw) = w := by
  apply DyckWord.ext
  apply List.ext_getElem (by simp [toDyckWord, length_ladderWord, length_of_semilength hw])
  intro v h1 h2
  have hv : v < 2 * d := by simpa [toDyckWord, length_ladderWord] using h1
  simp only [toDyckWord, ladderWord, List.getElem_ofFn]
  have := mem_oddPositions_ofDyckWord_symm_iff hw ⟨v, hv⟩
  rw [upSet, Finset.mem_filter, List.getElem?_eq_getElem h2] at this
  rcases DyckStep.dichotomy w.toList[v] with h | h
  · rw [ite_eq_left (this.2 ⟨Finset.mem_univ _, by rw [h]⟩), h]
  · rw [ite_eq_right (fun h' => by simpa [h] using (this.1 h').2), h]

theorem ofDyckWord_toDyckWord (σ : Equiv.Perm (Fin (2 * d))) (hσ : IsLadderLabelling σ) :
    ofDyckWord (toDyckWord σ hσ) (semilength_toDyckWord σ hσ) = σ := by
  have hmem : ∀ v : Fin (2 * d), v ∈ upSet (toDyckWord σ hσ) d ↔ σ.symm v ∈ oddPositions d := by
    intro v
    simp only [upSet, toDyckWord, ladderWord]
    by_cases h : σ.symm v ∈ oddPositions d <;> simp [h]
  refine (eq_pieceIso _ σ (fun p hp => ?_) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    (fun p hp q hq hpq => ?_)).symm
  · rw [hmem, Equiv.symm_apply_apply]
    exact hp
  · rw [hmem, Equiv.symm_apply_apply]
    exact hp
  · simp only [oddPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hσ.lt_of_parity p q (by omega) hpq
  · simp only [oddPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hσ.lt_of_parity p q (by omega) hpq

-- Ladder labellings with `d` steps and Dyck words of semilength `d` correspond.
noncomputable def ladderEquivDyckWord (d : ℕ) :
    {σ : Equiv.Perm (Fin (2 * d)) // IsLadderLabelling σ} ≃
      {w : DyckWord // w.semilength = d} where
  toFun σ := ⟨toDyckWord σ.1 σ.2, semilength_toDyckWord σ.1 σ.2⟩
  invFun w := ⟨ofDyckWord w.1 w.2, isLadderLabelling_ofDyckWord w.1 w.2⟩
  left_inv σ := Subtype.ext (ofDyckWord_toDyckWord σ.1 σ.2)
  right_inv w := Subtype.ext (toDyckWord_ofDyckWord w.1 w.2)

end MinimalDescentPermutations

-- Minimal permutations with `d` descents of size `2 d` (the source's Theorem 5): there are
-- `catalan d` of them.
theorem natCard_isMinimalWithDescents_two_mul (d : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (2 * d)) // IsMinimalWithDescents d σ} = catalan d := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight isMinimalWithDescents_iff_isLadderLabelling),
    Nat.card_congr (ladderEquivDyckWord d), Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]

end MetaMathlibExt
