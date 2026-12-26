/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.CovBySMul
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.VerySmallDoubling
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import MathlibExt.Analysis.Convex.StdSimplex

/-!
# Small doubling and affine dimension in the integer lattice

This is Theorem 1.11 of Ben Green, Freddie Manners and Terence Tao,
*Sumsets and entropy revisited* (arXiv:2306.13403v1), with the explicit dimension
constant in the remark following it. The binary covering bound is an explicit hypothesis.

The proof is promoted from an earlier FormalizedPapers formalization,
`FormalizedPapers.Combinatorics.GreenMannersTao2023.SumsetsEntropy.Dimension`.
-/

namespace Finset.SmallDoublingAffineDimension

open scoped Pointwise BigOperators
open Convexity

private noncomputable def affineDimension {D : ℕ} (A : Finset (Fin D → ℤ)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ
    ((fun a : Fin D → ℤ => fun i => (a i : ℝ)) '' (A : Set (Fin D → ℤ))))

private def AdmissibleExponent (c : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (S : Finset (Fin n → ZMod 2)) (K : ℝ),
    S.Nonempty → 2 ≤ K → ((S + S).card : ℝ) / S.card ≤ K →
    ∃ H : Submodule (ZMod 2) (Fin n → ZMod 2), Nat.card H ≤ S.card ∧
      CovByVAdd (Fin n → ZMod 2) (Real.exp (M * (Real.log K) ^ c))
        (S : Set (Fin n → ZMod 2)) (H : Set (Fin n → ZMod 2))

attribute [local instance] Classical.propDecidable

private lemma affineDimension_eq_span {D : ℕ} (A : Finset (Fin D → ℤ)) :
    affineDimension A = Module.finrank ℝ (Submodule.span ℝ
      {v : Fin D → ℝ | ∃ a ∈ A, ∃ b ∈ A, v = fun i => (a i : ℝ) - (b i : ℝ)}) := by
  unfold affineDimension vectorSpan
  apply congrArg (fun V : Submodule ℝ (Fin D → ℝ) => Module.finrank ℝ V)
  congr 1
  ext v
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩

/-! ### Entropy of finitely supported distributions -/

private abbrev Dist (α : Type*) := StdSimplex ℝ α

private noncomputable def avg {α : Type*} (p : Dist α) (f : α → ℝ) : ℝ :=
  p.weights.sum fun x a => a * f x

private noncomputable def ent {α : Type*} (p : Dist α) : ℝ :=
  p.weights.sum fun _ a => Real.negMulLog a

private lemma avg_def {α : Type*} (p : Dist α) (f : α → ℝ) :
    avg p f = ∑ x ∈ p.weights.support, p.weights x * f x := rfl

private lemma avg_const {α : Type*} (p : Dist α) (a : ℝ) : avg p (fun _ => a) = a := by
  simp [avg, ← Finsupp.sum_mul]

private lemma avg_add {α : Type*} (p : Dist α) (f g : α → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp [avg, mul_add, Finsupp.sum_add]

private lemma avg_sub {α : Type*} (p : Dist α) (f g : α → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp [avg, mul_sub, Finsupp.sum_sub]

private lemma avg_mul {α : Type*} (p : Dist α) (a : ℝ) (f : α → ℝ) :
    avg p (fun x => a * f x) = a * avg p f := by
  simp [avg, mul_left_comm, Finsupp.mul_sum]

private lemma avg_congr {α : Type*} (p : Dist α) {f g : α → ℝ}
    (h : ∀ x, p.weights x ≠ 0 → f x = g x) : avg p f = avg p g := by
  apply Finset.sum_congr rfl
  intro x hx
  dsimp
  rw [h x (Finsupp.mem_support_iff.mp hx)]

private lemma avg_mono {α : Type*} (p : Dist α) {f g : α → ℝ}
    (h : ∀ x, p.weights x ≠ 0 → f x ≤ g x) : avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left (h x (Finsupp.mem_support_iff.mp hx)) (p.weights_nonneg x)

private lemma avg_nonneg {α : Type*} (p : Dist α) {f : α → ℝ}
    (h : ∀ x, p.weights x ≠ 0 → 0 ≤ f x) : 0 ≤ avg p f := by
  simpa [avg_const] using avg_mono p h

private lemma avg_le {α : Type*} (p : Dist α) {f : α → ℝ} {a : ℝ}
    (h : ∀ x, p.weights x ≠ 0 → f x ≤ a) : avg p f ≤ a := by
  simpa [avg_const] using avg_mono p h

private lemma le_avg {α : Type*} (p : Dist α) {f : α → ℝ} {a : ℝ}
    (h : ∀ x, p.weights x ≠ 0 → a ≤ f x) : a ≤ avg p f := by
  simpa [avg_const] using avg_mono p h

private lemma avg_map {α β : Type*} (p : Dist α) (f : α → β) (g : β → ℝ) :
    avg (p.map f) g = avg p (fun x => g (f x)) := by
  simp [avg, Finsupp.sum_mapDomain_index, add_mul]

private lemma ent_eq {α : Type*} (p : Dist α) : ent p = - avg p (fun x => Real.log (p.weights x)) := by
  simp [ent, avg, Real.negMulLog_def, Finsupp.sum, Finset.sum_neg_distrib, neg_mul]

private lemma ent_nonneg {α : Type*} (p : Dist α) : 0 ≤ ent p := by
  apply Finset.sum_nonneg
  intro x hx
  exact Real.negMulLog_nonneg (p.weights_nonneg x) (p.weights_apply_le_one x)

private lemma weight_pos {α : Type*} (p : Dist α) {x : α} (hx : p.weights x ≠ 0) : 0 < p.weights x :=
  lt_of_le_of_ne (p.weights_nonneg x) hx.symm

private lemma map_weight {α β : Type*} [DecidableEq β] (p : Dist α) (f : α → β) (y : β) :
    (p.map f).weights y = ∑ x ∈ p.weights.support, if f x = y then p.weights x else 0 := by
  classical
  simp [StdSimplex.weights_map, Finsupp.mapDomain,
    Finsupp.single_apply, eq_comm, Finsupp.sum]

private lemma weight_le_map {α β : Type*} (p : Dist α) (f : α → β) (x : α) :
    p.weights x ≤ (p.map f).weights (f x) := by
  classical
  rw [map_weight]
  by_cases hx : p.weights x = 0
  · rw [hx]
    exact Finset.sum_nonneg fun y _ => by split_ifs <;> first | exact p.weights_nonneg y | rfl
  · simpa using (Finset.single_le_sum (f := fun y => if f y = f x then p.weights y else 0)
      (fun y _ => by split_ifs <;> first | exact p.weights_nonneg y | rfl)
      (Finsupp.mem_support_iff.mpr hx))

private lemma map_weight_ne {α β : Type*} (p : Dist α) (f : α → β) {x : α} (hx : p.weights x ≠ 0) :
    (p.map f).weights (f x) ≠ 0 :=
  ne_of_gt ((weight_pos p hx).trans_le (weight_le_map p f x))

private lemma ent_map_le {α β : Type*} (p : Dist α) (f : α → β) : ent (p.map f) ≤ ent p := by
  rw [ent_eq, ent_eq, avg_map]
  apply neg_le_neg
  apply avg_mono
  intro x hx
  exact Real.log_le_log (weight_pos p hx) (weight_le_map p f x)

private lemma map_congr {α β : Type*} (p : Dist α) {f g : α → β}
    (h : ∀ x, p.weights x ≠ 0 → f x = g x) : p.map f = p.map g := by
  apply StdSimplex.ext
  exact Finsupp.mapDomain_congr rfl (fun x hx => h x (Finsupp.mem_support_iff.mp hx))

private lemma ent_map_eq {α β : Type*} (p : Dist α) (f : α → β) (g : β → α)
    (h : ∀ x, p.weights x ≠ 0 → g (f x) = x) : ent (p.map f) = ent p := by
  apply le_antisymm (ent_map_le p f)
  have e : (p.map f).map g = p := by
    rw [StdSimplex.map_map]
    exact (map_congr p h).trans (StdSimplex.map_id p)
  calc
    ent p = ent ((p.map f).map g) := congrArg ent e.symm
    _ ≤ ent (p.map f) := ent_map_le (p.map f) g

private lemma ent_single {α : Type*} (x : α) : ent (StdSimplex.single x : Dist α) = 0 := by
  simp [ent]

private noncomputable def bind {α β : Type*} (p : Dist α) (q : α → Dist β) : Dist β := p.iConvexComb q

private lemma bind_weights {α β : Type*} (p : Dist α) (q : α → Dist β) (y : β) :
    (bind p q).weights y = avg p (fun x => (q x).weights y) := by
  simp [bind, iConvexComb, StdSimplex.weights_sConvexComb, Finsupp.sum_mapDomain_index,
    Finsupp.sum_apply, avg, add_smul]

private lemma avg_bind {α β : Type*} (p : Dist α) (q : α → Dist β) (f : β → ℝ) :
    avg (bind p q) f = avg p (fun x => avg (q x) f) := by
  simp [avg, bind, iConvexComb, Finsupp.sum_mapDomain_index,
    Finsupp.sum_sum_index, Finsupp.sum_smul_index, add_mul, add_smul,
    mul_assoc, ← Finsupp.mul_sum]

private lemma bind_map {α β γ : Type*} (p : Dist α) (q : α → Dist β) (f : β → γ) :
    (bind p q).map f = bind p (fun x => (q x).map f) := by
  exact map_iConvexComb p q

open Convexity.StdSimplex (prod)

/-- The canonical product `Convexity.StdSimplex.prod` agrees with the sequential bind. -/
private lemma bind_mk_weights {α β : Type*} (p : Dist α) (q : Dist β) (x : α) (y : β) :
    (bind p fun a => q.map (Prod.mk a)).weights (x, y) = p.weights x * q.weights y := by
  classical
  rw [bind_weights, avg_def]
  have hm (a : α) : (q.map (Prod.mk a)).weights (x, y) =
      if a = x then q.weights y else 0 := by
    by_cases ha : a = x
    · subst a
      simp [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective
        (show Function.Injective (Prod.mk x : β → α × β) from fun _ _ h => (Prod.mk.inj h).2)]
    · rw [map_weight]
      simp [ha]
  simp_rw [hm, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases hx : x ∈ p.weights.support
  · simp [hx]
  · simp [hx, Finsupp.notMem_support_iff.mp hx]

private lemma prod_eq_bind {α β : Type*} (p : Dist α) (q : Dist β) :
    prod p q = bind p fun x => q.map (Prod.mk x) := by
  apply StdSimplex.ext
  ext ⟨x, y⟩
  rw [StdSimplex.prod_apply, bind_mk_weights]

private lemma avg_prod {α β : Type*} (p : Dist α) (q : Dist β) (f : α × β → ℝ) :
    avg (prod p q) f = avg p (fun x => avg q (fun y => f (x, y))) := by
  simp [prod_eq_bind, avg_bind, avg_map]

private lemma ent_prod {α β : Type*} (p : Dist α) (q : Dist β) : ent (prod p q) = ent p + ent q := by
  rw [ent_eq, avg_prod]
  have e : avg p (fun x => avg q (fun y => Real.log ((prod p q).weights (x, y)))) =
      avg p (fun x => Real.log (p.weights x)) + avg q (fun y => Real.log (q.weights y)) := by
    calc
      _ = avg p (fun x => avg q (fun y => Real.log (p.weights x) + Real.log (q.weights y))) := by
        apply avg_congr
        intro x hx
        apply avg_congr
        intro y hy
        rw [StdSimplex.prod_apply, Real.log_mul hx hy]
      _ = _ := by simp [avg_add, avg_const]
  rw [e, neg_add, ← ent_eq, ← ent_eq]

private lemma exists_le_avg {α : Type*} (p : Dist α) (f : α → ℝ) :
    ∃ x, p.weights x ≠ 0 ∧ f x ≤ avg p f := by
  by_contra! h
  have ht : avg p (fun _ => avg p f) < avg p f := by
    apply Finset.sum_lt_sum_of_nonempty p.support_weights_nonempty
    intro x hx
    have hp := Finsupp.mem_support_iff.mp hx
    exact mul_lt_mul_of_pos_left (h x hp) (weight_pos p hp)
  simp [avg_const] at ht

private lemma sum_support_le {α : Type*} (p : Dist α) (s : Finset α) :
    ∑ x ∈ s, p.weights x ≤ 1 := by
  classical
  have he : ∑ x ∈ s, p.weights x = ∑ x ∈ s ∩ p.weights.support, p.weights x := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    exact Finsupp.notMem_support_iff.mp (fun hs => hn (Finset.mem_inter.mpr ⟨hx, hs⟩))
  rw [he, ← p.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun x _ _ => p.weights_nonneg x)

private lemma cross_entropy {α : Type*} (p q : Dist α)
    (h : ∀ x, p.weights x ≠ 0 → q.weights x ≠ 0) :
    ent p ≤ - avg p (fun x => Real.log (q.weights x)) := by
  have hs : avg p (fun x => q.weights x / p.weights x) ≤ 1 := by
    calc
      _ = ∑ x ∈ p.weights.support, q.weights x := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp
        field_simp [Finsupp.mem_support_iff.mp hx]
      _ ≤ 1 := sum_support_le q _
  have ht := avg_mono p (f := fun x => Real.log (q.weights x) - Real.log (p.weights x))
    (g := fun x => q.weights x / p.weights x - 1) (fun x hx => by
      rw [← Real.log_div (h x hx) hx]
      exact Real.log_le_sub_one_of_pos (div_pos (weight_pos q (h x hx)) (weight_pos p hx)))
  rw [avg_sub, avg_sub, avg_const] at ht
  rw [ent_eq]
  linarith

private lemma subadditivity {α β γ : Type*} (p : Dist α) (f : α → β) (g : α → γ) :
    ent (p.map (fun x => (f x, g x))) ≤ ent (p.map f) + ent (p.map g) := by
  let r := p.map (fun x => (f x, g x))
  have hm₁ : r.map Prod.fst = p.map f := by simp [r, StdSimplex.map_map]
  have hm₂ : r.map Prod.snd = p.map g := by simp [r, StdSimplex.map_map]
  have hs (z : β × γ) (hz : r.weights z ≠ 0) :
      (p.map f).weights z.1 ≠ 0 ∧ (p.map g).weights z.2 ≠ 0 := by
    constructor
    · rw [← hm₁]; exact map_weight_ne r Prod.fst hz
    · rw [← hm₂]; exact map_weight_ne r Prod.snd hz
  have hc := cross_entropy r (prod (p.map f) (p.map g)) (fun z hz => by
    rw [StdSimplex.prod_apply]; exact mul_ne_zero (hs z hz).1 (hs z hz).2)
  have he : avg r (fun z => Real.log ((prod (p.map f) (p.map g)).weights z)) =
      avg (p.map f) (fun x => Real.log ((p.map f).weights x)) +
      avg (p.map g) (fun y => Real.log ((p.map g).weights y)) := by
    calc
      _ = avg r (fun z => Real.log ((p.map f).weights z.1) +
          Real.log ((p.map g).weights z.2)) := by
        apply avg_congr
        intro z hz
        rw [StdSimplex.prod_apply, Real.log_mul (hs z hz).1 (hs z hz).2]
      _ = _ := by
        rw [avg_add]
        congr 1
        · exact (avg_map r Prod.fst _).symm.trans (congrArg (fun u => avg u
            (fun x => Real.log ((p.map f).weights x))) hm₁)
        · exact (avg_map r Prod.snd _).symm.trans (congrArg (fun u => avg u
            (fun x => Real.log ((p.map g).weights x))) hm₂)
  rw [he, neg_add, ← ent_eq, ← ent_eq] at hc
  exact hc

private noncomputable def uniform {α : Type*} (s : Finset α) (hs : s.Nonempty) : Dist α where
  weights := s.sum fun x => Finsupp.single x (s.card : ℝ)⁻¹
  nonneg := by
    classical
    intro x
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_nonneg
    intro y hy
    by_cases h : y = x <;> simp [h]
  total := by
    classical
    simp [Finsupp.sum_finsetSum, hs.card_ne_zero]

private lemma uniform_weight {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (x : α) :
    (uniform s hs).weights x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  simp [uniform, Finsupp.single_apply, eq_comm]

private lemma ent_uniform {α : Type*} (s : Finset α) (hs : s.Nonempty) : ent (uniform s hs) = Real.log s.card := by
  classical
  rw [ent_eq]
  have hc : ∀ x, (uniform s hs).weights x ≠ 0 → Real.log ((uniform s hs).weights x) =
      - Real.log s.card := by
    intro x hx
    rw [uniform_weight] at hx ⊢
    split_ifs with h
    · exact Real.log_inv _
    · exact False.elim (hx (by simp [h]))
  rw [avg_congr _ hc, avg_const, neg_neg]

private lemma uniform_ne {α : Type*} (s : Finset α) (hs : s.Nonempty) (x : α) :
    (uniform s hs).weights x ≠ 0 ↔ x ∈ s := by
  classical
  simp [uniform_weight, hs.card_ne_zero]

private lemma ent_le_log_card {α : Type*} (p : Dist α) (s : Finset α)
    (h : ∀ x, p.weights x ≠ 0 → x ∈ s) : ent p ≤ Real.log s.card := by
  classical
  obtain ⟨x, hx⟩ := p.support_weights_nonempty
  have hs : s.Nonempty := ⟨x, h x (Finsupp.mem_support_iff.mp hx)⟩
  have hh := cross_entropy p (uniform s hs) (fun x hx => (uniform_ne s hs x).mpr (h x hx))
  have he : avg p (fun x => Real.log ((uniform s hs).weights x)) = -Real.log s.card := by
    rw [avg_congr p (g := fun _ => -Real.log s.card), avg_const]
    intro x hx
    simp [uniform_weight, h x hx]
  simpa [he] using hh

private lemma ent_map_inj {α β : Type*} (p : Dist α) (f : α → β) (hf : Function.Injective f) :
    ent (p.map f) = ent p := by
  classical
  let := p.nonempty
  exact ent_map_eq p f (Function.invFun f) (fun _ _ => Function.leftInverse_invFun hf _)

private lemma map_support {α β : Type*} (p : Dist α) (f : α → β) {y : β} :
    (p.map f).weights y ≠ 0 ↔ ∃ x, p.weights x ≠ 0 ∧ f x = y := by
  classical
  constructor
  · intro hy
    by_contra! hn
    apply hy
    rw [map_weight]
    apply Finset.sum_eq_zero
    intro x hx
    simp [hn x (Finsupp.mem_support_iff.mp hx)]
  · rintro ⟨x, hx, rfl⟩
    exact map_weight_ne p f hx

private noncomputable def cond {α β : Type*} (p : Dist α) (f : α → β) (y : β) : Dist α := by
  classical
  exact if h : ∃ x, f x = y ∧ p.weights x ≠ 0 then
    p.restrict {x | f x = y} h else p

private lemma cond_weight {α β : Type*} (p : Dist α) (f : α → β) {y : β}
    (hy : (p.map f).weights y ≠ 0) (x : α) :
    (cond p f y).weights x = if f x = y then p.weights x / (p.map f).weights y else 0 := by
  classical
  have hh : ∃ x, f x = y ∧ p.weights x ≠ 0 := by
    obtain ⟨x, hx, hxy⟩ := map_support p f |>.mp hy
    exact ⟨x, hxy, hx⟩
  simp only [cond, dite_eq_left hh, StdSimplex.weights_restrict]
  have he : (p.weights.filter (fun x => x ∈ {x | f x = y})).sum (fun _ a => a) =
      (p.map f).weights y := by
    rw [map_weight, Finsupp.sum_filter_index]
    simp [Finsupp.support_filter, Finset.sum_filter]
  rw [he]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.filter_apply,
    Set.mem_ofPred_eq]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

private lemma cond_ne {α β : Type*} (p : Dist α) (f : α → β) {y : β}
    (hy : (p.map f).weights y ≠ 0) (x : α) :
    (cond p f y).weights x ≠ 0 ↔ p.weights x ≠ 0 ∧ f x = y := by
  classical
  rw [cond_weight p f hy]
  by_cases hx : f x = y
  · simp only [hx, ite_true, ne_eq, div_eq_zero_iff, not_or, and_true]
    exact and_iff_left hy
  · simp [hx]

private lemma avg_cond {α β : Type*} (p : Dist α) (f : α → β) {y : β}
    (hy : (p.map f).weights y ≠ 0) (g : α → ℝ) :
    avg (cond p f y) g = ((p.map f).weights y)⁻¹ *
      avg p (fun x => if f x = y then g x else 0) := by
  classical
  have hs : (cond p f y).weights.support = p.weights.support.filter (fun x => f x = y) := by
    ext x; simp [cond_ne p f hy]
  rw [avg_def, hs, Finset.sum_filter, avg_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [cond_weight p f hy]
  split_ifs <;> simp [div_eq_mul_inv, mul_left_comm, mul_assoc]

private lemma avg_cond_mul {α β : Type*} (p : Dist α) (f : α → β) (y : β) (g : α → ℝ) :
    (p.map f).weights y * avg (cond p f y) g =
      avg p (fun x => if f x = y then g x else 0) := by
  classical
  by_cases hy : (p.map f).weights y = 0
  · rw [hy, zero_mul]
    symm
    rw [avg_congr p (g := fun _ => 0), avg_const]
    intro x hx
    have hxy : f x ≠ y := by
      intro he
      exact map_weight_ne p f hx (he ▸ hy)
    simp [hxy]
  · rw [avg_cond p f hy, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]

private lemma avg_conditioning {α β : Type*} (p : Dist α) (f : α → β) (g : α → ℝ) :
    avg (p.map f) (fun y => avg (cond p f y) g) = avg p g := by
  classical
  rw [avg_def]
  simp_rw [avg_cond_mul]
  simp only [avg_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.mul_sum, Finset.sum_ite_eq,
    ite_eq_left (Finsupp.mem_support_iff.mpr (map_weight_ne p f (Finsupp.mem_support_iff.mp hx)))]

private lemma avg_conditioning_map {α β : Type*} (p : Dist α) (f : α → β) (g : β → α → ℝ) :
    avg (p.map f) (fun y => avg (cond p f y) (g y)) = avg p (fun x => g (f x) x) := by
  calc
    _ = avg (p.map f) (fun y => avg (cond p f y) (fun x => g (f x) x)) := by
      apply avg_congr
      intro y hy
      apply avg_congr
      intro x hx
      rw [(cond_ne p f hy x).mp hx |>.2]
    _ = _ := avg_conditioning _ _ _

private lemma ent_chain {α β : Type*} (p : Dist α) (f : α → β) :
    ent p = ent (p.map f) + avg (p.map f) (fun y => ent (cond p f y)) := by
  have e : avg (p.map f) (fun y => ent (cond p f y)) =
      -avg p (fun x => Real.log (p.weights x)) +
        avg p (fun x => Real.log ((p.map f).weights (f x))) := by
    have hn : avg (p.map f) (fun y => ent (cond p f y)) =
        -(avg (p.map f) (fun y => avg (cond p f y)
          (fun x => Real.log ((cond p f y).weights x)))) := by
      simp only [ent_eq]
      simpa only [neg_one_mul] using avg_mul (p.map f) (-1) (fun y => avg (cond p f y)
        (fun x => Real.log ((cond p f y).weights x)))
    rw [hn, avg_conditioning_map]
    have hc : avg p (fun x => Real.log ((cond p f (f x)).weights x)) =
        avg p (fun x => Real.log (p.weights x) - Real.log ((p.map f).weights (f x))) := by
      apply avg_congr
      intro x hx
      rw [cond_weight _ _ (map_weight_ne p f hx), ite_eq_left rfl,
        Real.log_div hx (map_weight_ne p f hx)]
    rw [hc, avg_sub]
    ring
  rw [e, ent_eq, ent_eq, avg_map]
  ring

private lemma ent_map_chain {α β γ : Type*} (p : Dist α) (f : α → β) (g : α → γ) :
    ent (p.map (fun x => (f x, g x))) =
      ent (p.map f) + avg (p.map f) (fun y => ent ((cond p f y).map g)) := by
  let r := p.map (fun x => (f x, g x))
  have hm : r.map Prod.fst = p.map f := by simp [r, StdSimplex.map_map]
  have hc (y : β) (hy : (p.map f).weights y ≠ 0) :
      cond r Prod.fst y = (cond p f y).map (fun x => (y, g x)) := by
    classical
    apply StdSimplex.ext
    ext z
    rw [cond_weight r Prod.fst (hm ▸ hy), hm,
      map_weight (cond p f y) (fun x => (y, g x)) z,
      map_weight p (fun x => (f x, g x)) z]
    by_cases hz : z.1 = y
    · rcases z with ⟨b, c⟩
      dsimp at hz
      subst b
      simp only
      have hs : (cond p f y).weights.support = p.weights.support.filter (fun x => f x = y) := by
        ext x; simp [cond_ne p f hy]
      rw [hs, Finset.sum_filter, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x hx
      rw [cond_weight p f hy]
      by_cases hxy : f x = y <;> by_cases hxc : g x = c <;> simp [hxy, hxc]
    · rw [ite_eq_right hz]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      have : y ≠ z.1 := Ne.symm hz
      exact ite_eq_right (fun he => this (congrArg Prod.fst he))
  have he (y : β) (hy : (p.map f).weights y ≠ 0) :
      ent (cond r Prod.fst y) = ent ((cond p f y).map g) := by
    rw [hc y hy]
    have hmap : (cond p f y).map (fun x => (y, g x)) =
        ((cond p f y).map g).map (Prod.mk y) := by rw [StdSimplex.map_map]
    rw [hmap]
    exact ent_map_inj _ _ (fun _ _ h => (Prod.mk.inj h).2)
  rw [show p.map (fun x => (f x, g x)) = r from rfl, ent_chain r Prod.fst, hm,
    avg_congr _ he]

private lemma ent_of_factor {α β γ : Type*} (p : Dist α) (f : α → β) (g : α → γ) (t : γ → β)
    (h : ∀ x, p.weights x ≠ 0 → t (g x) = f x) :
    ent (p.map f) ≤ ent (p.map g) := by
  have he : (p.map g).map t = p.map f := by
    rw [StdSimplex.map_map]
    exact map_congr p h
  rw [← he]
  exact ent_map_le _ _

private lemma ent_eq_factors {α β γ : Type*} (p : Dist α) (f : α → β) (g : α → γ)
    (s : β → γ) (t : γ → β)
    (hs : ∀ x, p.weights x ≠ 0 → s (f x) = g x)
    (ht : ∀ x, p.weights x ≠ 0 → t (g x) = f x) :
    ent (p.map f) = ent (p.map g) :=
  le_antisymm (ent_of_factor p f g t ht) (ent_of_factor p g f s hs)

private lemma conditioning_le {α β γ : Type*} (p : Dist α) (f : α → β) (g : α → γ) :
    avg (p.map f) (fun y => ent ((cond p f y).map g)) ≤ ent (p.map g) := by
  have hs := subadditivity p f g
  rw [ent_map_chain] at hs
  linarith

private lemma submodularity {α β γ : Type*} {δ : Type*} (p : Dist α) (f : α → β) (g : α → γ) (h : α → δ) :
    ent (p.map (fun x => (h x, (f x, g x)))) + ent (p.map h) ≤
      ent (p.map (fun x => (h x, f x))) + ent (p.map (fun x => (h x, g x))) := by
  rw [ent_map_chain p h (fun x => (f x, g x)), ent_map_chain p h f,
    ent_map_chain p h g]
  have he := avg_mono (p.map h) (fun y _ => subadditivity (cond p h y) f g)
  rw [avg_add] at he
  linarith

private lemma bind_weight_ne {α β : Type*} (p : Dist α) (q : α → Dist β) {x : α} {y : β}
    (hx : p.weights x ≠ 0) (hy : (q x).weights y ≠ 0) : (bind p q).weights y ≠ 0 := by
  rw [bind_weights, avg_def]
  apply ne_of_gt
  exact (mul_pos (weight_pos p hx) (weight_pos (q x) hy)).trans_le
    (Finset.single_le_sum (fun z _ => mul_nonneg (p.weights_nonneg z) ((q z).weights_nonneg y))
      (Finsupp.mem_support_iff.mpr hx))

private lemma ent_bind_ge {α β : Type*} (p : Dist α) (q : α → Dist β) :
    avg p (fun x => ent (q x)) ≤ ent (bind p q) := by
  have he := avg_mono p (fun x hx => cross_entropy (q x) (bind p q)
    (fun y hy => bind_weight_ne p q hx hy))
  have hh : avg p (fun x => -avg (q x) (fun y => Real.log ((bind p q).weights y))) =
      -avg (bind p q) (fun y => Real.log ((bind p q).weights y)) := by
    rw [avg_bind]
    simpa only [neg_one_mul] using avg_mul p (-1)
      (fun x => avg (q x) (fun y => Real.log ((bind p q).weights y)))
  rw [hh, ← ent_eq] at he
  exact he

private lemma prod_map_fst {α β : Type*} (p : Dist α) (q : Dist β) : (prod p q).map Prod.fst = p := by
  apply StdSimplex.ext
  ext x
  rw [prod_eq_bind, bind_map, bind_weights]
  simp only [StdSimplex.map_map, StdSimplex.map_const]
  classical
  simp [avg_def, StdSimplex.single, Finsupp.single_apply, eq_comm]

private lemma prod_map_snd {α β : Type*} (p : Dist α) (q : Dist β) : (prod p q).map Prod.snd = q := by
  apply StdSimplex.ext
  ext y
  rw [prod_eq_bind, bind_map, bind_weights]
  simp [StdSimplex.map_map, avg_const]

private lemma prod_map {α β γ : Type*} (p : Dist α) (q : Dist β) (f : α → γ) {δ : Type*} (g : β → δ) :
    (prod p q).map (fun z => (f z.1, g z.2)) = prod (p.map f) (q.map g) := by
  apply StdSimplex.ext
  ext z
  classical
  rw [map_weight, StdSimplex.prod_apply]
  have he : ∑ x ∈ (prod p q).weights.support,
      (if (f x.1, g x.2) = z then (prod p q).weights x else 0) =
      avg (prod p q) (fun x => if (f x.1, g x.2) = z then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    dsimp
    split_ifs <;> simp_all
  rw [he, avg_prod]
  rcases z with ⟨a, b⟩
  have hh (x : α) : avg q (fun y => if (f x, g y) = (a, b) then (1 : ℝ) else 0) =
      if f x = a then (q.map g).weights b else 0 := by
    by_cases hx : f x = a
    · simp only [hx, Prod.mk.injEq, true_and, ite_true]
      rw [map_weight, avg_def]
      apply Finset.sum_congr rfl
      intro y hy
      split_ifs <;> simp
    · simp [hx, avg_const]
  simp_rw [hh]
  rw [avg_def, map_weight p f a, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

private lemma prod_swap {α β : Type*} (p : Dist α) (q : Dist β) : (prod p q).map Prod.swap = prod q p := by
  classical
  apply StdSimplex.ext
  ext z
  change (Finsupp.mapDomain Prod.swap (prod p q).weights) (Prod.swap (Prod.swap z)) = _
  rw [Finsupp.mapDomain_apply_of_injective (show Function.Injective (Prod.swap : α × β → β × α)
    from (Equiv.prodComm α β).injective), StdSimplex.prod_apply, StdSimplex.prod_apply, mul_comm]
  rfl

/-! ### Entropic Ruzsa distance and projection -/

private noncomputable def diff {G : Type*} [AddCommGroup G] (p q : Dist G) : Dist G :=
  (prod p q).map (fun z => z.1 - z.2)

private noncomputable def dist {G : Type*} [AddCommGroup G]
    (p q : Dist G) : ℝ := ent (diff p q) - ent p / 2 - ent q / 2

private lemma diff_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (p q : Dist G) (f : G →+ H) :
    (diff p q).map f = diff (p.map f) (q.map f) := by
  rw [diff, StdSimplex.map_map, diff, ← prod_map, StdSimplex.map_map]
  congr 1
  funext z
  exact f.map_sub z.1 z.2

private lemma diff_swap {G : Type*} [AddCommGroup G] (p q : Dist G) : ent (diff p q) = ent (diff q p) := by
  have he : (diff p q).map Neg.neg = diff q p := by
    rw [diff, StdSimplex.map_map, diff, ← prod_swap, StdSimplex.map_map]
    congr 1
    funext z
    exact neg_sub _ _
  rw [← he]
  exact (ent_map_inj _ Neg.neg neg_injective).symm

private lemma dist_symm {G : Type*} [AddCommGroup G] (p q : Dist G) : dist p q = dist q p := by
  unfold dist
  rw [diff_swap]
  ring

private lemma ent_diff_ge_right {G : Type*} [AddCommGroup G] (p q : Dist G) : ent q ≤ ent (diff p q) := by
  have he : diff p q = bind p (fun x => q.map (fun y => x - y)) := by
    rw [diff, prod_eq_bind, bind_map]
    simp only [StdSimplex.map_map]
  rw [he]
  have hh := ent_bind_ge p (fun x => q.map (fun y => x - y))
  have hc : ∀ x, ent (q.map (fun y => x - y)) = ent q :=
    fun x => ent_map_inj q _ (fun _ _ h => sub_right_injective h)
  simpa only [hc, avg_const] using hh

private lemma ent_diff_ge_left {G : Type*} [AddCommGroup G] (p q : Dist G) : ent p ≤ ent (diff p q) := by
  rw [diff_swap]
  exact ent_diff_ge_right q p

private lemma dist_nonneg {G : Type*} [AddCommGroup G] (p q : Dist G) : 0 ≤ dist p q := by
  have h₁ := ent_diff_ge_left p q
  have h₂ := ent_diff_ge_right p q
  unfold dist
  linarith

private lemma ent_sub_le_dist {G : Type*} [AddCommGroup G] (p q : Dist G) : ent p - ent q ≤ 2 * dist p q := by
  have he := ent_diff_ge_left p q
  unfold dist
  linarith

private lemma dist_single {G : Type*} [AddCommGroup G] (p : Dist G) (a : G) : dist p (.single a) = ent p / 2 := by
  have hp : prod p (StdSimplex.single a) = p.map (fun x => (x, a)) := by
    apply StdSimplex.ext
    ext z
    classical
    rw [StdSimplex.prod_apply, map_weight]
    rcases z with ⟨x, y⟩
    simp only [StdSimplex.single, Finsupp.single_apply]
    by_cases hy : a = y
    · subst y
      simp [eq_comm, Finsupp.mem_support_iff]
    · simp [hy, Ne.symm hy]
  unfold dist diff
  rw [hp, StdSimplex.map_map, ent_single,
    ent_map_inj p (fun x => x - a) (sub_left_injective)]
  ring

private lemma ent_map_prod_left {α β γ : Type*} (p : Dist α) (q : Dist β) (f : α → γ) :
    ent ((prod p q).map (fun z => f z.1)) = ent (p.map f) := by
  have h : (prod p q).map (fun z => f z.1) = ((prod p q).map Prod.fst).map f := by
    rw [StdSimplex.map_map]
  rw [h, prod_map_fst]

private lemma map_prod_left {α β γ : Type*} (p : Dist α) (q : Dist β) (f : α → γ) :
    (prod p q).map (fun z => (f z.1, z.2)) = prod (p.map f) q := by
  simpa only [StdSimplex.map_id, id_eq] using prod_map p q f id

private lemma map_prod_right {α β γ : Type*} (p : Dist α) (q : Dist β) (f : β → γ) :
    (prod p q).map (fun z => (z.1, f z.2)) = prod p (q.map f) := by
  simpa only [StdSimplex.map_id, id_eq] using prod_map p q id f

private lemma coupling_left_diff {G : Type*} [AddCommGroup G] (r : Dist (G × G)) (q : Dist G) :
    (prod r q).map (fun z => z.1.1 - z.2) = diff (r.map Prod.fst) q := by
  rw [diff, ← map_prod_left, StdSimplex.map_map]

private lemma coupling_right_diff {G : Type*} [AddCommGroup G] (r : Dist (G × G)) (q : Dist G) :
    (prod r q).map (fun z => z.2 - z.1.2) = diff q (r.map Prod.snd) := by
  rw [diff, ← map_prod_right, ← prod_swap r q, StdSimplex.map_map]
  rw [StdSimplex.map_map]
  rfl

private lemma ent_triangle_total {G : Type*} [AddCommGroup G] (r : Dist (G × G)) (q : Dist G) :
    ent ((prod r q).map (fun z => (z.1.1 - z.1.2, (z.1.1 - z.2, z.1.2)))) = ent r + ent q := by
  rw [ent_map_eq (prod r q) _ (fun z => ((z.2.2 + z.1, z.2.2), z.2.2 + z.1 - z.2.1))]
  · exact ent_prod r q
  · rintro ⟨⟨x, z⟩, y⟩ hz
    apply Prod.ext
    · apply Prod.ext
      · dsimp; abel
      · rfl
    · dsimp; abel

private lemma ent_triangle_pair {G : Type*} [AddCommGroup G] (r : Dist (G × G)) (q : Dist G) :
    ent ((prod r q).map (fun z => (z.1.1 - z.1.2, z.1.2))) = ent r := by
  calc
    _ = ent ((prod r q).map Prod.fst) :=
      ent_eq_factors (prod r q) _ _ (fun z => (z.1 + z.2, z.2))
        (fun z => (z.1 - z.2, z.2)) (fun z _ => by
          apply Prod.ext
          · dsimp; abel
          · rfl) (fun _ _ => rfl)
    _ = ent r := by rw [prod_map_fst]

private lemma ent_triangle_cross {G : Type*} [AddCommGroup G] (r : Dist (G × G)) (q : Dist G) :
    ent ((prod r q).map (fun z => (z.1.1 - z.1.2, z.1.1 - z.2))) ≤
      ent (diff (r.map Prod.fst) q) + ent (diff q (r.map Prod.snd)) := by
  have he : ent ((prod r q).map (fun z => (z.1.1 - z.1.2, z.1.1 - z.2))) =
      ent ((prod r q).map (fun z => (z.1.1 - z.2, z.2 - z.1.2))) := by
    exact ent_eq_factors (prod r q) _ _ (fun z => (z.2, z.1 - z.2))
      (fun z => (z.1 + z.2, z.1)) (fun z _ => by
        apply Prod.ext
        · rfl
        · dsimp; abel) (fun z _ => by
        apply Prod.ext
        · dsimp; abel
        · rfl)
  rw [he]
  have ht := subadditivity (prod r q) (fun z => z.1.1 - z.2) (fun z => z.2 - z.1.2)
  rw [coupling_left_diff, coupling_right_diff] at ht
  exact ht

private lemma ent_triangle_coupling {G : Type*} [AddCommGroup G] (r : Dist (G × G)) (q : Dist G) :
    ent (r.map (fun z => z.1 - z.2)) ≤
      ent (diff (r.map Prod.fst) q) + ent (diff q (r.map Prod.snd)) - ent q := by
  have ht := submodularity (prod r q) (fun z => z.1.1 - z.2)
    (fun z => z.1.2) (fun z => z.1.1 - z.1.2)
  rw [ent_triangle_total, ent_triangle_pair,
    ent_map_prod_left r q (fun z => z.1 - z.2)] at ht
  have hc := ent_triangle_cross r q
  linarith only [ht, hc]

private lemma dist_triangle {G : Type*} [AddCommGroup G] (p q r : Dist G) : dist p r ≤ dist p q + dist q r := by
  have h := ent_triangle_coupling (prod p r) q
  rw [prod_map_fst, prod_map_snd] at h
  change ent (diff p r) ≤ _ at h
  unfold dist
  linarith

private lemma conditioning_refine {α β γ : Type*} {δ : Type*} (p : Dist α) (f : α → β)
    (t : β → γ) (g : α → δ) :
    avg (p.map f) (fun y => ent ((cond p f y).map g)) ≤
      avg (p.map (fun x => t (f x))) (fun y => ent ((cond p (fun x => t (f x)) y).map g)) := by
  have h := submodularity p g f (fun x => t (f x))
  have h₁ : ent (p.map (fun x => (t (f x), (g x, f x)))) =
      ent (p.map (fun x => (f x, g x))) := by
    exact ent_eq_factors p _ _ (fun z => (z.2.2, z.2.1))
      (fun z => (t z.1, (z.2, z.1))) (fun _ _ => rfl) (fun _ _ => rfl)
  have h₂ : ent (p.map (fun x => (t (f x), f x))) = ent (p.map f) := by
    exact ent_eq_factors p _ _ Prod.snd (fun y => (t y, y))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [h₁, h₂, ent_map_chain p f g, ent_map_chain p (fun x => t (f x)) g] at h
  linarith

private lemma cond_prod {α β γ : Type*} (p : Dist α) (q : Dist β) (f : α → γ) {δ : Type*} (g : β → δ)
    {y : γ} {z : δ} (hy : (p.map f).weights y ≠ 0) (hz : (q.map g).weights z ≠ 0) :
    cond (prod p q) (fun x => (f x.1, g x.2)) (y, z) = prod (cond p f y) (cond q g z) := by
  have hp : ((prod p q).map (fun x => (f x.1, g x.2))).weights (y, z) ≠ 0 := by
    rw [prod_map, StdSimplex.prod_apply]
    exact mul_ne_zero hy hz
  apply StdSimplex.ext
  ext x
  rw [cond_weight _ _ hp, prod_map, StdSimplex.prod_apply, StdSimplex.prod_apply,
    StdSimplex.prod_apply, cond_weight p f hy, cond_weight q g hz]
  rcases x with ⟨a, b⟩
  by_cases h₁ : f a = y <;> by_cases h₂ : g b = z <;>
    simp [h₁, h₂, div_mul_div_comm]

private lemma projection_dist {G H : Type*} [AddCommGroup G] [AddCommGroup H] (p q : Dist G) (f : G →+ H) :
    dist (p.map f) (q.map f) +
      avg (prod (p.map f) (q.map f)) (fun z => dist (cond p f z.1) (cond q f z.2)) ≤
        dist p q := by
  let r := prod p q
  let g : G × G → G := fun z => z.1 - z.2
  let j : G × G → H × H := fun z => (f z.1, f z.2)
  have hc := conditioning_refine r j (fun z => z.1 - z.2) g
  have he : ent (r.map g) = ent (r.map (fun x => f (g x))) +
      avg (r.map (fun x => f (g x))) (fun y => ent ((cond r (fun x => f (g x)) y).map g)) := by
    have hh := ent_map_chain r (fun x => f (g x)) g
    have ht : ent (r.map (fun x => (f (g x), g x))) = ent (r.map g) :=
      ent_eq_factors r _ _ Prod.snd (fun x => (f x, x)) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [ht] at hh
    exact hh
  have hm : (fun x => (j x).1 - (j x).2) = (fun x => f (g x)) := by
    funext x; exact (f.map_sub _ _).symm
  rw [hm] at hc
  have hj : r.map j = prod (p.map f) (q.map f) := prod_map p q f f
  have hconds : avg (r.map j) (fun z => ent ((cond r j z).map g)) =
      avg (prod (p.map f) (q.map f)) (fun z => ent (diff (cond p f z.1) (cond q f z.2))) := by
    rw [hj]
    apply avg_congr
    intro z hz
    rw [StdSimplex.prod_apply] at hz
    rw [show cond r j z = prod (cond p f z.1) (cond q f z.2) from
      cond_prod p q f f (mul_ne_zero_iff.mp hz).1 (mul_ne_zero_iff.mp hz).2]
    rfl
  rw [hconds] at hc
  have hd : r.map (fun x => f (g x)) = diff (p.map f) (q.map f) := by
    rw [← diff_map, diff, StdSimplex.map_map]
  have hp := ent_chain p f
  have hq := ent_chain q f
  have hav : avg (prod (p.map f) (q.map f))
      (fun z => dist (cond p f z.1) (cond q f z.2)) =
      avg (prod (p.map f) (q.map f))
        (fun z => ent (diff (cond p f z.1) (cond q f z.2))) -
      avg (p.map f) (fun x => ent (cond p f x)) / 2 -
      avg (q.map f) (fun x => ent (cond q f x)) / 2 := by
    unfold dist
    simp only [avg_sub, div_eq_mul_inv]
    simp_rw [mul_comm (ent _) (2 : ℝ)⁻¹]
    rw [avg_mul, avg_mul]
    simp only [avg_prod, avg_const, mul_comm]
  rw [hd] at he hc
  change ent (diff p q) = _ at he
  rw [hav]
  unfold dist
  linarith

private lemma dist_map_le {G H : Type*} [AddCommGroup G] [AddCommGroup H] (p q : Dist G) (f : G →+ H) :
    dist (p.map f) (q.map f) ≤ dist p q := by
  have h := projection_dist p q f
  have ha := avg_nonneg (prod (p.map f) (q.map f))
    (fun z _ => dist_nonneg (cond p f z.1) (cond q f z.2))
  linarith

private lemma prod_assoc {α β γ : Type*} (p : Dist α) (q : Dist β) (r : Dist γ) :
    (prod (prod p q) r).map (fun z => (z.1.1, (z.1.2, z.2))) = prod p (prod q r) := by
  apply StdSimplex.ext
  ext z
  change (Finsupp.mapDomain (Equiv.prodAssoc α β γ) (prod (prod p q) r).weights)
    ((Equiv.prodAssoc α β γ) ((z.1, z.2.1), z.2.2)) = _
  rw [Finsupp.mapDomain_apply_of_injective (Equiv.prodAssoc α β γ).injective]
  rcases z with ⟨x, ⟨y, z⟩⟩
  simp only [StdSimplex.prod_apply, mul_assoc]

private lemma prod_three_perm {α β γ : Type*} (p : Dist α) (q : Dist β) (r : Dist γ) :
    (prod (prod p q) r).map (fun z => (z.1.2, (z.1.1, z.2))) = prod q (prod p r) := by
  have h := prod_assoc q p r
  rw [← prod_swap p q, ← map_prod_left, StdSimplex.map_map] at h
  exact h

private lemma sum_diff_bound {G : Type*} [AddCommGroup G] (p q r : Dist G) :
    ent ((prod (prod p q) r).map (fun z => z.1.1 - z.1.2 - z.2)) ≤
      ent (diff p q) + ent (diff p r) - ent p := by
  let u := prod (prod p q) r
  let h : (G × G) × G → G := fun z => z.1.1 - z.1.2 - z.2
  have hs := submodularity u (fun z => z.1.2) Prod.snd h
  have htot : ent (u.map (fun z => (h z, (z.1.2, z.2)))) = ent p + ent q + ent r := by
    rw [ent_map_eq u _ (fun z => ((z.1 + z.2.1 + z.2.2, z.2.1), z.2.2))]
    · rw [ent_prod, ent_prod]
    · rintro ⟨⟨x, y⟩, z⟩ _
      apply Prod.ext
      · apply Prod.ext
        · dsimp [h]; abel
        · rfl
      · rfl
  have hleft : ent (u.map (fun z => (h z, z.1.2))) = ent q + ent (diff p r) := by
    have he : ent (u.map (fun z => (h z, z.1.2))) =
        ent (u.map (fun z => (z.1.2, z.1.1 - z.2))) := by
      exact ent_eq_factors u _ _ (fun z => (z.2, z.1 + z.2)) (fun z => (z.2 - z.1, z.1))
        (fun z _ => by apply Prod.ext <;> first | rfl | (dsimp [h]; abel))
        (fun z _ => by apply Prod.ext <;> first | rfl | (dsimp [h]; abel))
    rw [he]
    have hm : u.map (fun z => (z.1.2, z.1.1 - z.2)) = prod q (diff p r) := by
      rw [diff, ← map_prod_right, ← prod_three_perm p q r, StdSimplex.map_map]
    rw [hm, ent_prod]
  have hright : ent (u.map (fun z => (h z, z.2))) = ent (diff p q) + ent r := by
    have he : ent (u.map (fun z => (h z, z.2))) = ent (u.map (fun z => (z.1.1 - z.1.2, z.2))) := by
      exact ent_eq_factors u _ _ (fun z => (z.1 + z.2, z.2)) (fun z => (z.1 - z.2, z.2))
        (fun z _ => by apply Prod.ext <;> first | rfl | (dsimp [h]; abel)) (fun _ _ => rfl)
    rw [he]
    have hm : u.map (fun z => (z.1.1 - z.1.2, z.2)) = prod (diff p q) r := by
      exact map_prod_left (prod p q) r (fun z => z.1 - z.2)
    rw [hm, ent_prod]
  rw [htot, hleft, hright] at hs
  linarith only [hs]

private lemma double_bound {G : Type*} [AddCommGroup G]
    (p q : Dist G) (hinj : Function.Injective (fun x : G => x + x)) :
    dist p (q.map (fun y => y + y)) ≤ 5 * dist p q := by
  let u := prod (prod p q) q
  let h : (G × G) × G → G := fun z => z.1.1 - (z.1.2 + z.1.2)
  have hs := submodularity u (fun z => z.1.1) (fun z => z.1.2 - z.2) h
  have htotal : ent (u.map (fun z => (h z, (z.1.1, z.1.2 - z.2)))) = ent p + 2 * ent q := by
    let d := Function.invFun (fun x : G => x + x)
    have hd (y : G) : d (y + y) = y := Function.leftInverse_invFun hinj y
    rw [ent_map_eq u _ (fun z => ((z.2.1, d (z.2.1 - z.1)), d (z.2.1 - z.1) - z.2.2))]
    · rw [ent_prod, ent_prod]; ring
    · rintro ⟨⟨x, y⟩, z⟩ _
      dsimp [h]
      rw [sub_sub_cancel, hd]
      simp only [sub_sub_cancel]
  have hleft : ent (u.map (fun z => (h z, z.1.1))) = ent p + ent q := by
    let d := Function.invFun (fun x : G => x + x)
    have hd (y : G) : d (y + y) = y := Function.leftInverse_invFun hinj y
    have he : ent (u.map (fun z => (h z, z.1.1))) = ent (u.map Prod.fst) := by
      exact ent_eq_factors u _ _ (fun z => (z.2, d (z.2 - z.1)))
        (fun z => (z.1 - (z.2 + z.2), z.1)) (fun z _ => by
          dsimp [h]; rw [sub_sub_cancel, hd]) (fun _ _ => rfl)
    rw [he, prod_map_fst, ent_prod]
  have hright : ent (u.map (fun z => (h z, z.1.2 - z.2))) ≤
      ent (diff q q) + ent (u.map (fun z => z.1.1 - z.1.2 - z.2)) := by
    have he : ent (u.map (fun z => (h z, z.1.2 - z.2))) =
        ent (u.map (fun z => (z.1.2 - z.2, z.1.1 - z.1.2 - z.2))) := by
      exact ent_eq_factors u _ _ (fun z => (z.2, z.1 + z.2)) (fun z => (z.2 - z.1, z.1))
        (fun z _ => by apply Prod.ext <;> first | rfl | (dsimp [h]; abel))
        (fun z _ => by apply Prod.ext <;> first | rfl | (dsimp [h]; abel))
    rw [he]
    have hm : u.map (fun z => z.1.2 - z.2) = diff q q := by
      rw [diff, ← prod_map_snd p (prod q q), StdSimplex.map_map,
        ← prod_assoc, StdSimplex.map_map]
    simpa only [hm] using subadditivity u (fun z => z.1.2 - z.2)
      (fun z => z.1.1 - z.1.2 - z.2)
  have hh : ent (u.map h) = ent (diff p (q.map (fun y => y + y))) := by
    have hm : u.map h = diff p (q.map (fun y => y + y)) := by
      rw [diff, ← map_prod_right, ← prod_map_fst (prod p q) q, StdSimplex.map_map,
        StdSimplex.map_map]
    rw [hm]
  rw [htotal, hleft, hh] at hs
  have hb := sum_diff_bound p q q
  have ht := dist_triangle q p q
  rw [dist_symm q p] at ht
  have hd := ent_sub_le_dist q p
  rw [dist_symm q p] at hd
  have he := ent_map_inj q _ hinj
  unfold dist at ht hd ⊢
  rw [he]
  linarith only [hs, hright, hb, ht, hd]

private lemma mod_two_entropy {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p q : Dist G) (hinj : Function.Injective (fun x : G => x + x))
    (f : G →+ H) (hf : ∀ x, f (x + x) = 0) : ent (p.map f) ≤ 10 * dist p q := by
  have h₁ := dist_map_le p (q.map (fun x => x + x)) f
  have h₂ := double_bound p q hinj
  have hm : (q.map (fun x => x + x)).map f = .single 0 := by
    rw [StdSimplex.map_map]
    have he : (fun x => f (x + x)) = (fun _ : G => (0 : H)) := funext hf
    rw [he, StdSimplex.map_const]
  rw [hm, dist_single] at h₁
  linarith only [h₁, h₂]

private lemma fibre_uniform {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → β) {y : β}
    (hy : ((uniform s hs).map f).weights y ≠ 0) :
    ∃ ht : (s.filter (fun x => f x = y)).Nonempty,
      cond (uniform s hs) f y = uniform (s.filter (fun x => f x = y)) ht := by
  classical
  obtain ⟨x, hx, hxy⟩ := (map_support (uniform s hs) f).mp hy
  have ht : (s.filter (fun x => f x = y)).Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨(uniform_ne s hs x).mp hx, hxy⟩⟩
  refine ⟨ht, ?_⟩
  have hm : ((uniform s hs).map f).weights y =
      ((s.filter (fun x => f x = y)).card : ℝ) / s.card := by
    rw [map_weight]
    have he : (uniform s hs).weights.support = s := by ext z; simp [uniform_ne]
    rw [he]
    simp only [uniform_weight]
    calc
      _ = ∑ z ∈ s.filter (fun x => f x = y), (s.card : ℝ)⁻¹ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z hz
        rw [ite_eq_left hz]
      _ = _ := by simp [div_eq_mul_inv]
  apply StdSimplex.ext
  ext z
  rw [cond_weight _ _ hy, hm, uniform_weight, uniform_weight]
  by_cases hz : z ∈ s <;> by_cases hzy : f z = y <;>
    simp [hz, hzy, hs.card_ne_zero, div_eq_mul_inv]

private lemma uniform_map_weight {α β : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → β) (y : β) :
    ((uniform s hs).map f).weights y = ((s.filter (fun x => f x = y)).card : ℝ) / s.card := by
  rw [map_weight]
  have he : (uniform s hs).weights.support = s := by ext z; simp [uniform_ne]
  rw [he]
  calc
    _ = ∑ z ∈ s.filter (fun x => f x = y), (s.card : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      rw [uniform_weight, ite_eq_left hz]
    _ = _ := by simp [div_eq_mul_inv]

private lemma fibre_selection {G H : Type*} [AddCommGroup G] [AddCommGroup H] (p q : Dist G) (f : G →+ H) :
    ∃ x y, (p.map f).weights x ≠ 0 ∧ (q.map f).weights y ≠ 0 ∧
      dist (p.map f) (q.map f) * (-Real.log ((p.map f).weights x * (q.map f).weights y)) ≤
      (ent (p.map f) + ent (q.map f)) * (dist p q - dist (cond p f x) (cond q f y)) := by
  let r := prod (p.map f) (q.map f)
  let M := ent (p.map f) + ent (q.map f)
  let e := dist (p.map f) (q.map f)
  have hm : 0 ≤ M := add_nonneg (ent_nonneg _) (ent_nonneg _)
  obtain ⟨⟨x, y⟩, hxy, hsel⟩ := exists_le_avg r (fun z =>
    M * dist (cond p f z.1) (cond q f z.2) + e * (-Real.log (r.weights z)))
  have ha : avg r (fun z => -Real.log (r.weights z)) = M := by
    have he := ent_eq r
    have hn := avg_mul r (-1) (fun z => Real.log (r.weights z))
    simp only [neg_one_mul] at hn
    rw [hn, ← ent_eq, ent_prod]
  rw [avg_add, avg_mul, avg_mul, ha] at hsel
  have hp := projection_dist p q f
  have hh : M * avg r (fun z => dist (cond p f z.1) (cond q f z.2)) ≤
      M * (dist p q - e) := mul_le_mul_of_nonneg_left (by linarith only [hp]) hm
  change (prod (p.map f) (q.map f)).weights (x, y) ≠ 0 at hxy
  rw [StdSimplex.prod_apply] at hxy
  refine ⟨x, y, (mul_ne_zero_iff.mp hxy).1, (mul_ne_zero_iff.mp hxy).2, ?_⟩
  change M * dist (cond p f x) (cond q f y) + e * (-Real.log ((prod (p.map f) (q.map f)).weights (x, y))) ≤ _ at hsel
  rw [StdSimplex.prod_apply] at hsel
  change e * _ ≤ M * _
  nlinarith only [hsel, hh]

private lemma map_weight_avg {α β : Type*} (p : Dist α) (f : α → β) (y : β) :
    (p.map f).weights y = avg p (fun x => if f x = y then 1 else 0) := by
  rw [map_weight, avg_def]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

private lemma ext_avg {α : Type*} {p q : Dist α} (h : ∀ f : α → ℝ, avg p f = avg q f) : p = q := by
  apply StdSimplex.ext
  ext x
  have he := h (fun y => if y = x then 1 else 0)
  have hp : p.weights x = avg p (fun y => if y = x then 1 else 0) := by
    simpa only [StdSimplex.map_id, id_eq] using map_weight_avg p id x
  have hq : q.weights x = avg q (fun y => if y = x then 1 else 0) := by
    simpa only [StdSimplex.map_id, id_eq] using map_weight_avg q id x
  rw [hp, hq, he]

private lemma diff_conditioning {α G : Type*} [AddCommGroup G] (p q : Dist G) (f : G → α) :
    diff p q = bind (p.map f) (fun y => diff (cond p f y) q) := by
  apply ext_avg
  intro g
  rw [avg_bind]
  change avg ((prod p q).map (fun z => z.1 - z.2)) g = _
  rw [avg_map, avg_prod]
  calc
    _ = avg (p.map f) (fun y => avg (cond p f y) (fun x => avg q (fun z => g (x - z)))) :=
      (avg_conditioning p f _).symm
    _ = _ := by apply avg_congr; intro y hy; rw [diff, avg_map, avg_prod]

private lemma ent_diff_conditioning {α G : Type*} [AddCommGroup G] (p q : Dist G) (f : G → α) :
    avg (p.map f) (fun y => ent (diff (cond p f y) q)) ≤ ent (diff p q) := by
  rw [diff_conditioning p q f]
  exact ent_bind_ge _ _

private lemma avg_bool (p : Dist Bool) (f : Bool → ℝ) :
    avg p f = p.weights true * f true + p.weights false * f false := by
  have he : p.weights.sum (fun x a => a * f x) = ∑ x : Bool, p.weights x * f x := by
    exact Finsupp.sum_fintype _ _ (fun _ => zero_mul _)
  rw [avg, he]
  simp [add_comm]

private lemma bool_total (p : Dist Bool) : p.weights true + p.weights false = 1 := by
  have h := avg_const p 1
  rw [avg_bool] at h
  simpa only [mul_one] using h

private lemma avg_zero_of_nonneg {α : Type*} (p : Dist α) (f : α → ℝ)
    (hf : ∀ x, p.weights x ≠ 0 → 0 ≤ f x) (h : avg p f = 0)
    {x : α} (hx : p.weights x ≠ 0) : f x = 0 := by
  have hs := Finset.single_le_sum (s := p.weights.support) (f := fun y => p.weights y * f y)
    (fun y hy => mul_nonneg (p.weights_nonneg y) (hf y (Finsupp.mem_support_iff.mp hy)))
    (Finsupp.mem_support_iff.mpr hx)
  change p.weights x * f x ≤ avg p f at hs
  rw [h] at hs
  have hz := (mul_le_mul_iff_right₀ (weight_pos p hx)).mp (show p.weights x * f x ≤ p.weights x * 0 by simpa using hs)
  exact le_antisymm hz (hf x hx)

/-! ### Extracting a finite set from a distribution -/

private noncomputable def cost {G : Type*} [AddCommGroup G] (p q : Dist G) (x : G) : ℝ :=
  -avg q (fun y => Real.log ((diff p q).weights (x - y))) - ent q

private lemma cost_nonneg {G : Type*} [AddCommGroup G]
    (p q : Dist G) {x : G} (hx : p.weights x ≠ 0) : 0 ≤ cost p q x := by
  have hc := cross_entropy (q.map (fun y => x - y)) (diff p q) (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (map_support q (fun y => x - y)).mp hz
    exact map_weight_ne (prod p q) (fun z => z.1 - z.2) (by
      rw [StdSimplex.prod_apply]; exact mul_ne_zero hx hy))
  rw [ent_map_inj q _ (fun _ _ h => sub_right_injective h), avg_map] at hc
  unfold cost
  linarith only [hc]

private lemma avg_cost {G : Type*} [AddCommGroup G] (p q : Dist G) : avg p (cost p q) = ent (diff p q) - ent q := by
  unfold cost
  rw [avg_sub, avg_const]
  have he : avg p (fun x => -avg q (fun y => Real.log ((diff p q).weights (x - y)))) =
      -avg p (fun x => avg q (fun y => Real.log ((diff p q).weights (x - y)))) := by
    simpa only [neg_one_mul] using avg_mul p (-1)
      (fun x => avg q (fun y => Real.log ((diff p q).weights (x - y))))
  rw [he, ← avg_prod p q (fun z => Real.log ((diff p q).weights (z.1 - z.2))),
    ← avg_map (prod p q) (fun z => z.1 - z.2) (fun z => Real.log ((diff p q).weights z))]
  exact congrArg (fun a => a - ent q) (ent_eq (diff p q)).symm

private lemma entropy_cost_bound {G : Type*} [AddCommGroup G] (p q r : Dist G)
    (hr : ∀ x, r.weights x ≠ 0 → p.weights x ≠ 0) :
    ent (diff r q) ≤ ent q + avg r (cost p q) := by
  have hc := cross_entropy (diff r q) (diff p q) (by
    intro z hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := (map_support (prod r q) (fun z => z.1 - z.2)).mp hz
    rw [StdSimplex.prod_apply] at hxy
    exact map_weight_ne (prod p q) (fun z => z.1 - z.2) (by
      rw [StdSimplex.prod_apply]
      exact mul_ne_zero (hr x (mul_ne_zero_iff.mp hxy).1) (mul_ne_zero_iff.mp hxy).2))
  rw [diff, avg_map, avg_prod] at hc
  unfold cost
  rw [avg_sub, avg_const]
  have he : avg r (fun x => -avg q (fun y => Real.log ((diff p q).weights (x - y)))) =
      -avg r (fun x => avg q (fun y => Real.log ((diff p q).weights (x - y)))) := by
    simpa only [neg_one_mul] using avg_mul r (-1)
      (fun x => avg q (fun y => Real.log ((diff p q).weights (x - y))))
  rw [he]
  change ent (diff r q) ≤ _ at hc
  linarith only [hc]

private lemma extraction_mass {G : Type*} [AddCommGroup G] (p q : Dist G) (C : ℝ) (hC : 4 ≤ C) :
    ((p.map (fun x => decide (cost p q x ≤ C * dist p q))).weights true) ≥ 1 - 2 / C := by
  let f : G → Bool := fun x => decide (cost p q x ≤ C * dist p q)
  have hCp : 0 < C := by linarith only [hC]
  have hk := dist_nonneg p q
  have hav : avg p (cost p q) ≤ 2 * dist p q := by
    rw [avg_cost]
    have he := ent_diff_ge_left p q
    unfold dist
    linarith only [he]
  by_cases hz : dist p q = 0
  · have heq : avg p (cost p q) = 0 :=
      le_antisymm (by simpa [hz] using hav) (avg_nonneg p (fun x hx => cost_nonneg p q hx))
    have hh : p.map f = .single true := by
      have hm : p.map f = p.map (fun _ => true) := by
        apply map_congr
        intro x hx
        have hc := avg_zero_of_nonneg p (cost p q) (fun x hx => cost_nonneg p q hx) heq hx
        simp [f, hc, hz]
      rw [hm, StdSimplex.map_const]
    change (p.map f).weights true ≥ 1 - 2 / C
    rw [hh]
    simp only [StdSimplex.single, Finsupp.single_eq_same]
    have := div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hCp.le
    linarith
  · have hkpos : 0 < dist p q := lt_of_le_of_ne hk (Ne.symm hz)
    have hh := avg_mono p (f := fun x => if f x = false then C * dist p q else 0)
      (g := cost p q) (fun x hx => by
        by_cases hc : cost p q x ≤ C * dist p q
        · simp [f, hc, cost_nonneg p q hx]
        · simpa [f, hc] using (lt_of_not_ge hc).le)
    have he : avg p (fun x => if f x = false then C * dist p q else 0) =
        (p.map f).weights false * (C * dist p q) := by
      rw [map_weight_avg]
      have hm : (fun x => if f x = false then C * dist p q else 0) =
          (fun x => (C * dist p q) * (if f x = false then 1 else 0)) := by
        funext x; split_ifs <;> simp
      rw [hm, avg_mul, mul_comm]
      congr 1
      apply avg_congr
      intro x hx
      split_ifs <;> simp_all
    rw [he] at hh
    have hb := bool_total (p.map f)
    have ht : (p.map f).weights false * C ≤ 2 := by nlinarith only [hh, hav, hkpos]
    have hfrac : (p.map f).weights false ≤ 2 / C := (le_div_iff₀ hCp).mpr ht
    change (p.map f).weights true ≥ 1 - 2 / C
    linarith only [hfrac, hb]

private lemma ent_bool (p : Dist Bool) : ent p = Real.binEntropy (p.weights false) := by
  have ht := bool_total p
  have he : 1 - p.weights false = p.weights true := by linarith only [ht]
  rw [ent_eq, avg_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, he]
  simp only [Real.negMulLog_def]
  ring

private lemma extraction_entropy {G : Type*} [AddCommGroup G] (p q : Dist G) (C : ℝ) (hC : 4 ≤ C) :
    ent (p.map (fun x => decide (cost p q x ≤ C * dist p q))) ≤ Real.binEntropy (2 / C) := by
  let r := p.map (fun x => decide (cost p q x ≤ C * dist p q))
  have hm := extraction_mass p q C hC
  have ht := bool_total r
  have hCp : 0 < C := by linarith only [hC]
  have hfrac : 2 / C ≤ (2 : ℝ)⁻¹ := (div_le_iff₀ hCp).mpr (by linarith only [hC])
  have he : r.weights false ≤ 2 / C := by change _ ≤ (r.weights true) at hm; linarith only [hm, ht]
  rw [ent_bool]
  exact Real.binEntropy_strictMonoOn.monotoneOn
    ⟨r.weights_nonneg false, he.trans hfrac⟩ ⟨div_nonneg (by norm_num) hCp.le, hfrac⟩ he

private lemma extraction_size {G : Type*} [AddCommGroup G] (p q : Dist G) (C : ℝ) (hC : 4 ≤ C) (S : Finset G)
    (hS : ∀ x, x ∈ S ↔ p.weights x ≠ 0 ∧ cost p q x ≤ C * dist p q) :
    ent q - 4 * dist p q - 2 * Real.binEntropy (2 / C) ≤ Real.log S.card := by
  let f : G → Bool := fun x => decide (cost p q x ≤ C * dist p q)
  let m := (p.map f).weights true
  have hCp : 0 < C := by linarith only [hC]
  have hfrac : 2 / C ≤ (2 : ℝ)⁻¹ := (div_le_iff₀ hCp).mpr (by linarith only [hC])
  have hm : (1 : ℝ) / 2 ≤ m := by
    have ht := extraction_mass p q C hC
    change _ ≤ m at ht
    linarith only [ht, hfrac]
  have hmt : (p.map f).weights true ≠ 0 := by dsimp [m] at hm; linarith
  have hm0 : 0 ≤ m := le_trans (by norm_num) hm
  have hb := bool_total (p.map f)
  have hs : ent (cond p f true) ≤ Real.log S.card := by
    apply ent_le_log_card
    intro x hx
    obtain ⟨hp, hf⟩ := (cond_ne p f hmt x).mp hx
    exact (hS x).mpr ⟨hp, by simpa [f] using hf⟩
  have hc := ent_chain p f
  rw [avg_bool] at hc
  have hd := ent_diff_conditioning p q f
  rw [avg_bool] at hd
  have ht := ent_diff_ge_right (cond p f true) q
  have hf₁ := ent_diff_ge_left (cond p f false) q
  have hf₂ := ent_diff_ge_right (cond p f false) q
  have hpfalse := (p.map f).weights_nonneg false
  have hh : (p.map f).weights false * (ent q + ent (cond p f false)) ≤
      2 * (p.map f).weights false * ent (diff (cond p f false) q) := by
    nlinarith only [mul_le_mul_of_nonneg_left hf₁ hpfalse, mul_le_mul_of_nonneg_left hf₂ hpfalse]
  have hts := mul_le_mul_of_nonneg_left ht hm0
  have hu : ent (p.map f) ≤ Real.binEntropy (2 / C) := extraction_entropy p q C hC
  have hss := mul_le_mul_of_nonneg_left hs hm0
  have he : m * (ent q - Real.log S.card) ≤ 2 * dist p q + Real.binEntropy (2 / C) := by
    unfold dist
    dsimp [m] at hm0 hts hss ⊢
    have hbe := congrArg (fun a : ℝ => a * ent q) hb
    nlinarith only [hc, hd, hh, hts, hu, hss, hbe]
  have hk := dist_nonneg p q
  have hl : 0 ≤ Real.binEntropy (2 / C) := Real.binEntropy_nonneg
    (div_nonneg (by norm_num) hCp.le) (by linarith only [hfrac])
  by_cases hr : ent q ≤ Real.log S.card
  · linarith only [hr, hk, hl]
  · have hmul := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (le_of_not_ge hr))
    nlinarith only [he, hmul]

private lemma set_diff_entropy {G : Type*} [AddCommGroup G] (p q : Dist G) (C : ℝ) (S : Finset G) (hS : S.Nonempty)
    (h : ∀ r : Dist G, (∀ x, r.weights x ≠ 0 → x ∈ S) → ent (diff r q) ≤ ent q + C * dist p q) :
    Real.log (S - S).card ≤ ent q + 2 * C * dist p q := by
  have hn : (S - S).Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨0, by simpa using Finset.sub_mem_sub hx hx⟩
  have hw (z : G) (hz : z ∈ S - S) : ∃ t : G × G, t.1 ∈ S ∧ t.2 ∈ S ∧ t.1 - t.2 = z := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_sub.mp hz
    exact ⟨(x, y), hx, hy, hxy⟩
  let choosePair : G → G × G := fun z => if hz : z ∈ S - S then (hw z hz).choose else (0, 0)
  have hp z (hz : z ∈ S - S) : (choosePair z).1 ∈ S ∧ (choosePair z).2 ∈ S ∧
      (choosePair z).1 - (choosePair z).2 = z := by
    simpa only [choosePair, dite_eq_left hz] using (hw z hz).choose_spec
  let r := (uniform (S - S) hn).map choosePair
  have hr : r.map (fun z => z.1 - z.2) = uniform (S - S) hn := by
    rw [StdSimplex.map_map]
    exact (map_congr _ (fun z hz => (hp z ((uniform_ne _ _ z).mp hz)).2.2)).trans
      (StdSimplex.map_id _)
  have h₁ := h (r.map Prod.fst) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (map_support r Prod.fst).mp hx
    obtain ⟨z, hz, rfl⟩ := (map_support _ choosePair).mp ht
    exact (hp z ((uniform_ne _ _ z).mp hz)).1)
  have h₂ := h (r.map Prod.snd) (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (map_support r Prod.snd).mp hx
    obtain ⟨z, hz, rfl⟩ := (map_support _ choosePair).mp ht
    exact (hp z ((uniform_ne _ _ z).mp hz)).2.1)
  have ht := ent_triangle_coupling r q
  rw [hr, ent_uniform, diff_swap q (r.map Prod.snd)] at ht
  linarith only [ht, h₁, h₂]

private lemma extracted_set_param {G : Type*} [AddCommGroup G] (p q : Dist G) (C : ℝ) (hC : 4 ≤ C) :
    ∃ S : Finset G, ∃ hS : S.Nonempty,
      dist (uniform S hS) q ≤ (C + 2) * dist p q + Real.binEntropy (2 / C) ∧
      Real.log (S - S).card - Real.log S.card ≤ (2 * C + 4) * dist p q + 2 * Real.binEntropy (2 / C) := by
  let S := p.weights.support.filter (fun x => cost p q x ≤ C * dist p q)
  have hs x : x ∈ S ↔ p.weights x ≠ 0 ∧ cost p q x ≤ C * dist p q := by
    simp only [S, Finset.mem_filter, Finsupp.mem_support_iff]
  have hm := extraction_mass p q C hC
  have hn : S.Nonempty := by
    have hfrac : 2 / C ≤ (2 : ℝ)⁻¹ := (div_le_iff₀ (by linarith only [hC])).mpr (by linarith only [hC])
    have hh : ((p.map (fun x => decide (cost p q x ≤ C * dist p q))).weights true) ≠ 0 := by linarith only [hm, hfrac]
    obtain ⟨x, hx, hc⟩ := (map_support _ _).mp hh
    exact ⟨x, (hs x).mpr ⟨hx, by simpa using hc⟩⟩
  have hb (r : Dist G) (hr : ∀ x, r.weights x ≠ 0 → x ∈ S) : ent (diff r q) ≤ ent q + C * dist p q := by
    have hh := entropy_cost_bound p q r (fun x hx => ((hs x).mp (hr x hx)).1)
    have ha := avg_le r (fun x hx => ((hs x).mp (hr x hx)).2)
    linarith only [hh, ha]
  have hsize := extraction_size p q C hC S hs
  have hdiff := set_diff_entropy p q C S hn hb
  refine ⟨S, hn, ?_, by nlinarith only [hsize, hdiff]⟩
  have he := hb (uniform S hn) (fun x hx => (uniform_ne S hn x).mp hx)
  have hu : dist (uniform S hn) q = ent (diff (uniform S hn) q) - Real.log S.card / 2 - ent q / 2 := by
    rw [dist, ent_uniform]
  rw [hu]
  nlinarith only [he, hsize]

private lemma extracted_set {G : Type*} [AddCommGroup G] (p q : Dist G) :
    ∃ S : Finset G, ∃ hS : S.Nonempty,
      dist (uniform S hS) q ≤ 6 * dist p q + Real.log 2 ∧
      Real.log (S - S).card - Real.log S.card ≤ 12 * dist p q + 2 * Real.log 2 := by
  have he : (2 : ℝ) / 4 = 2⁻¹ := by norm_num
  have h := extracted_set_param p q 4 (le_refl 4)
  rw [he, Real.binEntropy_two_inv] at h
  norm_num only [show (4 : ℝ) + 2 = 6 by norm_num, show (2 : ℝ) * 4 + 4 = 12 by norm_num] at h
  exact h

private lemma cond_prod_left {α β γ : Type*} (p : Dist α) (q : Dist β) (f : α → γ) {y : γ}
    (hy : (p.map f).weights y ≠ 0) :
    cond (prod p q) (fun z => f z.1) y = prod (cond p f y) q := by
  have hm : (prod p q).map (fun z => f z.1) = p.map f := by
    calc
      _ = ((prod p q).map Prod.fst).map f := by rw [StdSimplex.map_map]
      _ = _ := by rw [prod_map_fst]
  apply StdSimplex.ext
  ext z
  rw [cond_weight _ _ (hm ▸ hy), hm, StdSimplex.prod_apply, StdSimplex.prod_apply, cond_weight p f hy]
  split_ifs <;> simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

private lemma quotient_entropy_le {G H : Type*} [AddCommGroup G] [AddCommGroup H] (p q : Dist G) (f : G →+ H)
    (hq : ∀ y, q.weights y ≠ 0 → f y = 0) : ent (p.map f) ≤ 2 * dist p q := by
  let r := prod p q
  have hm : r.map (fun z => f z.1) = p.map f := by
    rw [← prod_map_fst p q, StdSimplex.map_map]
  have he : ent (r.map (fun z => (f z.1, z.1 - z.2))) = ent (diff p q) := by
    exact ent_eq_factors r _ _ Prod.snd (fun z => (f z, z)) (fun _ _ => rfl) (fun z hz => by
      have hxy : p.weights z.1 * q.weights z.2 ≠ 0 := by
        change (prod p q).weights (z.1, z.2) ≠ 0 at hz
        rwa [StdSimplex.prod_apply] at hz
      have hy := (mul_ne_zero_iff.mp hxy).2
      simp [f.map_sub, hq z.2 hy])
  have hc := ent_map_chain r (fun z => f z.1) (fun z => z.1 - z.2)
  rw [he, hm] at hc
  have hb : ent q ≤ avg (p.map f) (fun y => ent ((cond r (fun z => f z.1) y).map (fun z => z.1 - z.2))) := by
    apply le_avg
    intro y hy
    rw [cond_prod_left p q f hy]
    exact ent_diff_ge_right _ _
  have hl := ent_diff_ge_left p q
  unfold dist
  linarith only [hc, hb, hl]

private noncomputable def subgroupSet {G : Type*} [AddCommGroup G] (L : AddSubgroup G) [Fintype L] : Finset G :=
  Finset.univ.image (fun x : L => (x : G))

private lemma mem_subgroupSet {G : Type*} [AddCommGroup G]
    (L : AddSubgroup G) [Fintype L] (x : G) : x ∈ subgroupSet L ↔ x ∈ L := by
  simp [subgroupSet]

private lemma subgroupSet_nonempty {G : Type*} [AddCommGroup G]
    (L : AddSubgroup G) [Fintype L] : (subgroupSet L).Nonempty := by
  exact ⟨0, (mem_subgroupSet L 0).mpr L.zero_mem⟩

private lemma card_subgroupSet {G : Type*} [AddCommGroup G]
    (L : AddSubgroup G) [Fintype L] : (subgroupSet L).card = Nat.card L := by
  simp [subgroupSet, Finset.card_image_of_injective _ Subtype.val_injective, Nat.card_eq_fintype_card]

private noncomputable def subgroupUniform {G : Type*} [AddCommGroup G] (L : AddSubgroup G) [Fintype L] : Dist G :=
  uniform (subgroupSet L) (subgroupSet_nonempty L)

private lemma subgroup_ent {G : Type*} [AddCommGroup G]
    (L : AddSubgroup G) [Fintype L] : ent (subgroupUniform L) = Real.log (Nat.card L) := by
  rw [subgroupUniform, ent_uniform, card_subgroupSet]

private lemma subgroup_coset_dist {G : Type*} [AddCommGroup G]
    (S : Finset G) (hS : S.Nonempty) (L : AddSubgroup G) [Fintype L]
    (a : G) (ha : ∀ s ∈ S, s - a ∈ L) :
    dist (uniform S hS) (subgroupUniform L) = (Real.log (Nat.card L) - Real.log S.card) / 2 := by
  have hu : ent (diff (uniform S hS) (subgroupUniform L)) ≤ Real.log (Nat.card L) := by
    let T := (subgroupSet L).image (fun x => a + x)
    have hc : T.card = Nat.card L := by
      rw [Finset.card_image_of_injective _ (add_right_injective a), card_subgroupSet]
    rw [← hc]
    apply ent_le_log_card
    intro z hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := (map_support _ _).mp hz
    rw [StdSimplex.prod_apply] at hxy
    have hx := (uniform_ne S hS x).mp (mul_ne_zero_iff.mp hxy).1
    have hy : y ∈ L := (mem_subgroupSet L y).mp
      ((uniform_ne _ _ y).mp (mul_ne_zero_iff.mp hxy).2)
    apply Finset.mem_image.mpr
    refine ⟨x - a - y, (mem_subgroupSet L _).mpr (L.sub_mem (ha x hx) hy), ?_⟩
    abel
  have hl := ent_diff_ge_right (uniform S hS) (subgroupUniform L)
  rw [subgroup_ent] at hl
  have he := le_antisymm hu hl
  rw [dist, he, ent_uniform, subgroup_ent]
  ring

private lemma entropy_atom {α : Type*} (p : Dist α) : ∃ x, Real.exp (-ent p) ≤ p.weights x := by
  obtain ⟨x, hx, he⟩ := exists_le_avg p (fun x => -Real.log (p.weights x))
  have hh : avg p (fun x => -Real.log (p.weights x)) = ent p := by
    simpa only [neg_one_mul, ent_eq] using avg_mul p (-1) (fun x => Real.log (p.weights x))
  rw [hh] at he
  refine ⟨x, ?_⟩
  rw [← Real.exp_log (weight_pos p hx)]
  exact Real.exp_le_exp.mpr (by linarith only [he])

private lemma cond_event_eq {α β γ : Type*} (p : Dist α) (f : α → β) (g : α → γ) (y : β) (z : γ)
    (h : ∀ x, f x = y ↔ g x = z) : cond p f y = cond p g z := by
  unfold cond
  have he : {x | f x = y} = {x | g x = z} := Set.ext h
  have hh : (∃ x, f x = y ∧ p.weights x ≠ 0) ↔ ∃ x, g x = z ∧ p.weights x ≠ 0 := by
    simp_rw [h]
  split_ifs with hf hg hg
  · congr 1
  · exact False.elim (hg (hh.mp hf))
  · exact False.elim (hf (hh.mpr hg))
  · rfl

private lemma ent_cond_constant {α β : Type*} (p : Dist α) (f : α → β) {y : β}
    (hy : (p.map f).weights y ≠ 0) (a : α)
    (h : ∀ x, p.weights x ≠ 0 → f x = y → x = a) : ent (cond p f y) = 0 := by
  have he : (cond p f y).map (fun _ => a) = cond p f y := by
    exact (map_congr _ (fun x hx => ((h x ((cond_ne p f hy x).mp hx).1
      ((cond_ne p f hy x).mp hx).2)).symm)).trans (StdSimplex.map_id _)
  rw [StdSimplex.map_const] at he
  rw [← he, ent_single]

private lemma map_ne_zero_mass {G : Type*} [AddCommGroup G] (p : Dist G) :
    (p.map (fun x => decide (x ≠ 0))).weights true = 1 - p.weights 0 := by
  have hf : (p.map (fun x => decide (x ≠ 0))).weights false = p.weights 0 := by
    rw [map_weight_avg]
    calc
      _ = avg p (fun x => if x = 0 then 1 else 0) := by
        apply avg_congr
        intro x hx
        by_cases hz : x = 0 <;> simp [hz]
      _ = p.weights 0 := by
        simpa only [id_eq, StdSimplex.map_id] using (map_weight_avg p id 0).symm
  have ht := bool_total (p.map (fun x => decide (x ≠ 0)))
  rw [hf] at ht
  linarith only [ht]

private lemma atom_entropy_split {G : Type*} [AddCommGroup G] (p : Dist G) :
    ent p = Real.binEntropy (1 - p.weights 0) +
      (1 - p.weights 0) * ent (cond p (fun x => decide (x ≠ 0)) true) := by
  let f : G → Bool := fun x => decide (x ≠ 0)
  have he := ent_chain p f
  rw [avg_bool, ent_bool] at he
  have ht : (p.map f).weights true = 1 - p.weights 0 := map_ne_zero_mass p
  have hf : (p.map f).weights false = p.weights 0 := by
    have hb := bool_total (p.map f)
    linarith only [ht, hb]
  have hc : (p.map f).weights false * ent (cond p f false) = 0 := by
    by_cases hz : (p.map f).weights false = 0
    · rw [hz, zero_mul]
    · rw [ent_cond_constant p f hz 0 (by intro x hx hfx; simpa [f] using hfx), mul_zero]
  rw [hc, add_zero, ht, hf] at he
  simpa only [Real.binEntropy_one_sub] using he

private lemma ent_map_two_fibres {G : Type*} [AddCommGroup G] (p : Dist (G × G))
    (hp : ∀ z, p.weights z ≠ 0 → z.1 = 0 ∨ z.2 = 0) :
    ent p ≤ ent (p.map (fun z => z.1 - z.2)) +
      avg p (fun z => if z.1 - z.2 ≠ 0 then Real.log 2 else 0) := by
  let f : G × G → G := fun z => z.1 - z.2
  have hc := ent_chain p f
  have hbound : avg (p.map f) (fun y => ent (cond p f y)) ≤
      avg (p.map f) (fun y => if y ≠ 0 then Real.log 2 else 0) := by
    apply avg_mono
    intro y hy
    by_cases hz : y = 0
    · subst y
      rw [ite_eq_right (not_not_intro rfl)]
      rw [ent_cond_constant p f hy (0, 0) (by
        intro z hz he
        rcases hp z hz with h₁|h₂
        · apply Prod.ext
          · exact h₁
          · dsimp [f] at he; rw [h₁, zero_sub] at he; exact neg_eq_zero.mp he
        · apply Prod.ext
          · dsimp [f] at he; simpa [h₂] using he
          · exact h₂)]
    · rw [ite_eq_left hz]
      have he := ent_le_log_card (cond p f y) ({(y, 0), (0, -y)} : Finset (G × G)) (by
        intro z hz
        obtain ⟨hsp, hf⟩ := (cond_ne p f hy z).mp hz
        rcases hp z hsp with h₁|h₂
        · have he : z = (0, -y) := by
            apply Prod.ext
            · exact h₁
            · dsimp [f] at hf; rw [h₁, zero_sub] at hf; simpa using congrArg Neg.neg hf
          simp [he]
        · have he : z = (y, 0) := by
            apply Prod.ext
            · dsimp [f] at hf; simpa [h₂] using hf
            · exact h₂
          simp [he])
      exact he.trans (Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr (by simp))
        (by exact_mod_cast Finset.card_insert_le (y, 0) {(0, -y)}))
  rw [avg_map p f (fun y => if y ≠ 0 then Real.log 2 else 0)] at hbound
  linarith only [hc, hbound]

private lemma atom_growth_raw {G : Type*} [AddCommGroup G] (p : Dist G) :
    (2 - (1 - p.weights 0)) * ent p + (1 - p.weights 0) * Real.binEntropy (1 - p.weights 0) -
      Real.binEntropy ((1 - p.weights 0) ^ 2) -
      2 * (1 - p.weights 0) * (p.weights 0) * Real.log 2 ≤ ent (diff p p) := by
  let f : G → Bool := fun x => decide (x ≠ 0)
  let r := prod p p
  let j : G × G → Bool := fun z => decide (z.1 ≠ 0 ∧ z.2 ≠ 0)
  let t := 1 - p.weights 0
  let b := p.map f
  have bt : b.weights true = t := map_ne_zero_mass p
  have bf : b.weights false = 1 - t := by
    have h := bool_total b
    linarith only [h, bt]
  have hj : r.map j = (prod b b).map (fun z => z.1 && z.2) := by
    rw [← prod_map, StdSimplex.map_map]
    congr 1
  have hjt : (r.map j).weights true = t ^ 2 := by
    rw [hj, map_weight_avg, avg_prod]
    rw [avg_bool]
    simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, avg_const, mul_zero, add_zero]
    rw [avg_bool, bt, bf]
    norm_num
    ring
  have hjf : (r.map j).weights false = 1 - t ^ 2 := by
    have h := bool_total (r.map j)
    linarith only [h, hjt]
  have hjent : ent (r.map j) = Real.binEntropy (t ^ 2) := by
    rw [ent_bool, hjf, Real.binEntropy_one_sub]
  let q := cond p f true
  have hct : (r.map j).weights true * ent (cond r j true) = t ^ 2 * (2 * ent q) := by
    by_cases ht : t = 0
    · rw [hjt, ht]; simp
    · have hc : cond r j true = prod q q := by
        rw [cond_event_eq r j (fun z => (f z.1, f z.2)) true (true, true) (by
          intro z; simp [j, f])]
        exact cond_prod p p f f (by change b.weights true ≠ 0; rwa [bt]) (by change b.weights true ≠ 0; rwa [bt])
      rw [hc, hjt, ent_prod]
      ring
  have hdt : t ^ 2 * ent q ≤ (r.map j).weights true * ent ((cond r j true).map (fun z => z.1 - z.2)) := by
    by_cases ht : t = 0
    · rw [hjt, ht]; simp
    · have hc : cond r j true = prod q q := by
        rw [cond_event_eq r j (fun z => (f z.1, f z.2)) true (true, true) (by intro z; simp [j, f])]
        exact cond_prod p p f f (by change b.weights true ≠ 0; rwa [bt]) (by change b.weights true ≠ 0; rwa [bt])
      rw [hc, hjt]
      exact mul_le_mul_of_nonneg_left (ent_diff_ge_left q q) (sq_nonneg t)
  have hf : (r.map j).weights false * ent (cond r j false) ≤
      (r.map j).weights false * ent ((cond r j false).map (fun z => z.1 - z.2)) +
        2 * t * (1 - t) * Real.log 2 := by
    by_cases hz : (r.map j).weights false = 0
    · rw [hz, zero_mul, zero_mul, zero_add]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (by dsimp [t]; exact sub_nonneg.mpr (p.weights_apply_le_one 0)))
        (by dsimp [t]; have := p.weights_nonneg 0; linarith)) (Real.log_nonneg (by norm_num))
    · have hs : ∀ z, (cond r j false).weights z ≠ 0 → z.1 = 0 ∨ z.2 = 0 := by
        intro z h
        have hh := (cond_ne r j hz z).mp h |>.2
        by_cases hx : z.1 = 0
        · exact Or.inl hx
        · exact Or.inr (by simpa [j, hx] using hh)
      have he := mul_le_mul_of_nonneg_left (ent_map_two_fibres (cond r j false) hs) ((r.map j).weights_nonneg false)
      rw [mul_add, avg_cond_mul] at he
      have hav : avg r (fun z => if j z = false then (if z.1 - z.2 ≠ 0 then Real.log 2 else 0) else 0) =
          2 * t * (1 - t) * Real.log 2 := by
        have hc : avg r (fun z => if j z = false then (if z.1 - z.2 ≠ 0 then Real.log 2 else 0) else 0) =
            avg (prod b b) (fun z => if z.1 = z.2 then 0 else Real.log 2) := by
          rw [← prod_map, avg_map]
          apply avg_congr
          intro z hz
          by_cases hx : z.1 = 0 <;> by_cases hy : z.2 = 0 <;> simp [j, f, hx, hy]
        rw [hc, avg_prod, avg_bool]
        simp only [avg_bool, bt, bf]
        norm_num
        ring
      have hav' : avg r (fun x => if j x = false then (if x.1 - x.2 ≠ 0 then Real.log 2 else 0) else 0) =
          2 * t * (1 - t) * Real.log 2 := by
        exact hav
      have hadd := add_le_add_right hav'.le ((r.map j).weights false * ent ((cond r j false).map (fun z => z.1 - z.2)))
      exact he.trans (by
        convert hadd using 1
        congr 1
        apply avg_congr
        intro x hx
        by_cases hjx : j x = false <;> by_cases hzx : x.1 - x.2 = 0 <;> simp [hjx, hzx])
  have hchain := ent_chain r j
  rw [ent_prod, hjent, avg_bool, hct] at hchain
  have hcond := conditioning_le r j (fun z => z.1 - z.2)
  rw [avg_bool] at hcond
  have hsplit := atom_entropy_split p
  change ent p = Real.binEntropy t + t * ent q at hsplit
  have heq := congrArg (fun x : ℝ => t * x) hsplit
  change _ ≤ ent (r.map (fun z => z.1 - z.2))
  have hp0 : p.weights 0 = 1 - t := by dsimp [t]; ring
  change (2 - t) * ent p + t * Real.binEntropy t - Real.binEntropy (t ^ 2) - 2 * t * (p.weights 0) * Real.log 2 ≤ _
  rw [hp0]
  nlinarith only [hchain, hcond, hsplit, heq, hdt, hf]

private lemma small_binary_growth (t : ℝ) (ht : 0 ≤ t) (hsmall : t ≤ Real.exp (-100)) :
    Real.binEntropy (t ^ 2) + 2 * t * (1 - t) * Real.log 2 ≤ (1 / 2 - t) * Real.binEntropy t := by
  have hexp : Real.exp (-100) ≤ 1 / 100 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 100)).mpr
    have he := Real.add_one_le_exp (100 : ℝ)
    linarith only [he]
  have htle : t ≤ 1 / 100 := hsmall.trans hexp
  have ht1 : t ≤ 1 := by linarith only [htle]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, htle]
  have hH := Real.binEntropy_nonneg ht ht1
  have hHlog : -t * Real.log t ≤ Real.binEntropy t := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h := Real.negMulLog_nonneg (sub_nonneg.mpr ht1) (by linarith only [ht])
    rw [Real.negMulLog_def] at *
    linarith only [h]
  have hHlow : 100 * t ≤ Real.binEntropy t := by
    by_cases hz : t = 0
    · simp [hz]
    · have htp := lt_of_le_of_ne ht (Ne.symm hz)
      have hl := Real.log_le_log htp hsmall
      rw [Real.log_exp] at hl
      nlinarith only [hHlog, mul_le_mul_of_nonneg_left hl ht]
  have hs : Real.binEntropy (t ^ 2) ≤ 2 * t * Real.binEntropy t + t ^ 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hb := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr ht2)
    have he : Real.negMulLog (t ^ 2) = 2 * t * Real.negMulLog t := by
      rw [pow_two, Real.negMulLog_mul]
      ring
    rw [he]
    have hc := mul_le_mul_of_nonneg_left hHlog (show 0 ≤ 2 * t by positivity)
    change 2 * t * Real.negMulLog t ≤ 2 * t * Real.binEntropy t at hc
    nlinarith only [hb, hc]
  have hl : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [h]
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm : 2 * t * (1 - t) * Real.log 2 ≤ 2 * t := by
    have h₁ := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 2 * t * (1 - t) from mul_nonneg (by positivity) (sub_nonneg.mpr ht1))
    nlinarith only [h₁, sq_nonneg t]
  have hhh : 3 * t * Real.binEntropy t ≤ 3 / 100 * Real.binEntropy t :=
    mul_le_mul_of_nonneg_right (by linarith only [htle]) hH
  have htt : t ^ 2 ≤ t / 100 := by nlinarith only [mul_le_mul_of_nonneg_left htle ht]
  nlinarith only [hs, hterm, hhh, htt, hHlow, hH]

private lemma atom_growth {G : Type*} [AddCommGroup G] (p : Dist G) (hp : 1 - Real.exp (-100) ≤ p.weights 0) :
    ent p ≤ 2 * dist p p := by
  let t := 1 - p.weights 0
  have ht : 0 ≤ t := sub_nonneg.mpr (p.weights_apply_le_one 0)
  have hsmall : t ≤ Real.exp (-100) := by dsimp [t]; linarith only [hp]
  have hg := small_binary_growth t ht hsmall
  have hraw := atom_growth_raw p
  have hH : Real.binEntropy t ≤ ent p := by
    have h := atom_entropy_split p
    have hpos := mul_nonneg ht (ent_nonneg (cond p (fun x => decide (x ≠ 0)) true))
    change ent p = Real.binEntropy t + t * _ at h
    linarith only [h, hpos]
  have htp : t ≤ 1 / 2 := by
    have he := Real.add_one_le_exp (100 : ℝ)
    have hb : Real.exp (-100) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      rw [inv_eq_one_div]
      apply (div_le_iff₀ (Real.exp_pos 100)).mpr
      linarith only [he]
    exact hsmall.trans hb
  have hmul := mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr htp)
  have hh := mul_nonneg ht (Real.binEntropy_nonneg ht (by linarith only [htp]))
  have hp0 : p.weights 0 = 1 - t := by dsimp [t]; ring
  change (2 - t) * ent p + t * Real.binEntropy t - Real.binEntropy (t ^ 2) -
    2 * t * (p.weights 0) * Real.log 2 ≤ _ at hraw
  rw [hp0] at hraw
  unfold dist
  nlinarith only [hraw, hg, hmul, hh]

private lemma dist_translate {G : Type*} [AddCommGroup G] (p q : Dist G) (a b : G) :
    dist (p.map (fun x => x - a)) (q.map (fun y => y - b)) = dist p q := by
  have hd : diff (p.map (fun x => x - a)) (q.map (fun y => y - b)) =
      (diff p q).map (fun z => z - (a - b)) := by
    rw [diff, ← prod_map, StdSimplex.map_map, diff, StdSimplex.map_map]
    congr 1
    funext z
    dsimp
    abel
  rw [dist, hd, ent_map_inj _ _ (sub_left_injective),
    ent_map_inj _ _ (sub_left_injective), ent_map_inj _ _ (sub_left_injective)]
  rfl

private lemma atom_growth_at {G : Type*} [AddCommGroup G]
    (p : Dist G) (a : G) (hp : 1 - Real.exp (-100) ≤ p.weights a) :
    ent p ≤ 2 * dist p p := by
  let q := p.map (fun x => x - a)
  have hq : q.weights 0 = p.weights a := by
    rw [show (0 : G) = a - a by simp]
    change (Finsupp.mapDomain (fun x => x - a) p.weights) (a - a) = _
    exact Finsupp.mapDomain_apply_of_injective (sub_left_injective) _ _
  have h := atom_growth q (by simpa only [hq] using hp)
  rw [ent_map_inj _ _ (sub_left_injective), dist_translate] at h
  exact h

private lemma small_entropy_growth {G : Type*} [AddCommGroup G] (p q : Dist G) (hp : ent p ≤ Real.exp (-100)) :
    ent p ≤ 4 * dist p q := by
  obtain ⟨a, ha⟩ := entropy_atom p
  have hb := Real.add_one_le_exp (-ent p)
  have h := atom_growth_at p a (by linarith only [hp, ha, hb])
  have ht := dist_triangle p q p
  rw [dist_symm q p] at ht
  linarith only [h, ht]

private lemma small_doubling_group {G : Type*} [AddCommGroup G] (S : Finset G)
    (hS : ((S + S).card : ℝ) < (3 / 2 : ℝ) * S.card) :
    ∃ L : AddSubgroup G, ∀ x, x ∈ L ↔ x ∈ S - S := by
  let T : Finset (Multiplicative G) := S.image Multiplicative.ofAdd
  have he : T * T = (S + S).image Multiplicative.ofAdd := by
    ext x
    simp only [T, Finset.mem_mul, Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩, Multiplicative.ofAdd b, ⟨b, hb, rfl⟩, rfl⟩
  have hT : ((T * T).card : ℚ) < (3 / 2 : ℚ) * T.card := by
    have hc : T.card = S.card := Finset.card_image_of_injective _ Multiplicative.ofAdd.injective
    have hc' : (T * T).card = (S + S).card := by
      rw [he, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
    rw [hc, hc']
    have h : ((S + S).card : ℝ) * 2 < 3 * S.card := by linarith only [hS]
    have hn : (S + S).card * 2 < 3 * S.card := by exact_mod_cast h
    have hq : ((S + S).card : ℚ) * 2 < 3 * S.card := by exact_mod_cast hn
    linarith only [hq]
  let L := (Finset.invMulSubgroup T hT).toAddSubgroup'
  refine ⟨L, ?_⟩
  intro x
  change Multiplicative.ofAdd x ∈ Finset.invMulSubgroup T hT ↔ _
  rw [← SetLike.mem_coe, Finset.invMulSubgroup_eq_mul_inv]
  simp only [Set.mem_mul, Finset.mem_coe, Finset.mem_inv, T, Finset.mem_image, Finset.mem_sub]
  constructor
  · rintro ⟨a, ⟨a, ha, rfl⟩, v, ⟨b, ⟨b, hb, rfl⟩, rfl⟩, h⟩
    refine ⟨a, ha, b, hb, ?_⟩
    have he := congrArg Multiplicative.toAdd h
    simpa only [toAdd_mul, toAdd_inv, toAdd_ofAdd, sub_eq_add_neg] using he
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨Multiplicative.ofAdd a, ⟨a, ha, rfl⟩, (Multiplicative.ofAdd b)⁻¹,
      ⟨Multiplicative.ofAdd b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
    exact (div_eq_mul_inv _ _).symm

private lemma weak_parameters (η : ℝ) (hη : 0 < η) :
    ∃ C ε : ℝ, 4 ≤ C ∧ 0 < ε ∧
      (2 * C + 4) * ε + 2 * Real.binEntropy (2 / C) < Real.log (3 / 2) ∧
      (2 * C + 5) * ε + 2 * Real.binEntropy (2 / C) ≤ η := by
  have hcont := Real.binEntropy_continuous.continuousAt (x := (0 : ℝ))
  have hlim : Filter.Tendsto (fun t : ℝ => Real.binEntropy t) (nhds 0) (nhds 0) := by
    simpa only [Real.binEntropy_zero] using hcont.tendsto
  let z := min (η / 16) (Real.log (3 / 2) / 16)
  have hz : 0 < z := lt_min (by positivity) (by
    apply div_pos
    · exact Real.log_pos (by norm_num)
    · norm_num)
  obtain ⟨δ, hδ, hbd⟩ := Metric.tendsto_nhds_nhds.mp hlim z hz
  let v := min (δ / 2) (1 / 4 : ℝ)
  have hv : 0 < v := lt_min (by positivity) (by norm_num)
  have hvδ : v < δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have hv1 : v ≤ 1 / 4 := min_le_right _ _
  let C := 2 / v
  have hC : 4 ≤ C := (le_div_iff₀ hv).mpr (by linarith only [hv1])
  have hCv : 2 / C = v := by dsimp [C]; field_simp
  have hh : Real.binEntropy (2 / C) < z := by
    rw [hCv]
    have h := hbd (show _root_.Dist.dist v 0 < δ by simpa [Real.dist_eq, abs_of_pos hv] using hvδ)
    have hnn := Real.binEntropy_nonneg hv.le (by linarith only [hv1])
    simpa [Real.dist_eq, abs_of_nonneg hnn] using h
  let ε := z / (4 * (C + 3))
  have hε : 0 < ε := div_pos hz (by linarith only [hC])
  have he : (4 * (C + 3)) * ε = z := by dsimp [ε]; field_simp
  have hzlog : z ≤ Real.log (3 / 2) / 16 := min_le_right _ _
  have hzη : z ≤ η / 16 := min_le_left _ _
  refine ⟨C, ε, hC, hε, ?_, ?_⟩ <;> nlinarith only [he, hh, hzlog, hzη, hε, hC]

private lemma weak_small_binary {G : Type*} [AddCommGroup G] [Fintype G] (hchar : ∀ x : G, -x = x) (η C ε : ℝ)
    (hC : 4 ≤ C)
    (hlog : (2 * C + 4) * ε + 2 * Real.binEntropy (2 / C) < Real.log (3 / 2))
    (hη : (2 * C + 5) * ε + 2 * Real.binEntropy (2 / C) ≤ η)
    (p q : Dist G) (hk : dist p q ≤ ε) :
      ∃ L : AddSubgroup G,
        dist p (subgroupUniform L) ≤ η ∧ dist q (subgroupUniform L) ≤ η := by
  obtain ⟨S, hS, hd, hss⟩ := extracted_set_param p q C hC
  have hK : (2 * C + 4) * dist p q + 2 * Real.binEntropy (2 / C) < Real.log (3 / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * C + 4 by linarith only [hC])
    linarith only [hlog, hmul]
  have hsum : S + S = S - S := by
    ext x
    rw [Finset.mem_add, Finset.mem_sub]
    simp only [sub_eq_add_neg, hchar]
  have hdouble : ((S + S).card : ℝ) < (3 / 2 : ℝ) * S.card := by
    have hsc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hsn : (S - S).Nonempty := ⟨0, by obtain ⟨a, ha⟩ := hS; simpa using Finset.sub_mem_sub ha ha⟩
    have hdc : (0 : ℝ) < (S - S).card := by exact_mod_cast hsn.card_pos
    have hl : Real.log ((S - S).card / S.card) < Real.log (3 / 2) := by
      rw [Real.log_div (ne_of_gt hdc) (ne_of_gt hsc)]
      exact hss.trans_lt hK
    rw [hsum]
    exact (div_lt_iff₀ hsc).mp ((Real.log_lt_log_iff (div_pos hdc hsc) (by norm_num)).mp hl)
  obtain ⟨L, hL⟩ := small_doubling_group S hdouble
  have hcard : Nat.card L = (S - S).card := by
    rw [← card_subgroupSet L]
    congr 1
    ext x
    rw [mem_subgroupSet, hL]
  obtain ⟨a, ha⟩ := hS.exists_mem
  have hlu := subgroup_coset_dist S hS L a (fun s hs => (hL _).mpr (Finset.sub_mem_sub hs ha))
  rw [hcard] at hlu
  have hq := dist_triangle q (uniform S hS) (subgroupUniform L)
  rw [dist_symm q (uniform S hS)] at hq
  have hp := dist_triangle p q (subgroupUniform L)
  have hm := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * C + 5 by linarith only [hC])
  have hkn := dist_nonneg p q
  refine ⟨L, ?_, ?_⟩ <;> nlinarith only [hq, hp, hlu, hss, hd, hη, hm, hkn]

/-! ### Coset covers and entropy on binary vector spaces -/

private lemma covering_distance {G : Type*} [AddCommGroup G] [Fintype G] (S T : Finset G) (hS : S.Nonempty)
    (L : AddSubgroup G) (hcard : Nat.card L ≤ S.card)
    (hcov : ∀ s ∈ S, ∃ t ∈ T, s - t ∈ L) :
    T.Nonempty ∧ dist (uniform S hS) (subgroupUniform L) ≤ Real.log T.card := by
  have hT : T.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht, _⟩ := hcov s hs
    exact ⟨t, ht⟩
  refine ⟨hT, ?_⟩
  have hent : ent (diff (uniform S hS) (subgroupUniform L)) ≤
      Real.log T.card + Real.log (Nat.card L) := by
    have he := ent_le_log_card (diff (uniform S hS) (subgroupUniform L)) (T + subgroupSet L) (by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := (map_support _ _).mp hz
      rw [StdSimplex.prod_apply] at hxy
      have hx := (uniform_ne S hS x).mp (mul_ne_zero_iff.mp hxy).1
      have hy := (mem_subgroupSet L y).mp ((uniform_ne _ _ y).mp (mul_ne_zero_iff.mp hxy).2)
      obtain ⟨t, ht, hxt⟩ := hcov x hx
      exact Finset.mem_add.mpr ⟨t, ht, x - t - y, (mem_subgroupSet L _).mpr (L.sub_mem hxt hy), by abel⟩)
    have hnon : (T + subgroupSet L).Nonempty := hT.add (subgroupSet_nonempty L)
    have hc := Finset.card_add_le (s := T) (t := subgroupSet L)
    have hl := Real.log_le_log (show (0 : ℝ) < (T + subgroupSet L).card by exact_mod_cast hnon.card_pos)
      (show ((T + subgroupSet L).card : ℝ) ≤ (T.card : ℝ) * (Nat.card L) by
        rw [← card_subgroupSet L]; exact_mod_cast hc)
    rw [Real.log_mul (by exact_mod_cast hT.card_ne_zero) (by exact_mod_cast (Nat.card_pos (α := L)).ne')] at hl
    exact he.trans hl
  have hl : Real.log (Nat.card L) ≤ Real.log S.card :=
    Real.log_le_log (by exact_mod_cast Nat.card_pos (α := L)) (by exact_mod_cast hcard)
  rw [dist, ent_uniform, subgroup_ent]
  linarith only [hent, hl]

private lemma binary_neg {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) : -x = x := by
  have h : (2 : ZMod 2) • x = 0 := by rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_smul]
  rw [show (2 : ZMod 2) = 1 + 1 by norm_num, add_smul, one_smul] at h
  exact neg_eq_iff_add_eq_zero.mpr h

private lemma binary_add_self {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) : x + x = 0 := by
  calc x + x = -x + x := by rw [binary_neg x]
       _ = 0 := neg_add_cancel x

private lemma binary_card {G : Type*} [AddCommGroup G] [Finite G] [Module (ZMod 2) G] :
    Nat.card G = 2 ^ Module.finrank (ZMod 2) G := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
  simp

private lemma binary_log_card {G : Type*} [AddCommGroup G] [Finite G] [Module (ZMod 2) G] :
    Real.log (Nat.card G) = (Module.finrank (ZMod 2) G : ℝ) * Real.log 2 := by
  rw [binary_card, Nat.cast_pow, Real.log_pow]
  norm_num

private lemma dist_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p q : Dist G) (e : G ≃+ H) : dist (p.map e) (q.map e) = dist p q := by
  have he : (diff p q).map e = diff (p.map e) (q.map e) := diff_map p q e.toAddMonoidHom
  rw [dist, ← he, ent_map_inj _ _ e.injective,
    ent_map_inj _ _ e.injective, ent_map_inj _ _ e.injective]
  rfl

/-- Unpack the `CovByVAdd` cover into an explicit finite set of translates. -/
private lemma admissible_unpack {c : ℝ} (hc : AdmissibleExponent c) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (S : Finset (Fin n → ZMod 2)) (K : ℝ),
      S.Nonempty → 2 ≤ K → ((S + S).card : ℝ) / S.card ≤ K →
      ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
        Nat.card H ≤ S.card ∧ (T.card : ℝ) ≤ Real.exp (M * (Real.log K) ^ c) ∧
        ∀ s ∈ S, ∃ t ∈ T, s - t ∈ H := by
  obtain ⟨M, hM, h⟩ := hc
  refine ⟨M, hM, fun n S K hS hK hd => ?_⟩
  obtain ⟨H, hH, F, hF, hcov⟩ := h n S K hS hK hd
  refine ⟨H, F, hH, hF, fun s hs => ?_⟩
  obtain ⟨t, ht, x, hx, hts⟩ := Set.mem_vadd.mp (hcov (Finset.mem_coe.mpr hs))
  refine ⟨t, ht, ?_⟩
  rw [← hts, vadd_eq_add, add_sub_cancel_left]
  exact hx

private lemma admissible_cover (c : ℝ) (hc : AdmissibleExponent c) :
    ∃ M : ℝ, 0 < M ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] [Module (ZMod 2) G]
      (S : Finset G) (K : ℝ), S.Nonempty → 2 ≤ K → ((S + S).card : ℝ) / S.card ≤ K →
      ∃ (L : AddSubgroup G) (T : Finset G), Nat.card L ≤ S.card ∧
        (T.card : ℝ) ≤ Real.exp (M * (Real.log K) ^ c) ∧ ∀ s ∈ S, ∃ t ∈ T, s - t ∈ L := by
  obtain ⟨M, hM, hcover⟩ := admissible_unpack hc
  refine ⟨M, hM, ?_⟩
  intro G _ _ _ S K hS hK hd
  let e := (Module.finBasis (ZMod 2) G).equivFun.toAddEquiv
  let R := S.image e
  have hcS : R.card = S.card := Finset.card_image_of_injective _ e.injective
  have hsum : (R + R).card = (S + S).card := by
    have he : (S + S).image e = S.image e + S.image e := Finset.image_add e
    rw [show R + R = (S + S).image e from he.symm, Finset.card_image_of_injective _ e.injective]
  obtain ⟨L, T, hL, hT, hcov⟩ := hcover _ R K (hS.image e) hK (by rwa [hsum, hcS])
  let N := L.toAddSubgroup.map e.symm.toAddMonoidHom
  have he : Nat.card N = Nat.card L := by
    exact Nat.card_congr (L.toAddSubgroup.equivMapOfInjective e.symm.toAddMonoidHom e.symm.injective).toEquiv.symm
  refine ⟨N, T.image e.symm, by rw [he, ← hcS]; exact hL, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ e.symm.injective]
  · intro s hs
    obtain ⟨t, ht, hst⟩ := hcov (e s) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    refine ⟨e.symm t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    exact AddSubgroup.mem_map.mpr ⟨e s - t, hst, by simp⟩

private lemma entropy_subgroup_raw (c M : ℝ)
    (hcover : ∀ (G : Type) [AddCommGroup G] [Fintype G] [Module (ZMod 2) G]
      (S : Finset G) (K : ℝ), S.Nonempty → 2 ≤ K → ((S + S).card : ℝ) / S.card ≤ K →
      ∃ (L : AddSubgroup G) (T : Finset G), Nat.card L ≤ S.card ∧
        (T.card : ℝ) ≤ Real.exp (M * (Real.log K) ^ c) ∧ ∀ s ∈ S, ∃ t ∈ T, s - t ∈ L)
    (G : Type) [AddCommGroup G] [Fintype G] [Module (ZMod 2) G] (p q : Dist G) :
    ∃ L : AddSubgroup G,
      dist p (subgroupUniform L) ≤ 7 * dist p q + Real.log 2 + M * (12 * dist p q + 2 * Real.log 2) ^ c ∧
      dist q (subgroupUniform L) ≤ 7 * dist p q + Real.log 2 + M * (12 * dist p q + 2 * Real.log 2) ^ c := by
  let k := dist p q
  have hkp : 0 ≤ k := dist_nonneg p q
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨S, hS, hd, hss⟩ := extracted_set p q
  let K := Real.exp (12 * k + 2 * Real.log 2)
  have hK : 2 ≤ K := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.mpr (by dsimp [k]; nlinarith only [hkp, hl])
  have hsum : S + S = S - S := by
    ext x
    rw [Finset.mem_add, Finset.mem_sub]
    simp only [sub_eq_add_neg, binary_neg]
  have hdouble : ((S + S).card : ℝ) / S.card ≤ K := by
    have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hnon : (S - S).Nonempty := ⟨0, by obtain ⟨a, ha⟩ := hS; simpa using Finset.sub_mem_sub ha ha⟩
    have hdpos : (0 : ℝ) < (S - S).card := by exact_mod_cast hnon.card_pos
    rw [hsum, ← Real.exp_log (div_pos hdpos hs)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hdpos.ne' hs.ne']
    exact hss
  obtain ⟨L, T, hL, hT, hcov⟩ := hcover G S K hS hK hdouble
  obtain ⟨hTn, hST⟩ := covering_distance S T hS L hL hcov
  have htlog : Real.log T.card ≤ M * (12 * k + 2 * Real.log 2) ^ c := by
    have ht := Real.log_le_log (by exact_mod_cast hTn.card_pos) hT
    rw [Real.log_exp, Real.log_exp] at ht
    exact ht
  have hq := dist_triangle q (uniform S hS) (subgroupUniform L)
  rw [dist_symm q (uniform S hS)] at hq
  have hp := dist_triangle p q (subgroupUniform L)
  refine ⟨L, ?_, ?_⟩ <;> linarith only [hST, htlog, hd, hq, hp, hkp]

private lemma large_distance_estimate (c M ε : ℝ) (hc : 1 ≤ c) (hM : 0 < M) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℝ, ε ≤ k →
      7 * k + Real.log 2 + M * (12 * k + 2 * Real.log 2) ^ c ≤ C * k * (1 + k ^ (c - 1)) := by
  let a := 12 + 2 * Real.log 2 / ε
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  let C := 8 + Real.log 2 / ε + M * a ^ c
  have hC : 1 ≤ C := by
    have h1 := div_pos hl hε
    have h2 := mul_pos hM (Real.rpow_pos_of_pos ha c)
    dsimp [C]
    linarith only [h1, h2]
  refine ⟨C, hC, ?_⟩
  intro k hk
  have hkp : 0 < k := hε.trans_le hk
  have hap : 12 * k + 2 * Real.log 2 ≤ a * k := by
    have hh := mul_le_mul_of_nonneg_left hk (div_nonneg (show 0 ≤ 2 * Real.log 2 by positivity) hε.le)
    have he : (2 * Real.log 2 / ε) * ε = 2 * Real.log 2 := div_mul_cancel₀ _ hε.ne'
    dsimp [a]
    nlinarith only [hh, he]
  have hpw := Real.rpow_le_rpow (show 0 ≤ 12 * k + 2 * Real.log 2 by positivity) hap (by linarith only [hc])
  rw [Real.mul_rpow ha.le hkp.le] at hpw
  have hkpow : k ^ c = k * k ^ (c - 1) := by
    calc
      k ^ c = k ^ (1 + (c - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hkp, Real.rpow_one]
  have hlog : Real.log 2 ≤ (Real.log 2 / ε) * k := by
    have h := mul_le_mul_of_nonneg_left hk (div_nonneg hl.le hε.le)
    rwa [div_mul_cancel₀ _ hε.ne'] at h
  have hpow0 := Real.rpow_nonneg hkp.le (c - 1)
  have haM := mul_nonneg hM.le (Real.rpow_nonneg ha.le c)
  have hCp : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  have hcoef : 0 ≤ 8 + Real.log 2 / ε := by positivity
  have hh₁ := mul_nonneg (mul_nonneg hcoef hkp.le) hpow0
  have hh₂ := mul_nonneg haM hkp.le
  have hpr := mul_le_mul_of_nonneg_left hpw hM.le
  rw [hkpow] at hpr
  change 7 * k + Real.log 2 + M * (12 * k + 2 * Real.log 2) ^ c ≤
    (8 + Real.log 2 / ε + M * a ^ c) * k * (1 + k ^ (c - 1))
  nlinarith only [hlog, hpr, hh₁, hh₂, hkp]

private lemma large_entropy_subgroup (c M ε : ℝ) (hc : 1 ≤ c) (hM : 0 < M) (hε : 0 < ε)
    (hcover : ∀ (G : Type) [AddCommGroup G] [Fintype G] [Module (ZMod 2) G]
      (S : Finset G) (K : ℝ), S.Nonempty → 2 ≤ K → ((S + S).card : ℝ) / S.card ≤ K →
      ∃ (L : AddSubgroup G) (T : Finset G), Nat.card L ≤ S.card ∧
        (T.card : ℝ) ≤ Real.exp (M * (Real.log K) ^ c) ∧ ∀ s ∈ S, ∃ t ∈ T, s - t ∈ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] [Module (ZMod 2) G]
      (p q : Dist G), ε ≤ dist p q →
      ∃ L : AddSubgroup G, dist p (subgroupUniform L) ≤ C * dist p q * (1 + (dist p q) ^ (c - 1)) ∧
        dist q (subgroupUniform L) ≤ C * dist p q * (1 + (dist p q) ^ (c - 1)) := by
  obtain ⟨C, hC, he⟩ := large_distance_estimate c M ε hc hM hε
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ p q hk
  obtain ⟨L, hp, hq⟩ := entropy_subgroup_raw c M hcover G p q
  exact ⟨L, hp.trans (he _ hk), hq.trans (he _ hk)⟩

private structure BinaryMap (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] where
  n : ℕ
  map : V →ₗ[ZMod 2] (Fin n → ZMod 2)
  surj : Function.Surjective map

private noncomputable def BinaryMap.identity (V : Type*) [AddCommGroup V] [Fintype V]
    [Module (ZMod 2) V] : BinaryMap V where
  n := Module.finrank (ZMod 2) V
  map := (Module.finBasis (ZMod 2) V).equivFun.toLinearMap
  surj := (Module.finBasis (ZMod 2) V).equivFun.surjective

private noncomputable def BinaryMap.quotient (V : Type*) [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    (L : Submodule (ZMod 2) V) : BinaryMap V where
  n := Module.finrank (ZMod 2) (V ⧸ L)
  map := (Module.finBasis (ZMod 2) (V ⧸ L)).equivFun.toLinearMap.comp L.mkQ
  surj := (Module.finBasis (ZMod 2) (V ⧸ L)).equivFun.surjective.comp L.mkQ_surjective

private noncomputable def BinaryMap.comp {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (f : BinaryMap V) (g : BinaryMap (Fin f.n → ZMod 2)) : BinaryMap V where
  n := g.n
  map := g.map.comp f.map
  surj := g.surj.comp f.surj

private lemma BinaryMap.quotient_ker {V : Type*} [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    (L : Submodule (ZMod 2) V) : (BinaryMap.quotient V L).map.ker = L := by
  ext x
  change (Module.finBasis (ZMod 2) (V ⧸ L)).equivFun (L.mkQ x) = 0 ↔ x ∈ L
  rw [LinearEquiv.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero L

private lemma BinaryMap.log_ker {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod 2) V]
    (f : BinaryMap V) :
    Real.log (Nat.card f.map.ker) = (Module.finrank (ZMod 2) V - f.n : ℝ) * Real.log 2 := by
  have hf : Module.finrank (ZMod 2) (Fin f.n → ZMod 2) = f.n := by simp
  have hdim := f.map.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr f.surj, finrank_top, hf] at hdim
  have he : (Module.finrank (ZMod 2) f.map.ker : ℝ) = Module.finrank (ZMod 2) V - f.n := by
    have hh : (f.n : ℝ) + Module.finrank (ZMod 2) f.map.ker = Module.finrank (ZMod 2) V := by exact_mod_cast hdim
    linarith only [hh]
  rw [binary_log_card, he]

private lemma BinaryMap.log_ker_comp {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod 2) V]
    (f : BinaryMap V) (g : BinaryMap (Fin f.n → ZMod 2)) :
    Real.log (Nat.card (f.comp g).map.ker) =
      Real.log (Nat.card f.map.ker) + Real.log (Nat.card g.map.ker) := by
  rw [BinaryMap.log_ker, BinaryMap.log_ker, BinaryMap.log_ker]
  simp only [BinaryMap.comp, Module.finrank_pi, Fintype.card_fin]
  ring

private lemma basis_cover_dimension (n : ℕ) (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (T : Finset (Fin n → ZMod 2))
    (hc : ∀ i : Fin n, ∃ t ∈ T, Pi.single i 1 - t ∈ L) :
    n ≤ Module.finrank (ZMod 2) L + T.card := by
  let W := Submodule.span (ZMod 2) (T : Set (Fin n → ZMod 2))
  have htop : (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ≤ L ⊔ W := by
    rw [← (Pi.basisFun (ZMod 2) (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    obtain ⟨t, ht, hit⟩ := hc i
    have h₁ : Pi.single i 1 - t ∈ L ⊔ W := (show L ≤ L ⊔ W from le_sup_left) hit
    have h₂ : t ∈ L ⊔ W := (show W ≤ L ⊔ W from le_sup_right) (Submodule.subset_span ht)
    have he := (L ⊔ W).add_mem h₁ h₂
    simpa using he
  have he : L ⊔ W = ⊤ := top_le_iff.mp htop
  have hd := Submodule.finrank_add_le_finrank_add_finrank L W
  rw [he, finrank_top] at hd
  have hcW : Module.finrank (ZMod 2) W ≤ T.card := finrank_span_finset_le_card T
  have hn : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  rw [hn] at hd
  exact hd.trans (Nat.add_le_add_left hcW _)

private lemma nat_le_half_exp (m : ℕ) (hm : 2 ≤ m) : m ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have he : 2 + (k + 1) - 1 = (2 + k - 1) + 1 := by omega
    rw [he, pow_succ]
    have hp : 1 ≤ 2 ^ (2 + k - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma basis_cover_bound (c M : ℝ)
    (hc : ∀ (n : ℕ) (S : Finset (Fin n → ZMod 2)) (K : ℝ), S.Nonempty → 2 ≤ K →
      ((S + S).card : ℝ) / S.card ≤ K →
      ∃ (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
        Nat.card L ≤ S.card ∧ (T.card : ℝ) ≤ Real.exp (M * (Real.log K) ^ c) ∧
        ∀ s ∈ S, ∃ t ∈ T, s - t ∈ L)
    (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℝ) - 1) * Real.log 2 ≤ M * ((m : ℝ) * Real.log 2) ^ c := by
  let n := 2 ^ m
  let S : Finset (Fin n → ZMod 2) := Finset.univ.image (fun i : Fin n => Pi.single i 1)
  have hn : 0 < n := pow_pos (by norm_num) m
  have hs : S.Nonempty := ⟨Pi.single ⟨0, hn⟩ 1, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  have hinj : Function.Injective (fun i : Fin n => Pi.single i (1 : ZMod 2)) := by
    intro i j hij
    by_contra h
    have he := congrFun hij i
    simp [h] at he
  have hsc : S.card = n := by rw [Finset.card_image_of_injective _ hinj]; simp
  have hn2 : 2 ≤ n := by
    exact (show (2 : ℕ) = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd : ((S + S).card : ℝ) / S.card ≤ n := by
    apply (div_le_iff₀ (by exact_mod_cast hs.card_pos)).mpr
    have h := Finset.card_add_le (s := S) (t := S)
    have hr : ((S + S).card : ℝ) ≤ (S.card : ℝ) * S.card := by exact_mod_cast h
    simpa only [hsc] using hr
  obtain ⟨L, T, hL, hT, hcov⟩ := hc n S n hs (by exact_mod_cast hn2) hd
  rw [hsc] at hL
  have hdim : Module.finrank (ZMod 2) L ≤ m := by
    rw [binary_card] at hL
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp hL
  have hcD := basis_cover_dimension n L T (fun i => hcov _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hml := nat_le_half_exp m hm
  have hpw : 2 ^ m = 2 ^ (m - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hTc : 2 ^ (m - 1) ≤ T.card := by change 2 ^ m ≤ _ at hcD; omega
  have hTn : T.Nonempty := Finset.card_pos.mp ((pow_pos (by norm_num) (m - 1)).trans_le hTc)
  have hlo := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ (m - 1) by positivity)
    (show (2 : ℝ) ^ (m - 1) ≤ T.card by exact_mod_cast hTc)
  rw [Real.log_pow] at hlo
  have ht := Real.log_le_log (by exact_mod_cast hTn.card_pos) hT
  rw [Real.log_exp] at ht
  have he : Real.log (n : ℝ) = (m : ℝ) * Real.log 2 := by
    dsimp [n]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [he] at ht
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hlo
  exact hlo.trans ht

private lemma admissible_ge_one (c : ℝ) (hc : AdmissibleExponent c) : 1 ≤ c := by
  by_contra hc1
  have he : 0 < 1 - c := sub_pos.mpr (lt_of_not_ge hc1)
  obtain ⟨M, hM, hcover⟩ := admissible_unpack hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (1 - c)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_gt_atTop
    (2 * M * (Real.log 2) ^ c / Real.log 2)))
  let m := max a 2
  have hm : 2 ≤ m := le_max_right _ _
  have hbig := ha m (le_max_left _ _)
  have hb := basis_cover_bound c M hcover m hm
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.mul_rpow hmp.le hl.le] at hb
  have hpow : (m : ℝ) ^ (1 - c) * (m : ℝ) ^ c = m := by
    rw [← Real.rpow_add hmp]
    simp
  have hmul := mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hmp c)
  rw [hpow] at hmul
  have hmul2 := mul_lt_mul_of_pos_right hmul hl
  have hcan : (2 * M * (Real.log 2) ^ c / Real.log 2) * (m : ℝ) ^ c * Real.log 2 =
      2 * M * ((m : ℝ) ^ c * (Real.log 2) ^ c) := by field_simp
  rw [hcan] at hmul2
  nlinarith only [hb, hmul2, mul_nonneg (sub_nonneg.mpr hmR) hl.le]

private lemma BinaryMap.quotient_entropy {V : Type*} [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    (p : Dist V) (L : AddSubgroup V) :
    ent (p.map (BinaryMap.quotient V (L.toZModSubmodule 2)).map) ≤ 2 * dist p (subgroupUniform L) := by
  apply quotient_entropy_le p (subgroupUniform L) (BinaryMap.quotient V (L.toZModSubmodule 2)).map.toAddMonoidHom
  intro y hy
  have hm := (mem_subgroupSet L y).mp ((uniform_ne _ _ y).mp hy)
  change y ∈ (BinaryMap.quotient V (L.toZModSubmodule 2)).map.ker
  rw [BinaryMap.quotient_ker]
  exact hm

private lemma BinaryMap.quotient_log_card {V : Type*} [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    (L : AddSubgroup V) :
    Real.log (Nat.card (BinaryMap.quotient V (L.toZModSubmodule 2)).map.ker) = Real.log (Nat.card L) := by
  rw [BinaryMap.quotient_ker]
  rfl

private lemma small_binary_step (η C ε : ℝ) (hC : 4 ≤ C)
    (hlog : (2 * C + 4) * ε + 2 * Real.binEntropy (2 / C) < Real.log (3 / 2))
    (hη : (2 * C + 5) * ε + 2 * Real.binEntropy (2 / C) ≤ η)
    (hηsmall : 2 * η ≤ Real.exp (-100)) (V : Type) [AddCommGroup V] [Finite V] [Module (ZMod 2) V]
    (p q : Dist V) (hk : dist p q ≤ ε)
    (hM : 8 * η ≤ ent p + ent q) :
    ∃ f : BinaryMap V, Real.log (Nat.card f.map.ker) ≤ ent p + ent q ∧
      ent (p.map f.map) + ent (q.map f.map) ≤ (ent p + ent q) / 2 ∧
      ent (p.map f.map) + ent (q.map f.map) ≤ 8 * dist (p.map f.map) (q.map f.map) := by
  let := Fintype.ofFinite V
  obtain ⟨L, hp, hq⟩ := weak_small_binary binary_neg η C ε hC hlog hη p q hk
  let f := BinaryMap.quotient V (L.toZModSubmodule 2)
  have hpe := BinaryMap.quotient_entropy p L
  have hqe := BinaryMap.quotient_entropy q L
  have hpL := ent_sub_le_dist (subgroupUniform L) p
  have hqL := ent_sub_le_dist (subgroupUniform L) q
  rw [subgroup_ent, dist_symm] at hpL hqL
  have hpn := ent_nonneg p
  have hqn := ent_nonneg q
  have hps : ent (p.map f.map) ≤ Real.exp (-100) := by linarith only [hpe, hp, hηsmall]
  have hqs : ent (q.map f.map) ≤ Real.exp (-100) := by linarith only [hqe, hq, hηsmall]
  have hpg := small_entropy_growth (p.map f.map) (q.map f.map) hps
  have hqg := small_entropy_growth (q.map f.map) (p.map f.map) hqs
  rw [dist_symm (q.map f.map) (p.map f.map)] at hqg
  refine ⟨f, ?_, ?_, by linarith only [hpg, hqg]⟩
  · rw [BinaryMap.quotient_log_card]
    linarith only [hpL, hqL, hp, hq, hM, hpn, hqn]
  · linarith only [hpe, hqe, hp, hq, hM]

private lemma large_binary_step (c C : ℝ) (V : Type) [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    (p q : Dist V) (L : AddSubgroup V)
    (hp : dist p (subgroupUniform L) ≤ C * dist p q * (1 + (dist p q) ^ (c - 1)))
    (hq : dist q (subgroupUniform L) ≤ C * dist p q * (1 + (dist p q) ^ (c - 1)))
    (hM : 8 * C * dist p q * (1 + (dist p q) ^ (c - 1)) ≤ ent p + ent q) :
    ∃ f : BinaryMap V, Real.log (Nat.card f.map.ker) ≤ ent p + ent q ∧
      ent (p.map f.map) + ent (q.map f.map) ≤ (ent p + ent q) / 2 := by
  let f := BinaryMap.quotient V (L.toZModSubmodule 2)
  have hpe := BinaryMap.quotient_entropy p L
  have hqe := BinaryMap.quotient_entropy q L
  have hpL := ent_sub_le_dist (subgroupUniform L) p
  have hqL := ent_sub_le_dist (subgroupUniform L) q
  rw [subgroup_ent, dist_symm] at hpL hqL
  have hpn := ent_nonneg p
  have hqn := ent_nonneg q
  refine ⟨f, ?_, ?_⟩
  · rw [BinaryMap.quotient_log_card]
    nlinarith only [hpL, hqL, hp, hq, hM, hpn, hqn]
  · nlinarith only [hpe, hqe, hp, hq, hM]

private lemma entropy_reduction_parameters (c : ℝ) (hc : AdmissibleExponent c) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ (V : Type) [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
      (p q : Dist V), C * dist p q * (1 + (dist p q) ^ (c - 1)) < ent p + ent q →
      ∃ f : BinaryMap V, Real.log (Nat.card f.map.ker) ≤ ent p + ent q ∧
        ent (p.map f.map) + ent (q.map f.map) ≤ (ent p + ent q) / 2 ∧
        (f.n < Module.finrank (ZMod 2) V ∨
         ent (p.map f.map) + ent (q.map f.map) ≤
           C * dist (p.map f.map) (q.map f.map) * (1 + (dist (p.map f.map) (q.map f.map)) ^ (c - 1))) := by
  let η := Real.exp (-100) / 8
  have hη : 0 < η := div_pos (Real.exp_pos _) (by norm_num)
  obtain ⟨C₀, ε, hC₀, hε, hlog, hηbd⟩ := weak_parameters η hη
  obtain ⟨M, hM, hcover⟩ := admissible_cover c hc
  have hc1 := admissible_ge_one c hc
  obtain ⟨C₁, hC₁, hlarge⟩ := large_entropy_subgroup c M ε hc1 hM hε hcover
  let C := max (8 * C₁) (16 : ℝ)
  have hC : 8 ≤ C := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ p q hbig
  have hk := dist_nonneg p q
  have hpow := Real.rpow_nonneg hk (c - 1)
  by_cases hsmall : dist p q ≤ ε
  · by_cases hMsmall : ent p + ent q ≤ 8 * η
    · have hp : ent p ≤ Real.exp (-100) := by
        have hq := ent_nonneg q
        dsimp [η] at hMsmall
        linarith only [hMsmall, hq]
      have hq : ent q ≤ Real.exp (-100) := by
        have hp := ent_nonneg p
        dsimp [η] at hMsmall
        linarith only [hMsmall, hp]
      have hpg := small_entropy_growth p q hp
      have hqg := small_entropy_growth q p hq
      rw [dist_symm q p] at hqg
      have he : ent p + ent q ≤ C * dist p q * (1 + (dist p q) ^ (c - 1)) := by
        have h1 := mul_le_mul_of_nonneg_right hC hk
        have h2 := mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hk) hpow
        nlinarith only [hpg, hqg, h1, h2]
      exact False.elim (not_le_of_gt hbig he)
    · obtain ⟨f, hf, hhalf, hstop⟩ := small_binary_step η C₀ ε hC₀ hlog hηbd
        (by dsimp [η]; have := (Real.exp_pos (-100)); linarith) V p q hsmall (le_of_not_ge hMsmall)
      refine ⟨f, hf, hhalf, Or.inr ?_⟩
      have hd := dist_nonneg (p.map f.map) (q.map f.map)
      have hpr := Real.rpow_nonneg hd (c - 1)
      have h1 := mul_le_mul_of_nonneg_right hC hd
      have h2 := mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hd) hpr
      nlinarith only [hstop, h1, h2]
  · obtain ⟨L, hp, hq⟩ := hlarge V p q (le_of_not_ge hsmall)
    have hCle : 8 * C₁ ≤ C := le_max_left _ _
    have hmb : 8 * C₁ * dist p q * (1 + (dist p q) ^ (c - 1)) ≤ ent p + ent q := by
      have h := mul_le_mul_of_nonneg_right hCle
        (show 0 ≤ dist p q * (1 + (dist p q) ^ (c - 1)) from mul_nonneg hk (by linarith only [hpow]))
      nlinarith only [h, hbig]
    obtain ⟨f, hf, hhalf⟩ := large_binary_step c C₁ V p q L hp hq hmb
    have hMpos : 0 < ent p + ent q :=
      (mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hk) (by linarith only [hpow])).trans_lt hbig
    have hdim : f.n < Module.finrank (ZMod 2) V := by
      by_contra! hn
      have he := f.map.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr f.surj, finrank_top] at he
      have hr : Module.finrank (ZMod 2) (Fin f.n → ZMod 2) = f.n := by simp
      rw [hr] at he
      have hz : Module.finrank (ZMod 2) f.map.ker = 0 := by omega
      have hker : f.map.ker = ⊥ := Submodule.finrank_eq_zero.mp hz
      have hinj := LinearMap.ker_eq_bot.mp hker
      rw [ent_map_inj p _ hinj, ent_map_inj q _ hinj] at hhalf
      linarith only [hhalf, hMpos]
    exact ⟨f, hf, hhalf, Or.inl hdim⟩

private lemma BinaryMap.identity_ent {V : Type*} [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    (p : Dist V) : ent (p.map (BinaryMap.identity V).map) = ent p := by
  exact ent_map_inj p _ (Module.finBasis (ZMod 2) V).equivFun.injective

private lemma BinaryMap.identity_dist {V : Type*} [AddCommGroup V] [Fintype V] [Module (ZMod 2) V]
    (p q : Dist V) : dist (p.map (BinaryMap.identity V).map) (q.map (BinaryMap.identity V).map) = dist p q := by
  exact dist_equiv p q (Module.finBasis (ZMod 2) V).equivFun.toAddEquiv

private lemma BinaryMap.identity_log {V : Type*} [AddCommGroup V] [Fintype V] [Module (ZMod 2) V] :
    Real.log (Nat.card (BinaryMap.identity V).map.ker) = 0 := by
  rw [BinaryMap.log_ker]
  simp [BinaryMap.identity]

private lemma entropy_iteration (c C : ℝ)
    (hstep : ∀ (V : Type) [AddCommGroup V] [Fintype V] [Module (ZMod 2) V] (p q : Dist V),
      C * dist p q * (1 + (dist p q) ^ (c - 1)) < ent p + ent q →
      ∃ f : BinaryMap V, Real.log (Nat.card f.map.ker) ≤ ent p + ent q ∧
        ent (p.map f.map) + ent (q.map f.map) ≤ (ent p + ent q) / 2 ∧
        (f.n < Module.finrank (ZMod 2) V ∨
         ent (p.map f.map) + ent (q.map f.map) ≤
           C * dist (p.map f.map) (q.map f.map) * (1 + (dist (p.map f.map) (q.map f.map)) ^ (c - 1))))
    (n : ℕ) (p q : Dist (Fin n → ZMod 2)) :
    ∃ f : BinaryMap (Fin n → ZMod 2), Real.log (Nat.card f.map.ker) ≤ 2 * (ent p + ent q) ∧
      ent (p.map f.map) + ent (q.map f.map) ≤
           C * dist (p.map f.map) (q.map f.map) * (1 + (dist (p.map f.map) (q.map f.map)) ^ (c - 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hstop : ent p + ent q ≤ C * dist p q * (1 + (dist p q) ^ (c - 1))
    · refine ⟨BinaryMap.identity _, ?_, ?_⟩
      · rw [BinaryMap.identity_log]
        exact mul_nonneg (by norm_num) (add_nonneg (ent_nonneg _) (ent_nonneg _))
      · rwa [BinaryMap.identity_ent, BinaryMap.identity_ent, BinaryMap.identity_dist]
    · obtain ⟨f, hf, hhalf, hnext⟩ := hstep _ p q (lt_of_not_ge hstop)
      rcases hnext with hn|hend
      · have hn' : f.n < n := by simpa using hn
        obtain ⟨g, hg, hend⟩ := ih f.n hn' (p.map f.map) (q.map f.map)
        refine ⟨f.comp g, ?_, ?_⟩
        · rw [BinaryMap.log_ker_comp]
          linarith only [hf, hhalf, hg]
        · have hp : p.map (f.comp g).map = (p.map f.map).map g.map := by rw [StdSimplex.map_map]; rfl
          have hq : q.map (f.comp g).map = (q.map f.map).map g.map := by rw [StdSimplex.map_map]; rfl
          rwa [hp, hq]
      · refine ⟨f, ?_, hend⟩
        have hp := ent_nonneg p
        have hq := ent_nonneg q
        linarith only [hf, hp, hq]

private lemma entropy_quotient (c : ℝ) (hc : AdmissibleExponent c) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ (n : ℕ) (p q : Dist (Fin n → ZMod 2)),
    ∃ f : BinaryMap (Fin n → ZMod 2), Real.log (Nat.card f.map.ker) ≤ 2 * (ent p + ent q) ∧
      ent (p.map f.map) + ent (q.map f.map) ≤
           C * dist (p.map f.map) (q.map f.map) * (1 + (dist (p.map f.map) (q.map f.map)) ^ (c - 1)) := by
  obtain ⟨C, hC, hstep⟩ := entropy_reduction_parameters c hc
  exact ⟨C, hC, entropy_iteration c C hstep⟩

private lemma entropy_interpolation (c C k d M : ℝ) (hc : 1 ≤ c) (hC : 1 ≤ C) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hb : M ≤ C * d * (1 + d ^ (c - 1))) (ht : M ≤ 20 * k) :
    M ≤ (2 * C + 20) * (1 + k ^ (1 - 1 / c)) * d := by
  have hcp : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hγ : 0 < 1 / c := div_pos (by norm_num) hcp
  have hγ1 : 1 / c ≤ 1 := (div_le_iff₀ hcp).mpr (by simpa using hc)
  have hr : 0 ≤ 1 - 1 / c := sub_nonneg.mpr hγ1
  have hC0 : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  have hkr := Real.rpow_nonneg hk (1 - 1 / c)
  by_cases hd1 : d ≤ 1
  · have hp : d ^ (c - 1) ≤ 1 := Real.rpow_le_one hd hd1 (sub_nonneg.mpr hc)
    have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hC0 hd)
    have he := mul_nonneg (mul_nonneg (show 0 ≤ 2 * C + 20 by linarith) hkr) hd
    nlinarith only [hb, h, he, hd]
  · have hdp : 0 < d := lt_trans (by norm_num) (lt_of_not_ge hd1)
    have hp : 1 ≤ d ^ (c - 1) := Real.one_le_rpow (le_of_not_ge hd1) (sub_nonneg.mpr hc)
    have hdcp : d ^ c = d * d ^ (c - 1) := by
      calc
        d ^ c = d ^ (1 + (c - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hdp, Real.rpow_one]
    have hbd : M ≤ 2 * C * d ^ c := by
      have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hC0 hd)
      rw [hdcp]
      nlinarith only [hb, h]
    have hpowk : k ^ ((1 / c) + (1 - 1 / c)) = k := by simp
    by_cases hsmall : d ≤ k ^ (1 / c)
    · have he : d ^ (c - 1) ≤ k ^ (1 - 1 / c) := by
        have h := Real.rpow_le_rpow hd hsmall (sub_nonneg.mpr hc)
        rw [← Real.rpow_mul hk] at h
        have hcE : (1 / c) * (c - 1) = 1 - 1 / c := by field_simp
        rwa [hcE] at h
      have h := mul_le_mul_of_nonneg_left he (mul_nonneg (show 0 ≤ 2 * C by positivity) hd)
      rw [hdcp] at hbd
      have he' := mul_nonneg (show 0 ≤ 20 * k ^ (1 - 1 / c) by positivity) hd
      have he'' := mul_nonneg (show 0 ≤ 2 * C + 20 by positivity) hd
      nlinarith only [hbd, h, he', he'']
    · have hlarge : k ≤ k ^ (1 - 1 / c) * d := by
        by_cases hk0 : k = 0
        · rw [hk0]; positivity
        · have hkp := lt_of_le_of_ne hk (Ne.symm hk0)
          have h := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hkr
          rw [← Real.rpow_add hkp] at h
          simpa using h
      have he := mul_nonneg (mul_nonneg (show 0 ≤ 2 * C by positivity) hkr) hd
      have he' := mul_nonneg (show 0 ≤ 2 * C + 20 by positivity) hd
      nlinarith only [ht, hlarge, he, he']

private lemma fibre_selection_bound {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p q : Dist G) (f : G →+ H) (B : ℝ)
    (hM : 0 < ent (p.map f) + ent (q.map f))
    (hb : ent (p.map f) + ent (q.map f) ≤ B * dist (p.map f) (q.map f)) :
    ∃ x y, (p.map f).weights x ≠ 0 ∧ (q.map f).weights y ≠ 0 ∧
      dist (cond p f x) (cond q f y) ≤ dist p q ∧
      -Real.log ((p.map f).weights x * (q.map f).weights y) ≤
        B * (dist p q - dist (cond p f x) (cond q f y)) := by
  have hd : 0 < dist (p.map f) (q.map f) := by
    have hn := dist_nonneg (p.map f) (q.map f)
    by_contra! h
    have hz := le_antisymm h hn
    rw [hz, mul_zero] at hb
    linarith only [hM, hb]
  obtain ⟨x, y, hx, hy, hs⟩ := fibre_selection p q f
  have hl : 0 ≤ -Real.log ((p.map f).weights x * (q.map f).weights y) := by
    apply neg_nonneg.mpr
    exact Real.log_nonpos (mul_nonneg ((p.map f).weights_nonneg x) ((q.map f).weights_nonneg y))
      (by nlinarith [((p.map f).weights_apply_le_one x),
        ((q.map f).weights_nonneg y), ((q.map f).weights_apply_le_one y)])
  have hk : 0 ≤ dist p q - dist (cond p f x) (cond q f y) := by
    have h := mul_nonneg hd.le hl
    have ht : 0 ≤ (ent (p.map f) + ent (q.map f)) * (dist p q - dist (cond p f x) (cond q f y)) := h.trans hs
    exact (mul_nonneg_iff_of_pos_left hM).mp ht
  have hm := mul_le_mul_of_nonneg_right hb hk
  have he : -Real.log ((p.map f).weights x * (q.map f).weights y) ≤
      B * (dist p q - dist (cond p f x) (cond q f y)) := by
    apply (mul_le_mul_iff_right₀ hd).mp
    nlinarith only [hs, hm]
  exact ⟨x, y, hx, hy, sub_nonneg.mp hk, he⟩

/-! ### Lattice normalization and reduction modulo two -/

private noncomputable def latticeReal (D : ℕ) : (Fin D → ℤ) →+ (Fin D → ℝ) where
  toFun x := fun i => (x i : ℝ)
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp

private noncomputable def latticeSpan {D : ℕ} (A : Finset (Fin D → ℤ)) : Submodule ℝ (Fin D → ℝ) :=
  Submodule.span ℝ ((fun x => latticeReal D x) '' (↑(A - A) : Set (Fin D → ℤ)))

private lemma affineDimension_eq {D : ℕ} (A : Finset (Fin D → ℤ)) :
    affineDimension A = Module.finrank ℝ (latticeSpan A) := by
  rw [affineDimension_eq_span]
  unfold latticeSpan
  apply congrArg (fun s : Set (Fin D → ℝ) => Module.finrank ℝ (Submodule.span ℝ s))
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sub]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ext i; simp [latticeReal]⟩
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, by ext i; simp [latticeReal]⟩

private lemma affineDimension_le {D : ℕ} (A : Finset (Fin D → ℤ)) : affineDimension A ≤ D := by
  rw [affineDimension_eq]
  have h := Submodule.finrank_le (latticeSpan A)
  simpa using h

private noncomputable def extendLattice {n D : ℕ} (f : (Fin n → ℤ) →+ (Fin D → ℤ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun x := fun j => ∑ i, x i * (f (Pi.single i 1) j : ℝ)
  map_add' := by
    intro x y
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext j
    simp [mul_assoc, Finset.mul_sum]

private lemma extendLattice_apply {n D : ℕ} (f : (Fin n → ℤ) →+ (Fin D → ℤ)) (x : Fin n → ℤ) :
    extendLattice f (latticeReal n x) = latticeReal D (f x) := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℤ)) := by
    ext j
    simp [Pi.single_apply]
  have he := congrArg f hx
  rw [map_sum] at he
  simp only [map_zsmul] at he
  ext j
  have hj := congrFun he j
  simp only [Finset.sum_apply, zsmul_eq_mul] at hj
  change ∑ i, (x i : ℝ) * (f (Pi.single i 1) j : ℝ) = (f x j : ℝ)
  rw [hj]
  simp

private lemma affineDimension_image_le {n D : ℕ} (A : Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) →+ (Fin D → ℤ)) (a : Fin D → ℤ) :
    affineDimension (A.image (fun x => a + f x)) ≤ affineDimension A := by
  rw [affineDimension_eq, affineDimension_eq]
  have hle : latticeSpan (A.image (fun x => a + f x)) ≤ (latticeSpan A).map (extendLattice f) := by
    apply Submodule.span_le.mpr
    rintro v ⟨z, hz, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hy
    refine Submodule.mem_map.mpr ⟨latticeReal n (x - y), Submodule.subset_span ?_, ?_⟩
    · exact ⟨x - y, Finset.sub_mem_sub hxA hyA, rfl⟩
    · rw [extendLattice_apply, map_sub]
      congr 1
      abel
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

private lemma uniform_image_inj {α β : Type*}
    (S : Finset α) (hS : S.Nonempty) (f : α → β) (hf : Function.Injective f) :
    (uniform S hS).map f = uniform (S.image f) (hS.image f) := by
  apply StdSimplex.ext
  ext y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hf,
      uniform_weight, uniform_weight, Finset.card_image_of_injective _ hf]
    simp only [Finset.mem_image, hf.eq_iff, exists_eq_right]
  · rw [map_weight, uniform_weight, ite_eq_right
      (by simpa only [Finset.mem_image, not_exists, not_and] using fun x hx => hy ∘ Exists.intro x)]
    apply Finset.sum_eq_zero
    intro x hx
    exact ite_eq_right (fun h => hy ⟨x, h⟩)

private lemma dist_map_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p q : Dist G) (f : G →+ H) (hf : Function.Injective f) :
    dist (p.map f) (q.map f) = dist p q := by
  rw [dist, ← diff_map, ent_map_inj _ _ hf, ent_map_inj _ _ hf, ent_map_inj _ _ hf]
  rfl

private lemma dist_affine_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p q : Dist G) (f : G →+ H) (hf : Function.Injective f) (a b : H) :
    dist (p.map (fun x => a + f x)) (q.map (fun x => b + f x)) = dist p q := by
  have hp : p.map (fun x => a + f x) = (p.map f).map (fun x => x - (-a)) := by
    rw [StdSimplex.map_map]
    congr 1
    funext x
    simp [add_comm]
  have hq : q.map (fun x => b + f x) = (q.map f).map (fun x => x - (-b)) := by
    rw [StdSimplex.map_map]
    congr 1
    funext x
    simp [add_comm]
  rw [hp, hq, dist_translate, dist_map_injective p q f hf]

private noncomputable def differenceLattice {D : ℕ} (A B : Finset (Fin D → ℤ)) : Submodule ℤ (Fin D → ℤ) :=
  Submodule.span ℤ (↑((A - A) ∪ (B - B)) : Set (Fin D → ℤ))

private lemma lattice_normalization (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ n : ℕ, ∃ f : (Fin n → ℤ) →+ (Fin D → ℤ), Function.Injective f ∧
      ∃ a b : Fin D → ℤ, ∃ S T : Finset (Fin n → ℤ), S.Nonempty ∧ T.Nonempty ∧
        S.image (fun x => a + f x) = A ∧ T.image (fun x => b + f x) = B ∧ differenceLattice S T = ⊤ := by
  let L := differenceLattice A B
  let n := Module.finrank ℤ L
  let e := (Module.finBasis ℤ L).equivFun
  let f : (Fin n → ℤ) →+ (Fin D → ℤ) := L.subtype.toAddMonoidHom.comp e.symm.toAddEquiv.toAddMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  obtain ⟨a, ha⟩ := hA.exists_mem
  obtain ⟨b, hb⟩ := hB.exists_mem
  have hAL x (hx : x ∈ A) : x - a ∈ L :=
    Submodule.subset_span (Finset.mem_union_left _ (Finset.sub_mem_sub hx ha))
  have hBL x (hx : x ∈ B) : x - b ∈ L :=
    Submodule.subset_span (Finset.mem_union_right _ (Finset.sub_mem_sub hx hb))
  let liftA : A → Fin n → ℤ := fun x => e ⟨(x : Fin D → ℤ) - a, hAL x x.property⟩
  let liftB : B → Fin n → ℤ := fun x => e ⟨(x : Fin D → ℤ) - b, hBL x x.property⟩
  let S := Finset.univ.image liftA
  let T := Finset.univ.image liftB
  have hs : S.Nonempty := ⟨liftA ⟨a, ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩⟩
  have ht : T.Nonempty := ⟨liftB ⟨b, hb⟩, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩⟩
  have hfa (x : A) : a + f (liftA x) = x := by
    change a + ((e.symm (e ⟨_, hAL x x.property⟩) : L) : Fin D → ℤ) = x
    rw [e.symm_apply_apply]
    exact add_sub_cancel _ _
  have hfb (x : B) : b + f (liftB x) = x := by
    change b + ((e.symm (e ⟨_, hBL x x.property⟩) : L) : Fin D → ℤ) = x
    rw [e.symm_apply_apply]
    exact add_sub_cancel _ _
  have hSA : S.image (fun x => a + f x) = A := by
    ext x
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      rw [hfa]
      exact z.property
    · intro hx
      exact ⟨liftA ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hfa ⟨x, hx⟩⟩
  have hTB : T.image (fun x => b + f x) = B := by
    ext x
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      rw [hfb]
      exact z.property
    · intro hx
      exact ⟨liftB ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hfb ⟨x, hx⟩⟩
  refine ⟨n, f, hf, a, b, S, T, hs, ht, hSA, hTB, ?_⟩
  let W := differenceLattice S T
  let F : (Fin n → ℤ) →ₗ[ℤ] (Fin D → ℤ) := f.toIntLinearMap
  have hLW : L ≤ W.map F := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
      rw [← hSA] at hx hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Submodule.mem_map.mpr ⟨u - v,
        Submodule.subset_span (Finset.mem_union_left _ (Finset.sub_mem_sub hu hv)),
        by change f (u - v) = _; rw [map_sub]; abel⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hz
      rw [← hTB] at hx hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Submodule.mem_map.mpr ⟨u - v,
        Submodule.subset_span (Finset.mem_union_right _ (Finset.sub_mem_sub hu hv)),
        by change f (u - v) = _; rw [map_sub]; abel⟩
  apply top_le_iff.mp
  intro x hx
  have hfx : f x ∈ L := (e.symm x).property
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp (hLW hfx)
  have heq : y = x := hf hxy
  exact heq ▸ hy

private noncomputable def modTwo (D : ℕ) : (Fin D → ℤ) →+ (Fin D → ZMod 2) where
  toFun x := fun i => (x i : ZMod 2)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

private lemma modTwo_surjective (D : ℕ) : Function.Surjective (modTwo D) := by
  intro y
  refine ⟨fun i => ((y i).val : ℤ), ?_⟩
  ext i
  simp [modTwo]

private lemma lattice_double_inj (D : ℕ) : Function.Injective (fun x : Fin D → ℤ => x + x) := by
  intro x y h
  ext i
  have hi := congrFun h i
  change x i + x i = y i + y i at hi
  omega

private lemma modTwo_entropy (D : ℕ) (p q : Dist (Fin D → ℤ)) :
    ent (p.map (modTwo D)) + ent (q.map (modTwo D)) ≤ 20 * dist p q := by
  have hp := mod_two_entropy p q (lattice_double_inj D) (modTwo D) (by
    intro x
    rw [map_add, binary_add_self])
  have hq := mod_two_entropy q p (lattice_double_inj D) (modTwo D) (by
    intro x
    rw [map_add, binary_add_self])
  rw [dist_symm q p] at hq
  linarith only [hp, hq]

private lemma positive_entropy_of_two {α : Type*}
    (p : Dist α) {x y : α} (hx : p.weights x ≠ 0) (hy : p.weights y ≠ 0)
    (hxy : x ≠ y) : 0 < ent p := by
  have hpx := weight_pos p hx
  have hs := sum_support_le p {x, y}
  have hlt : p.weights x < 1 := by
    rw [Finset.sum_pair hxy] at hs
    have hpy := weight_pos p hy
    linarith only [hs, hpy]
  have hn : 0 < Real.negMulLog (p.weights x) := by
    rw [Real.negMulLog_def]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hpx) (Real.log_neg hpx hlt)
  have ht := Finset.single_le_sum (s := p.weights.support) (f := fun z => Real.negMulLog (p.weights z))
    (fun z hz => Real.negMulLog_nonneg (p.weights_nonneg z) (p.weights_apply_le_one z))
    (Finsupp.mem_support_iff.mpr hx)
  exact hn.trans_le ht

private lemma entropy_zero_fibre {α β : Type*} (p : Dist α) (f : α → β) (h : ent (p.map f) = 0) :
    ∀ x y, p.weights x ≠ 0 → p.weights y ≠ 0 → f x = f y := by
  intro x y hx hy
  by_contra hn
  have hp := positive_entropy_of_two (p.map f) (map_weight_ne p f hx) (map_weight_ne p f hy) hn
  rw [h] at hp
  exact lt_irrefl _ hp

private lemma normalized_map_nonconstant {D n : ℕ} (A B : Finset (Fin D → ℤ))
    (hnorm : differenceLattice A B = ⊤)
    (f : (Fin D → ℤ) →+ (Fin n → ZMod 2)) (hf : Function.Surjective f) (hn : 0 < n) :
    ¬ ((∀ a ∈ A, ∀ b ∈ A, f a = f b) ∧ (∀ a ∈ B, ∀ b ∈ B, f a = f b)) := by
  rintro ⟨h₁, h₂⟩
  have hker : differenceLattice A B ≤ f.toIntLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
      change f (a - b) = 0
      rw [map_sub, h₁ a ha b hb, sub_self]
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hz
      change f (a - b) = 0
      rw [map_sub, h₂ a ha b hb, sub_self]
  rw [hnorm] at hker
  have hall : ∀ x, f x = 0 := fun x => hker (Submodule.mem_top)
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨x, hx⟩ := hf (Pi.single i 1)
  have he := hall x
  rw [hx] at he
  have hi := congrFun he i
  simp at hi

private lemma normalized_fibres {D n : ℕ} (A B : Finset (Fin D → ℤ))
    (hA : A.Nonempty) (hB : B.Nonempty) (hnorm : differenceLattice A B = ⊤)
    (f : (Fin D → ℤ) →+ (Fin n → ZMod 2)) (hf : Function.Surjective f) (hn : 0 < n) :
    0 < ent ((uniform A hA).map f) + ent ((uniform B hB).map f) ∧
      ∀ x y, (A.filter (fun a => f a = x)).card + (B.filter (fun b => f b = y)).card < A.card + B.card := by
  have hnc := normalized_map_nonconstant A B hnorm f hf hn
  constructor
  · have hp := ent_nonneg ((uniform A hA).map f)
    have hq := ent_nonneg ((uniform B hB).map f)
    by_contra! h
    have hp0 : ent ((uniform A hA).map f) = 0 := by linarith only [h, hp, hq]
    have hq0 : ent ((uniform B hB).map f) = 0 := by linarith only [h, hp, hq]
    exact hnc ⟨fun a ha b hb =>
      entropy_zero_fibre _ f hp0 a b ((uniform_ne A hA a).mpr ha) ((uniform_ne A hA b).mpr hb),
      fun a ha b hb => entropy_zero_fibre _ f hq0 a b ((uniform_ne B hB a).mpr ha) ((uniform_ne B hB b).mpr hb)⟩
  · intro x y
    have ha := Finset.card_filter_le A (fun a => f a = x)
    have hb := Finset.card_filter_le B (fun b => f b = y)
    by_contra! h
    have haeq : (A.filter (fun a => f a = x)).card = A.card := by omega
    have hbeq : (B.filter (fun b => f b = y)).card = B.card := by omega
    have hfa := Finset.card_filter_eq_iff.mp haeq
    have hfb := Finset.card_filter_eq_iff.mp hbeq
    exact hnc ⟨fun a ha b hb => (hfa a ha).trans (hfa b hb).symm,
      fun a ha b hb => (hfb a ha).trans (hfb b hb).symm⟩

private lemma log_fibre_product (a b s t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    -Real.log (s / a * (t / b)) = Real.log (a / s) + Real.log (b / t) := by
  rw [Real.log_mul (div_ne_zero hs ha) (div_ne_zero ht hb), Real.log_div hs ha, Real.log_div ht hb,
    Real.log_div ha hs, Real.log_div hb ht]
  ring

private lemma uniform_fibre_selection {D n : ℕ} (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (g : (Fin D → ℤ) →+ (Fin n → ZMod 2)) (b : ℝ)
    (hM : 0 < ent ((uniform A hA).map g) + ent ((uniform B hB).map g))
    (hbd : ent ((uniform A hA).map g) + ent ((uniform B hB).map g) ≤
      b * dist ((uniform A hA).map g) ((uniform B hB).map g))
    (hdec : ∀ x y, (A.filter (fun a => g a = x)).card + (B.filter (fun a => g a = y)).card < A.card + B.card) :
    ∃ S T : Finset (Fin D → ℤ), ∃ hS : S.Nonempty, ∃ hT : T.Nonempty,
      S ⊆ A ∧ T ⊆ B ∧ S.card + T.card < A.card + B.card ∧
      dist (uniform S hS) (uniform T hT) ≤ dist (uniform A hA) (uniform B hB) ∧
      Real.log ((A.card : ℝ) / S.card) + Real.log ((B.card : ℝ) / T.card) ≤
        b * (dist (uniform A hA) (uniform B hB) - dist (uniform S hS) (uniform T hT)) := by
  classical
  obtain ⟨x, y, hx, hy, hk, hs⟩ := fibre_selection_bound (uniform A hA) (uniform B hB) g b hM hbd
  obtain ⟨hS, hpc⟩ := fibre_uniform A hA g hx
  obtain ⟨hT, hqc⟩ := fibre_uniform B hB g hy
  let S := A.filter (fun a => g a = x)
  let T := B.filter (fun a => g a = y)
  have hS' : S.Nonempty := by convert hS using 1; ext a; simp [S]
  have hT' : T.Nonempty := by convert hT using 1; ext a; simp [T]
  have hpc' : cond (uniform A hA) g x = uniform S hS' := by
    convert hpc using 1
    congr 1
    ext a
    simp [S]
  have hqc' : cond (uniform B hB) g y = uniform T hT' := by
    convert hqc using 1
    congr 1
    ext a
    simp [T]
  refine ⟨S, T, hS', hT', Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · convert hdec x y using 1
  · rwa [hpc', hqc'] at hk
  · rw [hpc', hqc'] at hs
    have hxw : ((uniform A hA).map g).weights x = (S.card : ℝ) / A.card := by
      convert uniform_map_weight A hA g x using 1
      congr 3
      ext a
      simp [S]
    have hyw : ((uniform B hB).map g).weights y = (T.card : ℝ) / B.card := by
      convert uniform_map_weight B hB g y using 1
      congr 3
      ext a
      simp [T]
    rw [hxw, hyw, log_fibre_product _ _ _ _ (by exact_mod_cast hA.card_ne_zero)
      (by exact_mod_cast hB.card_ne_zero) (by exact_mod_cast hS'.card_ne_zero)
      (by exact_mod_cast hT'.card_ne_zero)] at hs
    exact hs

private lemma normalized_selection (c C : ℝ) (hc : 1 ≤ c) (hC : 8 ≤ C)
    (hquot : ∀ n (p q : Dist (Fin n → ZMod 2)), ∃ f : BinaryMap (Fin n → ZMod 2),
      Real.log (Nat.card f.map.ker) ≤ 2 * (ent p + ent q) ∧
      ent (p.map f.map) + ent (q.map f.map) ≤
           C * dist (p.map f.map) (q.map f.map) * (1 + (dist (p.map f.map) (q.map f.map)) ^ (c - 1)))
    (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hnorm : differenceLattice A B = ⊤) :
    (D : ℝ) ≤ (40 / Real.log 2) * dist (uniform A hA) (uniform B hB) ∨
      ∃ S T : Finset (Fin D → ℤ), ∃ hS : S.Nonempty, ∃ hT : T.Nonempty,
        S ⊆ A ∧ T ⊆ B ∧ S.card + T.card < A.card + B.card ∧
        dist (uniform S hS) (uniform T hT) ≤ dist (uniform A hA) (uniform B hB) ∧
        Real.log ((A.card : ℝ) / S.card) + Real.log ((B.card : ℝ) / T.card) ≤
          (2 * C + 20) * (1 + (dist (uniform A hA) (uniform B hB)) ^ (1 - 1 / c)) *
            (dist (uniform A hA) (uniform B hB) - dist (uniform S hS) (uniform T hT)) := by
  let p := uniform A hA
  let q := uniform B hB
  let φ := modTwo D
  obtain ⟨f, hf, hent⟩ := hquot D (p.map φ) (q.map φ)
  let g := f.map.toAddMonoidHom.comp φ
  have hgp : p.map g = (p.map φ).map f.map := by rw [StdSimplex.map_map]; rfl
  have hgq : q.map g = (q.map φ).map f.map := by rw [StdSimplex.map_map]; rfl
  have hmod := modTwo_entropy D p q
  have hker : Real.log (Nat.card f.map.ker) ≤ 40 * dist p q := by linarith only [hf, hmod]
  by_cases hn : f.n = 0
  · left
    have hlog := BinaryMap.log_ker f
    have hdim : Module.finrank (ZMod 2) (Fin D → ZMod 2) = D := by simp
    simp only [hdim, hn, Nat.cast_zero, sub_zero] at hlog
    rw [hlog] at hker
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := (le_div_iff₀ hl).mpr hker
    convert h using 1
    ring
  · have hn0 : 0 < f.n := Nat.pos_of_ne_zero hn
    have hsur : Function.Surjective g := f.surj.comp (modTwo_surjective D)
    obtain ⟨hM, hdec⟩ := normalized_fibres A B hA hB hnorm g hsur hn0
    have hmax : ent (p.map g) + ent (q.map g) ≤ 20 * dist p q := by
      have hp := ent_map_le (p.map φ) f.map
      have hq := ent_map_le (q.map φ) f.map
      rw [hgp, hgq]
      linarith only [hp, hq, hmod]
    have hbd : ent (p.map g) + ent (q.map g) ≤
        (2 * C + 20) * (1 + (dist p q) ^ (1 - 1 / c)) * dist (p.map g) (q.map g) := by
      apply entropy_interpolation c C (dist p q) (dist (p.map g) (q.map g)) _ hc
        (by linarith only [hC]) (dist_nonneg _ _) (dist_nonneg _ _)
      · simpa only [hgp, hgq] using hent
      · exact hmax
    right
    exact uniform_fibre_selection A B hA hB g _ hM hbd hdec

/-! ### Induction on the sizes of the two lattice sets -/

private noncomputable def potential (c C t : ℝ) : ℝ := C * t * (1 + t ^ (1 - 1 / c))

private lemma potential_nonneg (c C t : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) : 0 ≤ potential c C t := by
  exact mul_nonneg (mul_nonneg hC ht) (add_nonneg (by norm_num) (Real.rpow_nonneg ht _))

private lemma potential_increment (c C a b : ℝ) (hc : 1 ≤ c) (hC : 0 ≤ C) (hb : 0 ≤ b) (hba : b ≤ a) :
    potential c C b + C * (1 + a ^ (1 - 1 / c)) * (a - b) ≤ potential c C a := by
  have hcp : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hr : 0 ≤ 1 - 1 / c := sub_nonneg.mpr ((div_le_iff₀ hcp).mpr (by simpa using hc))
  have hp := Real.rpow_le_rpow hb hba hr
  have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hC hb)
  unfold potential
  nlinarith only [h]

private lemma log_ratio_chain (a b d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    Real.log (a / d) = Real.log (a / b) + Real.log (b / d) := by
  rw [Real.log_div ha hd, Real.log_div ha hb, Real.log_div hb hd]
  ring

private lemma bilinear_transfer {n D : ℕ} (c C k : ℝ) (S T : Finset (Fin n → ℤ))
    (A B : Finset (Fin D → ℤ)) (f : (Fin n → ℤ) →+ (Fin D → ℤ))
    (hf : Function.Injective f) (a b : Fin D → ℤ)
    (hA : S.image (fun x => a + f x) = A) (hB : T.image (fun x => b + f x) = B)
    (hex : ∃ S' T' : Finset (Fin n → ℤ), S'.Nonempty ∧ T'.Nonempty ∧ S' ⊆ S ∧ T' ⊆ T ∧
      Real.log ((S.card : ℝ) / S'.card) + Real.log ((T.card : ℝ) / T'.card) ≤ potential c C k ∧
      (affineDimension S' : ℝ) ≤ (40 / Real.log 2) * k ∧ (affineDimension T' : ℝ) ≤ (40 / Real.log 2) * k) :
    ∃ A' B' : Finset (Fin D → ℤ), A'.Nonempty ∧ B'.Nonempty ∧ A' ⊆ A ∧ B' ⊆ B ∧
      Real.log ((A.card : ℝ) / A'.card) + Real.log ((B.card : ℝ) / B'.card) ≤ potential c C k ∧
      (affineDimension A' : ℝ) ≤ (40 / Real.log 2) * k ∧ (affineDimension B' : ℝ) ≤ (40 / Real.log 2) * k := by
  obtain ⟨S', T', hS', hT', hs, ht, hlog, hds, hdt⟩ := hex
  have hfa : Function.Injective (fun x => a + f x) := (add_right_injective a).comp hf
  have hfb : Function.Injective (fun x => b + f x) := (add_right_injective b).comp hf
  refine ⟨S'.image (fun x => a + f x), T'.image (fun x => b + f x), hS'.image _, hT'.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hA]
    exact Finset.image_subset_image hs
  · rw [← hB]
    exact Finset.image_subset_image ht
  · have hAc : A.card = S.card := by rw [← hA, Finset.card_image_of_injective _ hfa]
    have hBc : B.card = T.card := by rw [← hB, Finset.card_image_of_injective _ hfb]
    rwa [hAc, hBc, Finset.card_image_of_injective _ hfa, Finset.card_image_of_injective _ hfb]
  · exact (Nat.cast_le.mpr (affineDimension_image_le S' f a)).trans hds
  · exact (Nat.cast_le.mpr (affineDimension_image_le T' f b)).trans hdt

private lemma bilinear_induction (c C : ℝ) (hc : 1 ≤ c) (hC : 0 ≤ C)
    (hselect : ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      differenceLattice A B = ⊤ →
      (D : ℝ) ≤ (40 / Real.log 2) * dist (uniform A hA) (uniform B hB) ∨
      ∃ S T : Finset (Fin D → ℤ), ∃ hS : S.Nonempty, ∃ hT : T.Nonempty,
        S ⊆ A ∧ T ⊆ B ∧ S.card + T.card < A.card + B.card ∧
        dist (uniform S hS) (uniform T hT) ≤ dist (uniform A hA) (uniform B hB) ∧
        Real.log ((A.card : ℝ) / S.card) + Real.log ((B.card : ℝ) / T.card) ≤
          C * (1 + (dist (uniform A hA) (uniform B hB)) ^ (1 - 1 / c)) *
            (dist (uniform A hA) (uniform B hB) - dist (uniform S hS) (uniform T hT)))
    (m : ℕ) : ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      A.card + B.card = m →
      ∃ A' B' : Finset (Fin D → ℤ), A'.Nonempty ∧ B'.Nonempty ∧ A' ⊆ A ∧ B' ⊆ B ∧
        Real.log ((A.card : ℝ) / A'.card) + Real.log ((B.card : ℝ) / B'.card) ≤
          potential c C (dist (uniform A hA) (uniform B hB)) ∧
        (affineDimension A' : ℝ) ≤ (40 / Real.log 2) * dist (uniform A hA) (uniform B hB) ∧
        (affineDimension B' : ℝ) ≤ (40 / Real.log 2) * dist (uniform A hA) (uniform B hB) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D A B hA hB hm
    obtain ⟨n, f, hf, a, b, S, T, hS, hT, hSA, hTB, hnorm⟩ := lattice_normalization D A B hA hB
    have hfa : Function.Injective (fun x => a + f x) := (add_right_injective a).comp hf
    have hfb : Function.Injective (fun x => b + f x) := (add_right_injective b).comp hf
    have hAc : A.card = S.card := by rw [← hSA, Finset.card_image_of_injective _ hfa]
    have hBc : B.card = T.card := by rw [← hTB, Finset.card_image_of_injective _ hfb]
    have he : dist (uniform S hS) (uniform T hT) = dist (uniform A hA) (uniform B hB) := by
      have hp : (uniform S hS).map (fun x => a + f x) = uniform A hA := by
        rw [uniform_image_inj S hS _ hfa]
        congr 1
        convert hSA using 1
        ext x
        simp only [Finset.mem_image]
      have hq : (uniform T hT).map (fun x => b + f x) = uniform B hB := by
        rw [uniform_image_inj T hT _ hfb]
        congr 1
        convert hTB using 1
        ext x
        simp only [Finset.mem_image]
      rw [← hp, ← hq, dist_affine_image _ _ f hf]
    apply bilinear_transfer c C _ S T A B f hf a b hSA hTB
    rw [← he]
    rcases hselect n S T hS hT hnorm with hdim|hsmall
    · refine ⟨S, T, hS, hT, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_, ?_⟩
      · rw [div_self (by exact_mod_cast hS.card_ne_zero), div_self (by exact_mod_cast hT.card_ne_zero),
          Real.log_one, zero_add]
        exact potential_nonneg c C _ hC (dist_nonneg _ _)
      · exact (Nat.cast_le.mpr (affineDimension_le S)).trans hdim
      · exact (Nat.cast_le.mpr (affineDimension_le T)).trans hdim
    · obtain ⟨U, V, hU, hV, hUS, hVT, hsize, hk, hlog⟩ := hsmall
      have hlt : U.card + V.card < m := by omega
      obtain ⟨U', V', hU', hV', hUU, hVV, hL, hdu, hdv⟩ := ih (U.card + V.card) hlt n U V hU hV rfl
      refine ⟨U', V', hU', hV', hUU.trans hUS, hVV.trans hVT, ?_, ?_, ?_⟩
      · rw [log_ratio_chain (S.card : ℝ) U.card U'.card (by exact_mod_cast hS.card_ne_zero)
            (by exact_mod_cast hU.card_ne_zero) (by exact_mod_cast hU'.card_ne_zero),
          log_ratio_chain (T.card : ℝ) V.card V'.card (by exact_mod_cast hT.card_ne_zero)
            (by exact_mod_cast hV.card_ne_zero) (by exact_mod_cast hV'.card_ne_zero)]
        have hp := potential_increment c C _ _ hc hC (dist_nonneg _ _) hk
        linarith only [hlog, hL, hp]
      · exact hdu.trans (mul_le_mul_of_nonneg_left hk (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))
      · exact hdv.trans (mul_le_mul_of_nonneg_left hk (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))

private lemma bilinear_theorem (c : ℝ) (hc : AdmissibleExponent c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      ∃ A' B' : Finset (Fin D → ℤ), A'.Nonempty ∧ B'.Nonempty ∧ A' ⊆ A ∧ B' ⊆ B ∧
        Real.log ((A.card : ℝ) / A'.card) + Real.log ((B.card : ℝ) / B'.card) ≤
          potential c C (dist (uniform A hA) (uniform B hB)) ∧
        (affineDimension A' : ℝ) ≤ (40 / Real.log 2) * dist (uniform A hA) (uniform B hB) ∧
        (affineDimension B' : ℝ) ≤ (40 / Real.log 2) * dist (uniform A hA) (uniform B hB) := by
  obtain ⟨C, hC, hquot⟩ := entropy_quotient c hc
  have hc1 := admissible_ge_one c hc
  refine ⟨2 * C + 20, by linarith only [hC], ?_⟩
  intro D A B hA hB
  exact bilinear_induction c (2 * C + 20) hc1 (by linarith only [hC])
    (normalized_selection c C hc1 hC hquot) (A.card + B.card) D A B hA hB rfl

private lemma dist_uniform_neg_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (hA : A.Nonempty) :
    dist (uniform A hA) (uniform (-A) hA.neg) ≤ Real.log (((A + A).card : ℝ) / A.card) := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hAA : (A + A).Nonempty := hA.add hA
  have hAApos : (0 : ℝ) < (A + A).card := by exact_mod_cast hAA.card_pos
  have he : ent (diff (uniform A hA) (uniform (-A) hA.neg)) ≤ Real.log (A + A).card := by
    apply ent_le_log_card
    intro z hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := (map_support _ _).mp hz
    rw [StdSimplex.prod_apply] at hxy
    have hx := (uniform_ne A hA x).mp (mul_ne_zero_iff.mp hxy).1
    have hy := (uniform_ne (-A) hA.neg y).mp (mul_ne_zero_iff.mp hxy).2
    have hyn : -y ∈ A := by simpa using hy
    simpa only [sub_eq_add_neg] using Finset.add_mem_add hx hyn
  rw [dist, ent_uniform, ent_uniform, Finset.card_neg, Real.log_div hAApos.ne' hpos.ne']
  linarith only [he]

private lemma lattice_doubling_gap (D : ℕ) (A : Finset (Fin D → ℤ)) (hA : A.Nonempty) (K : ℝ)
    (hK : ((A + A).card : ℝ) / A.card ≤ K) :
    (∃ a, A = {a}) ∨ 3 / 2 ≤ K := by
  by_cases hn : A.card = 1
  · exact Or.inl (Finset.card_eq_one.mp hn)
  · right
    have hcard : 2 ≤ A.card := by have := hA.card_pos; omega
    have hd := cauchy_davenport_of_isAddTorsionFree hA hA
    have hdn : A.card + A.card ≤ (A + A).card + 1 := by omega
    have hdr : (A.card : ℝ) + (A.card : ℝ) ≤ (A + A).card + 1 := by exact_mod_cast hdn
    have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hc : (2 : ℝ) ≤ A.card := by exact_mod_cast hcard
    have hk := (div_le_iff₀ ha).mp hK
    nlinarith only [hdr, ha, hc, hk]

private lemma doubling_one_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (K : ℝ)
    (hK : ((A + A).card : ℝ) / A.card ≤ K) : 1 ≤ K := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcard : (A.card : ℝ) ≤ (A + A).card := by exact_mod_cast Finset.card_le_card_add_self
  exact ((le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hcard)).trans hK

private lemma potential_power_bound (c C : ℝ) (hc : 1 ≤ c) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ k L : ℝ, 0 ≤ k → k ≤ L → Real.log (3 / 2) ≤ L →
      potential c C k ≤ C' * L ^ (2 - 1 / c) := by
  let r := 1 - 1 / c
  have hcp : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hcp).mpr (by simpa using hc))
  let a := Real.log (3 / 2)
  have ha : 0 < a := Real.log_pos (by norm_num)
  let C' := C * (1 + (a ^ r)⁻¹)
  have hC' : 0 < C' := mul_pos hC (by have h := Real.rpow_pos_of_pos ha r; positivity)
  refine ⟨C', hC', ?_⟩
  intro k L hk hkL hL
  have hLp : 0 < L := ha.trans_le hL
  have hkpow := Real.rpow_le_rpow hk hkL hr
  have hLpow := Real.rpow_le_rpow ha.le hL hr
  have har : 0 < a ^ r := Real.rpow_pos_of_pos ha r
  have hprod : 1 ≤ (a ^ r)⁻¹ * L ^ r := by
    have h := mul_le_mul_of_nonneg_left hLpow (inv_nonneg.mpr har.le)
    rwa [inv_mul_cancel₀ har.ne'] at h
  have hpot : potential c C k ≤ C * L * (1 + L ^ r) := by
    have h1 := mul_le_mul_of_nonneg_right hkL (show 0 ≤ 1 + k ^ r by positivity)
    have h2 := mul_le_mul_of_nonneg_left hkpow hLp.le
    have h := mul_le_mul_of_nonneg_left (show k * (1 + k ^ r) ≤ L * (1 + L ^ r) by nlinarith only [h1, h2]) hC.le
    simpa only [potential, mul_assoc] using h
  have hp : L ^ (2 - 1 / c) = L * L ^ r := by
    have he : 2 - 1 / c = 1 + r := by dsimp [r]; ring
    rw [he, Real.rpow_add hLp, Real.rpow_one]
  rw [hp]
  have h := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC.le hLp.le)
  dsimp [C']
  nlinarith only [hpot, h]

private lemma affineDimension_singleton (D : ℕ) (a : Fin D → ℤ) : affineDimension ({a} : Finset (Fin D → ℤ)) = 0 := by
  simp [affineDimension]

private lemma density_of_log_bound (a b F : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : Real.log (a / b) ≤ F) : Real.exp (-F) ≤ b / a := by
  rw [← Real.exp_log (div_pos hb ha)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div hb.ne' ha.ne']
  rw [Real.log_div ha.ne' hb.ne'] at h
  linarith only [h]

end Finset.SmallDoublingAffineDimension

namespace Finset

open scoped Pointwise
open SmallDoublingAffineDimension

/-- Suppose nonempty finite subsets of binary vector spaces with doubling at most `K ≥ 2` can
be covered by at most `exp (M * (log K) ^ c)` cosets of a subspace no larger than the set,
with one positive coefficient `M` for all such sets and bounds.

The exponent `c = 1` is the polynomial Freiman–Ruzsa (PFR) case of this hypothesis.
In arXiv:2306.13403v1 the covering bound is written `exp (O ((log K) ^ c))`.
The cutoff `K ≥ 2` makes the large-doubling convention explicit. For positive `c`,
the bound with fixed `M` tends to one as `K` decreases to one, but deleting zero from
a binary vector space gives doubling arbitrarily close to one while still requiring
at least two cosets of any subspace no larger than the set.

Then every nonempty finite subset of the integer lattice with doubling at most `K`
has a subset of relative size at least `exp (-C * (log K) ^ (2 - 1 / c))` whose real
affine dimension is at most `(40 / log 2) * log K`. The positive constant `C` is uniform
in the lattice dimension, the set and its doubling bound. Both estimates hold for
the same subset, which is nonempty by the relative-size bound. The lattice bound
may be less than two. -/
public theorem exists_subset_finrank_vectorSpan_le_of_small_doubling (c : ℝ)
    (hcover : ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (S : Finset (Fin n → ZMod 2)) (K : ℝ),
      S.Nonempty → 2 ≤ K → ((S + S).card : ℝ) / S.card ≤ K →
      ∃ H : Submodule (ZMod 2) (Fin n → ZMod 2), Nat.card H ≤ S.card ∧
        CovByVAdd (Fin n → ZMod 2) (Real.exp (M * (Real.log K) ^ c))
          (S : Set (Fin n → ZMod 2)) (H : Set (Fin n → ZMod 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
      A.Nonempty → ((A + A).card : ℝ) / A.card ≤ K →
      ∃ A' : Finset (Fin D → ℤ), A' ⊆ A ∧
        Real.exp (-C * (Real.log K) ^ (2 - 1 / c)) ≤ (A'.card : ℝ) / A.card ∧
        (Module.finrank ℝ (vectorSpan ℝ
          ((fun a : Fin D → ℤ => fun i => (a i : ℝ)) '' (A' : Set (Fin D → ℤ)))) : ℝ) ≤
          (40 / Real.log 2) * Real.log K := by
  classical
  have hc : AdmissibleExponent c := hcover
  have hc1 := admissible_ge_one c hc
  obtain ⟨C, hC, hbil⟩ := bilinear_theorem c hc
  obtain ⟨C', hC', hpow⟩ := potential_power_bound c C hc1 hC
  refine ⟨C', hC', ?_⟩
  intro D A K hA hK
  have hK1 := doubling_one_le A hA K hK
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  rcases lattice_doubling_gap D A hA K hK with hsingle|hgap
  · obtain ⟨a, rfl⟩ := hsingle
    refine ⟨{a}, Finset.Subset.refl _, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0)]
      have h := Real.rpow_nonneg hlogK (2 - 1 / c)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC'.le) h)
    · change (affineDimension ({a} : Finset (Fin D → ℤ)) : ℝ) ≤ (40 / Real.log 2) * Real.log K
      rw [affineDimension_singleton, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hlogK
  · let p := uniform A hA
    let q := uniform (-A) hA.neg
    have hk0 := dist_nonneg p q
    have hk : dist p q ≤ Real.log K := by
      have h := dist_uniform_neg_le A hA
      have hr := Real.log_le_log (div_pos
        (by exact_mod_cast (hA.add hA).card_pos) (by exact_mod_cast hA.card_pos)) hK
      exact h.trans hr
    obtain ⟨A', B', hA', hB', hsub, hsubB, hsize, hdim, _⟩ := hbil D A (-A) hA hA.neg
    have hb : 0 ≤ Real.log (((-A).card : ℝ) / B'.card) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ (by exact_mod_cast hB'.card_pos)).mpr
      simpa only [one_mul] using (Nat.cast_le.mpr (Finset.card_le_card hsubB) : (B'.card : ℝ) ≤ (-A).card)
    have hL : Real.log (3 / 2) ≤ Real.log K := Real.log_le_log (by norm_num) hgap
    have hp := hpow (dist p q) (Real.log K) hk0 hk hL
    have hbound : Real.log ((A.card : ℝ) / A'.card) ≤ C' * (Real.log K) ^ (2 - 1 / c) := by
      linarith only [hsize, hb, hp]
    refine ⟨A', hsub, ?_, ?_⟩
    · have h := density_of_log_bound (A.card : ℝ) A'.card _
        (by exact_mod_cast hA.card_pos) (by exact_mod_cast hA'.card_pos) hbound
      simpa only [neg_mul] using h
    · exact hdim.trans (mul_le_mul_of_nonneg_left hk (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))

end Finset
