/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RegularArrangement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Conditioning on the partner color counts

With the vertex colors fixed, relabeling within each color class acts transitively on the
product of the arrangement sets. We apply the block bound before restricting to simple graphs.
-/

noncomputable section
namespace MathlibExt.Combinatorics.RegularPairing
open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted Finset Equiv Filter Real
variable {d p n : ℕ} [NeZero p]
private abbrev H (n d : ℕ) := HalfEdge (fun _ : Fin n ↦ d)
private abbrev P (n d : ℕ) := Matching (fun _ : Fin n ↦ d)
private abbrev V (n p : ℕ) := Fin n → ZMod p
private abbrev part (x : V n p) (a : ZMod p) := {i // x i = a}
private abbrev Block (x : V n p) (d : ℕ) (a : ZMod p) := part x a × Fin d
private abbrev Labels (x : V n p) (d : ℕ) := (a : ZMod p) → Block x d a → ZMod p

variable (x : V n p)

private def lab (σ : P n d) : Labels x d := fun _ i ↦ x (σ.val ⟨i.1.val, i.2⟩).1
private def tag (σ : P n d) := fun a ↦ profile (lab x σ a)

/-- The partner-color sum on a center color class. -/
@[expose] public def residue (x : Fin n → ZMod p) (σ : Matching (fun _ : Fin n ↦ d))
    (a : ZMod p) := ∑ i, if x i.1 = a then x (σ.val i).1 else 0

private def blockEquiv (d : ℕ) : (Σ a, Block x d a) ≃ H n d where
  toFun z := ⟨z.2.1.val, z.2.2⟩
  invFun i := ⟨x i.1, ⟨i.1, rfl⟩, i.2⟩
  left_inv := by rintro ⟨a, ⟨i, rfl⟩, j⟩; rfl
  right_inv := by intro; rfl

private lemma residue_eq (σ : P n d) (a) : residue x σ a = ∑ i, lab x σ a i := by
  rw [residue, ← Equiv.sum_comp (blockEquiv x d), Fintype.sum_sigma, sum_eq_single a]
  · exact sum_congr rfl fun i _ ↦ ite_eq_left i.1.prop
  · intro b _ ne; exact sum_eq_zero fun i _ ↦ ite_eq_right (fun h ↦ ne (i.1.prop.symm.trans h))
  · simp

omit [NeZero p] in
private lemma count_eq (σ : P n d) (a b) :
    #(univ.filter fun i ↦ x i.1 = a ∧ x (σ.val i).1 = b) =
      #(univ.filter fun i ↦ lab x σ a i = b) := by
  apply card_bij' (fun i hi ↦ (⟨i.1, (mem_filter.mp hi).2.1⟩, i.2))
    (fun j _ ↦ ⟨j.1.val,j.2⟩)
  · intro; intros; rfl
  · intro; intros; rfl
  · exact fun _ hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
  · exact fun j hj ↦ mem_filter.mpr ⟨mem_univ _, j.1.prop, (mem_filter.mp hj).2⟩

private lemma necessary [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p) {σ : P n d}
    (h : x ∈ kernel p σ) : (∑ i, x i) = 0 ∧ ∀ a, residue x σ a = 0 := by
  have hz := (mem_filter.mp h).2
  have e : ∑ i : H n d, x (σ.val i).1 = 0 := by rw [Fintype.sum_sigma]; simp [hz]
  rw [Equiv.sum_comp σ.val (fun i ↦ x i.1), Fintype.sum_sigma] at e
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at e
  refine ⟨(mul_eq_zero.mp e).resolve_left (fun eq ↦ (Nat.not_dvd_of_pos_of_lt (by omega) hp)
    ((ZMod.natCast_eq_zero_iff d p).mp eq)), fun a ↦ ?_⟩
  rw [residue_eq, Fintype.sum_prod_type]; exact sum_eq_zero fun i _ ↦ hz i.val

open Classical in
private lemma equal_size {σ : P n d} {y : Labels x d}
    (hy : ∀ a, y a ∈ arrangements (lab x σ a)) :
    #(univ.filter fun τ ↦ lab x τ = y) = #(univ.filter fun τ ↦ lab x τ = lab x σ) := by
  choose e he using fun a ↦ profile_eq (mem_filter.mp (hy a)).2
  let E := blockEquiv x d
  let g := E.symm.trans ((Equiv.sigmaCongrRight e).trans E)
  have eq (a) (i : Block x d a) : g (E ⟨a,i⟩) = E ⟨a,e a i⟩ := by simp [g]
  have color (i) : x (g i).1 = x i.1 := by
    obtain ⟨⟨a,j⟩,rfl⟩ := E.surjective i
    rw [eq]; exact (e a j).1.prop.trans j.1.prop.symm
  have moved (τ : P n d) (a) (i : Block x d a) :
      lab x (relabel g τ) a (e a i) = lab x τ a i := by
    change x (g (τ.val (g.symm (E ⟨a,e a i⟩)))).1 = _
    rw [color, ← eq, Equiv.symm_apply_apply]; rfl
  apply card_equiv (relabel g)
  intro τ; simp only [mem_filter, mem_univ, true_and, funext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [← (e a).forall_congr_right (q := fun i ↦ lab x (relabel g τ) a i = lab x σ a i)]
  exact forall_congr' fun i ↦ by rw [moved, ← he]; rfl

open Classical in
private lemma count_labels (σ : P n d) (Y : Finset (Labels x d))
    (h : ∀ y ∈ Y, ∀ a, y a ∈ arrangements (lab x σ a)) :
    #(univ.filter fun τ ↦ lab x τ ∈ Y) =
      #Y * #(univ.filter fun τ ↦ lab x τ = lab x σ) := by
  rw [← sum_card_fiberwise_eq_card_filter univ Y (lab x), ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun y hy ↦ equal_size x (h y hy)

private lemma transport {σ τ : P n d} (e : tag x τ = tag x σ) {C : ℝ} (h : central C σ x)
    (v : ∀ a, residue x σ a = 0) : central C τ x ∧ ∀ a, residue x τ a = 0 := by
  have move (a) := profile_eq (show profile (lab x τ a) = profile (lab x σ a) from congrFun e a)
  constructor
  · intro a N; obtain ⟨f,hf⟩ := move a
    refine ⟨(h a).1, fun b ↦ ?_⟩
    have eq : #(univ.filter fun i ↦ lab x τ a i = b) =
        #(univ.filter fun i ↦ lab x σ a i = b) := card_equiv f fun i ↦ by simp [← hf]
    rw [count_eq, eq, ← count_eq]; exact (h a).2 b
  · intro a; obtain ⟨f,hf⟩ := move a
    rw [residue_eq, ← hf]
    exact (Equiv.sum_comp f (lab x σ a)).trans ((residue_eq x σ a).symm.trans (v a))

private lemma block_estimate (d p : ℕ) [NeZero p] (hd : 3 ≤ d) {C ε : ℝ}
    (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (x : V n p) (σ : P n d), central C σ x → ∀ a,
      (#((arrangements (lab x σ a)).filter fun y ↦ ∀ i, ∑ j, y (i,j) = 0) : ℝ) *
        p ^ Fintype.card (part x a) ≤ #(arrangements (lab x σ a)) * (p + ε) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (zero_blocks d p hd (C * √(4 * p)) ε he)
  filter_upwards [eventually_ge_atTop (2 * p * (k + 2*p + 2))] with n hn x σ h a
  let N := Fintype.card (part x a)
  have eq : N = #(univ.filter fun i ↦ x i = a) := Fintype.card_subtype _
  have hn' : n ≤ 2 * p * N := by rw [eq]; exact (h a).1
  have hl := Nat.le_of_mul_le_mul_left (hn.trans hn') (Nat.mul_pos (by decide) (NeZero.pos p))
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN' : (n : ℝ) ≤ 2 * p * N := by exact_mod_cast hn'
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := NeZero.pos p; nlinarith)
  have h₂ : log n ≤ 2 * log N := by
    have le : n ≤ N ^ 2 := hn'.trans (by nlinarith)
    simpa [log_pow] using log_le_log (by positivity : (0:ℝ) < n)
      (by exact_mod_cast le : (n : ℝ) ≤ N ^ 2)
  apply hk N (by omega) _ rfl
  intro b
  have bd := (h a).2 b
  rw [count_eq, ← eq] at bd
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  refine bd.trans ?_
  rw [mul_assoc, ← sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply sqrt_le_sqrt
  exact (mul_le_mul hN' h₂ (log_nonneg h₁) (by positivity)).trans_eq (by unfold N; ring)

open Classical in
/-- Fix `d ≥ 3`, a prime `p > d`, and `C, ε > 0`. For all sufficiently large `n` and every
vertex coloring `x` in `ZMod p`, the number of pairings in the central window `C` for which
`x` is a kernel vector is at most `(p + ε)^p / p^n` times the number in that window for which
the total vertex color sum and every color class's partner sum are zero. -/
public theorem condition (d p : ℕ) [Fact p.Prime] (hd : 3 ≤ d) (hp : d < p)
    {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Fin n → ZMod p,
      (#(univ.filter fun σ : Matching (fun _ : Fin n ↦ d) ↦
        central C σ x ∧ x ∈ kernel p σ) : ℝ) * (p : ℝ)^n ≤
        #(univ.filter fun σ : Matching (fun _ : Fin n ↦ d) ↦
          central C σ x ∧ (∑ i, x i) = 0 ∧ ∀ a, residue x σ a = 0) * (p + ε)^p := by
  filter_upwards [block_estimate d p hd hc he] with n h x
  let A := univ.filter fun σ : P n d ↦ central C σ x ∧ x ∈ kernel p σ
  let B := univ.filter fun σ : P n d ↦ central C σ x ∧ (∑ i, x i) = 0 ∧ ∀ a, residue x σ a = 0
  change (#A : ℝ) * _ ≤ #B * _
  rw [card_eq_sum_card_fiberwise (s := A) (f := tag x) (fun _ _ ↦ mem_univ _),
    card_eq_sum_card_fiberwise (s := B) (f := tag x) (fun _ _ ↦ mem_univ _),
    Nat.cast_sum, Nat.cast_sum, sum_mul, sum_mul]
  refine sum_le_sum fun t _ ↦ ?_
  rcases eq_empty_or_nonempty (A.filter fun τ ↦ tag x τ = t) with e|⟨σ,hs⟩
  · rw [e, card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨ha, rfl⟩ := mem_filter.mp hs
  obtain ⟨cen, ker⟩ := (mem_filter.mp ha).2
  obtain ⟨sum, res⟩ := necessary x hd hp ker
  let U := fun a ↦ arrangements (lab x σ a)
  let W := fun a ↦ (U a).filter (fun y ↦ ∀ i, ∑ j, y (i,j) = 0)
  have lower : univ.filter (fun τ ↦ lab x τ ∈ Fintype.piFinset U) ⊆
      B.filter (fun τ ↦ tag x τ = tag x σ) := by
    intro τ hτ
    have e : tag x τ = tag x σ := funext fun a ↦
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hτ).2 a)).2
    obtain ⟨c,r⟩ := transport x e cen res
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, c, sum, r⟩, e⟩
  have upper : A.filter (fun τ ↦ tag x τ = tag x σ) ⊆
      univ.filter (fun τ ↦ lab x τ ∈ Fintype.piFinset W) := by
    intro τ hτ
    obtain ⟨hm, et⟩ := mem_filter.mp hτ
    have hk := (mem_filter.mp (mem_filter.mp hm).2.2).2
    exact mem_filter.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr (fun a ↦ mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, congrFun et a⟩, fun i ↦ hk i.val⟩)⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card upper)) (by positivity)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card lower))
      (by positivity)))
  rw [count_labels x σ _ (fun y hy a ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hy a)).1),
    count_labels x σ _ (fun y hy a ↦ Fintype.mem_piFinset.mp hy a),
    Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_prod, mul_right_comm, mul_right_comm (∏ a, (#(U a) : ℝ))]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : ∑ a, Fintype.card (part x a) = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv x), Fintype.card_fin]
  have b := prod_le_prod₀ (s := univ) (fun a _ ↦ by positivity) (fun a _ ↦ h x σ cen a)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, e, prod_const, card_univ,
    ZMod.card] at b
  exact b

end MathlibExt.Combinatorics.RegularPairing
