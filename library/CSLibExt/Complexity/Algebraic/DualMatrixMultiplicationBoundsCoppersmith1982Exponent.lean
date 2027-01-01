/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# A rectangular matrix multiplication of exponent two

A five-product degeneration computes two short rows with two outputs each and one long row
with one output. In a tensor power we retain rows with a fixed number of long positions.
The long positions of each row determine which inner and column indices it sees. Encoding
the right input by Vandermonde matrices lets us invert the two restrictions row by row.
Pairing the result with its transpose balances the outer dimensions.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

open MatrixMultiplicationExponent Finset Polynomial Filter

universe u

noncomputable section

namespace PartialProduct

variable {F : Type u} [Field F]

-- The two short rows use x,y and the long row uses a,b. The right matrix has first row
-- c,d and second row e,0. The fifth output is recovered by subtracting the unperturbed
-- product of sums from the sum of the four perturbed products and dividing by t².
private def left (t x y a b : F) : Fin 5 → F :=
  ![x + t * b + t ^ 2 * a, x, y - t * b, y, x + y]

private def middle (t c d e : F) : Fin 5 → F :=
  ![c + t * e, d - t * e, c, d, c + d]

private def right (t : F) (z : Fin 5) (s : Fin 5) : F :=
  if z = 4 then (if s = 4 then -1 else 1) / t ^ 2 else if z = s then 1 else 0

private theorem degeneration (x y a b c d e : F) (z : Fin 5) :
    ∃ p : F[X], p.natDegree ≤ 3 ∧ p.eval 0 = ![x * c, x * d, y * c, y * d, a * c + b * e] z ∧
      ∀ t : F, t ≠ 0 → p.eval t = ∑ s, left t x y a b s * middle t c d e s * right t z s := by
  let p : Fin 5 → F[X] := ![
    (C x + X * C b + X ^ 2 * C a) * (C c + X * C e),
    C x * (C d - X * C e), (C y - X * C b) * C c, C y * C d,
    C (a * c + b * e) + X * C (a * e)]
  refine ⟨p z, ?_, ?_, ?_⟩
  · fin_cases z <;> dsimp [p] <;> compute_degree!
  · fin_cases z <;> simp [p]
  · intro t ht
    fin_cases z <;> norm_num [p, left, middle, right, Fin.sum_univ_succ]
    all_goals field_simp
    all_goals first | simp | ring

private def lhs (t : F) (a : Option Bool) (i : Bool) : Fin 5 → F :=
  left t (if a = some false then 1 else 0) (if a = some true then 1 else 0)
    (if a = none ∧ i = false then 1 else 0) (if a = none ∧ i = true then 1 else 0)

private def rhs (t : F) (u v : Bool) : Fin 5 → F :=
  middle t (if u = false ∧ v = false then 1 else 0) (if u = false ∧ v = true then 1 else 0)
    (if u = true ∧ v = false then 1 else 0)

private def out (t : F) (b : Option Bool) (j : Bool) : Fin 5 → F :=
  right t (match b with
    | none => 4
    | some false => if j then 1 else 0
    | some true => if j then 3 else 2)

private theorem cell (a b : Option Bool) (i j u v : Bool)
    (hi : a ≠ none → i = false) (hj : b = none → j = false) :
    ∃ p : F[X], p.natDegree ≤ 3 ∧
      p.eval 0 = (if a = b ∧ i = u ∧ j = v then 1 else 0) ∧
      ∀ t : F, t ≠ 0 → p.eval t = ∑ s, lhs t a i s * rhs t u v s * out t b j s := by
  unfold lhs rhs out
  refine (degeneration _ _ _ _ _ _ _ _).imp fun p h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  cases a with
  | none => cases b with
    | none => rw [hj rfl]; cases i <;> cases u <;> cases v <;> simp
    | some b => cases b <;> cases j <;> simp
  | some a =>
    specialize hi (by simp)
    subst i
    cases b with
    | none => simp
    | some b => cases a <;> cases b <;> cases j <;> simp [eq_comm]

/-- **Interpolation at zero from nonzero points.** Let $F$ be an infinite field and $d$ a natural
number. There are nonzero points $t_0, \dots, t_d \in F$ and weights $w_0, \dots, w_d \in F$ such
that $p(0) = \sum_{i=0}^{d} p(t_i)\, w_i$ for every polynomial $p$ over $F$ of degree at most
$d$. -/
public theorem interpolate [Infinite F] (d : ℕ) :
    ∃ t w : Fin (d + 1) → F, (∀ i, t i ≠ 0) ∧
      ∀ p : F[X], p.natDegree ≤ d → p.eval 0 = ∑ i, p.eval (t i) * w i := by
  classical
  let e := Infinite.natEmbedding F
  let t : Fin (d + 1) → F := fun i => e (i.val + 1) - e 0
  have ht : Function.Injective t := fun i j h => Fin.ext <|
    Nat.add_right_cancel (e.injective (sub_left_inj.mp h))
  refine ⟨t, fun i => (Lagrange.basis univ t i).eval 0, fun i =>
    sub_ne_zero.mpr (e.injective.ne (Nat.succ_ne_zero _)), fun p hp => ?_⟩
  have hd : p.degree < ↑(univ : Finset (Fin (d + 1))).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    simp only [card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hp
  conv_lhs => rw [Lagrange.eq_interpolate ht.injOn hd, Lagrange.interpolate_apply]
  simp [eval_finsetSum]

private abbrev Word (n : ℕ) := Fin n → Bool
private abbrev Cost (n : ℕ) := Fin (3 * n + 1) × (Fin n → Fin 5)

private theorem power [Infinite F] (n : ℕ) :
    ∃ (L : Cost n → (Fin n → Option Bool) → Word n → F)
      (M : Cost n → Word n → Word n → F) (D : Cost n → (Fin n → Option Bool) → Word n → F),
      ∀ a b i j u v, (∀ l, a l ≠ none → i l = false) → (∀ l, b l = none → j l = false) →
        ∑ s, L s a i * M s u v * D s b j = if a = b ∧ i = u ∧ j = v then 1 else 0 := by
  classical
  obtain ⟨t, w, ht, hw⟩ := interpolate (F := F) (3 * n)
  refine ⟨fun s a i => ∏ l, lhs (t s.1) (a l) (i l) (s.2 l),
    fun s u v => ∏ l, rhs (t s.1) (u l) (v l) (s.2 l),
    fun s b j => (∏ l, out (t s.1) (b l) (j l) (s.2 l)) * w s.1, ?_⟩
  intro a b i j u v hi hj
  choose p hp hz he using fun l => cell (F := F) (a l) (b l) (i l) (j l) (u l) (v l) (hi l) (hj l)
  have hd : (∏ l, p l).natDegree ≤ 3 * n := by
    apply (natDegree_prod_le _ _).trans
    simpa [mul_comm] using sum_le_sum (s := univ) (fun l _ => hp l)
  have h0 : (∏ l, p l).eval 0 = (if a = b ∧ i = u ∧ j = v then 1 else 0) := by
    simp only [eval_prod, hz, prod_boole, mem_univ, forall_const, forall_and, ← funext_iff]
  rw [← h0, hw _ hd, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp only [eval_prod, fun l => he l _ (ht r), Fintype.prod_sum, prod_mul_distrib,
    sum_mul, mul_assoc]

-- A word supported on S records the available inner indices; its complement records
-- both the short-row choices and the available output columns.
private theorem supported {n d : ℕ} (S : Finset (Fin n)) (hd : S.card = d) :
    ∃ f : Fin (2 ^ d) ↪ Word n, ∀ i l, l ∉ S → f i l = false := by
  classical
  let e : Fin (2 ^ d) ≃ (S → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [hd])).symm
  let f : Fin (2 ^ d) → Word n := fun i l => if h : l ∈ S then e i ⟨l, h⟩ else false
  have hf : Function.Injective f := by
    intro i j hij
    apply e.injective
    funext l
    simpa [f, l.property] using congrFun hij l.val
  exact ⟨⟨f, hf⟩, fun i l hl => dite_eq_right hl⟩

private theorem rows (n k : ℕ) :
    let m := n.choose k * 2 ^ (n - k)
    ∃ (a : Fin m ↪ (Fin n → Option Bool)) (i : Fin m → Fin (2 ^ k) ↪ Word n)
      (j : Fin m → Fin (2 ^ (n - k)) ↪ Word n),
      (∀ r x l, a r l ≠ none → i r x l = false) ∧ (∀ r y l, a r l = none → j r y l = false) := by
  classical
  let T := {S : Finset (Fin n) // S.card = k}
  choose I hI using fun S : T => supported S.val S.property
  choose J hJ using fun S : T => supported S.valᶜ (d := n - k)
    (by rw [Finset.card_compl, Fintype.card_fin, S.property])
  let R := T × Fin (2 ^ (n - k))
  let A : R → Fin n → Option Bool := fun r l =>
    if l ∈ r.1.val then none else some (J r.1 r.2 l)
  have hA : Function.Injective A := by
    rintro ⟨S, x⟩ ⟨U, y⟩ h
    have hSU : S = U := by
      apply Subtype.ext
      ext l
      have hh := congrFun h l
      by_cases hS : l ∈ S.val <;> by_cases hU : l ∈ U.val <;> simp [A, hS, hU] at hh ⊢
    subst U
    suffices x = y by simp [this]
    apply (J S).injective
    funext l
    by_cases hl : l ∈ S.val
    · rw [hJ S x l (by simpa), hJ S y l (by simpa)]
    · simpa [A, hl] using congrFun h l
  let e : Fin (n.choose k * 2 ^ (n - k)) ≃ R :=
    (Fintype.equivFinOfCardEq (by simp [R, T, Fintype.card_finset_len])).symm
  refine ⟨⟨A ∘ e, hA.comp e.injective⟩, fun r => I (e r).1, fun r => J (e r).1, ?_, ?_⟩
  · intro r x l h
    apply hI
    intro hl
    exact h (ite_eq_left hl)
  · intro r y l h
    apply hJ
    simp [A] at h
    simpa using h

-- One evaluation code works for every restriction to d distinct words.
private theorem decoder [Infinite F] (n d : ℕ) :
    ∃ (V : Word n → Fin d → F) (D : (Fin d ↪ Word n) → Fin d → Fin d → F),
      ∀ e a b, ∑ i, D e a i * V (e i) b = if a = b then 1 else 0 := by
  classical
  let x := (Fintype.equivFin (Word n)).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding F))
  refine ⟨fun u i => x u ^ i.val, fun e a i => (Matrix.vandermonde (x ∘ e))⁻¹ a i, ?_⟩
  intro e a b
  have hd := Matrix.det_vandermonde_ne_zero_iff.mpr (x.injective.comp e.injective)
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun A => A a b) (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd))

private theorem rectangular [Infinite F] (n k : ℕ) :
    let m := n.choose k * 2 ^ (n - k)
    let r := 2 ^ k
    let q := 2 ^ (n - k)
    ∃ (L : Cost n → Fin m → Fin r → F) (M : Cost n → Fin r → Fin q → F)
      (D : Cost n → Fin m → Fin q → F),
      ∀ a b i j u v, ∑ s, L s a i * M s u v * D s b j =
        if a = b ∧ i = u ∧ j = v then 1 else 0 := by
  classical
  obtain ⟨A, I, J, hI, hJ⟩ := rows n k
  obtain ⟨L, M, D, hp⟩ := power (F := F) n
  obtain ⟨V, B, hB⟩ := decoder (F := F) n (2 ^ k)
  obtain ⟨W, C, hC⟩ := decoder (F := F) n (2 ^ (n - k))
  let E := fun (s : Cost n) u v => ∑ x, ∑ y, M s x y * (V x u * W y v)
  have hE (a b) (i j) (u v) :
      ∑ s, L s (A a) (I a i) * E s u v * D s (A b) (J b j) =
        if a = b then V (I a i) u * W (J b j) v else 0 := by
    calc
      _ = ∑ x, ∑ y, (∑ s, L s (A a) (I a i) * M s x y * D s (A b) (J b j)) *
          (V x u * W y v) := by
        simp only [E, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring
      _ = _ := by
        simp_rw [fun x y => hp _ _ _ _ x y (hI a i) (hJ b j), A.injective.eq_iff]
        by_cases h : a = b <;> simp [h, ite_and, ite_mul, Finset.sum_ite_irrel]
  refine ⟨fun s a i => ∑ x, B (I a) i x * L s (A a) (I a x), E,
    fun s b j => ∑ y, C (J b) j y * D s (A b) (J b y), ?_⟩
  intro a b i j u v
  calc
    _ = ∑ x, ∑ y, B (I a) i x * C (J b) j y *
        (∑ s, L s (A a) (I a x) * E s u v * D s (A b) (J b y)) := by
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring
    _ = _ := by
      simp_rw [hE]
      by_cases h : a = b
      · subst b
        simp only [↓reduceIte, true_and]
        simp_rw [mul_mul_mul_comm (B _ _ _) (C _ _ _) (V _ _) (W _ _), ← mul_sum, hC,
          ← sum_mul, hB]
        by_cases hj : j = v <;> simp [hj]
      · simp [h]

-- Pair the rectangle with its transpose. Write both outer indices in the same order,
-- so the second copy uses the column's first component and the row's second component.
private theorem balance [Infinite F] (n k : ℕ) :
    let b := n.choose k * 4 ^ (n - k)
    let r := 4 ^ k
    let R := ((3 * n + 1) * 5 ^ n) ^ 2
    ∃ terms : Fin R → RankOneTrilinearTerm F (Fin b × Fin r) (Fin r × Fin b) (Fin b × Fin b),
      ∀ a c d, matrixMultiplicationTensor F b r b a c d = ∑ s, (terms s).eval a c d := by
  classical
  obtain ⟨L, M, D, h⟩ := rectangular (F := F) n k
  let e : Fin (n.choose k * 4 ^ (n - k)) ≃
      Fin (n.choose k * 2 ^ (n - k)) × Fin (2 ^ (n - k)) :=
    (Fintype.equivFinOfCardEq (by simp [mul_assoc, ← mul_pow])).symm
  let f : Fin (4 ^ k) ≃ Fin (2 ^ k) × Fin (2 ^ k) :=
    (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  let g : Fin (((3 * n + 1) * 5 ^ n) ^ 2) ≃ Cost n × Cost n :=
    (Fintype.equivFinOfCardEq (by simp [Cost, sq])).symm
  let T : Cost n × Cost n → RankOneTrilinearTerm F
      (Fin (n.choose k * 4 ^ (n - k)) × Fin (4 ^ k))
      (Fin (4 ^ k) × Fin (n.choose k * 4 ^ (n - k)))
      (Fin (n.choose k * 4 ^ (n - k)) × Fin (n.choose k * 4 ^ (n - k))) := fun s => {
    left := fun a => L s.1 (e a.1).1 (f a.2).1 * M s.2 (f a.2).2 (e a.1).2
    middle := fun c => M s.1 (f c.1).1 (e c.2).2 * L s.2 (e c.2).1 (f c.1).2
    right := fun d => D s.1 (e d.2).1 (e d.1).2 * D s.2 (e d.1).1 (e d.2).2 }
  refine ⟨T ∘ g, fun a c d => ?_⟩
  rw [show (∑ s, ((T ∘ g) s).eval a c d) = ∑ s, (T s).eval a c d from
    g.sum_comp (fun s => (T s).eval a c d), Fintype.sum_prod_type]
  symm
  calc
    _ = (∑ s, L s (e a.1).1 (f a.2).1 * M s (f c.1).1 (e c.2).2 * D s (e d.2).1 (e d.1).2) *
        (∑ t, L t (e c.2).1 (f c.1).2 * M t (f a.2).2 (e a.1).2 * D t (e d.1).1 (e d.2).2) := by
      rw [sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      dsimp [T, RankOneTrilinearTerm.eval]
      ring
    _ = _ := by
      rw [h, h, ite_zero_mul_ite_zero, one_mul, matrixMultiplicationTensor]
      simp only [← f.injective.eq_iff, ← e.injective.eq_iff, Prod.ext_iff]
      split_ifs <;> grind

-- At n = 5k this is the largest layer of the five-letter alphabet (one long output,
-- four short ones). Discarding the other layers costs at most a linear factor.
private def block (k : ℕ) := (5 * k).choose k * 4 ^ (5 * k - k)

private theorem layer (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k ≤ block k ∧ block k ≤ 5 ^ (5 * k) ∧ 5 ^ (5 * k) ≤ (5 * k + 1) * block k := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k).trans <|
      (Nat.pow_le_pow_right (by decide : 4 > 0) (by omega : k ≤ 5 * k - k)).trans
        (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega)))
  · have h := single_le_sum (s := range (5 * k + 1))
      (f := fun i => 1 ^ i * 4 ^ (5 * k - i) * ((5 * k).choose i : ℕ))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : k < 5 * k + 1))
    have ha := add_pow (1 : ℕ) 4 (5 * k)
    simp only [Nat.cast_id] at ha
    rw [← ha] at h
    simpa [block, mul_comm] using h
  · have h := MathlibExt.InformationTheory.HammingBallVolume.central_term_ge
      (n := 5 * k) (m := k) (by omega) (by omega)
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hx : (k : ℝ) / ↑(5 * k : ℕ) = 1 / 5 := by push_cast; field_simp
    rw [hx, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, div_pow, div_pow, one_pow,
      mul_assoc, div_mul_div_comm, one_mul, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ 5 * k),
      ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h
    rw [mul_comm (5 * k + 1)]
    unfold block
    exact_mod_cast h

private theorem aspect (k : ℕ) (hk : 1 ≤ k) :
    (block k : ℝ) ^ ((172 : ℝ) / 1000) ≤ ↑(4 ^ k : ℕ) := by
  have hc : ((5 : ℝ) ^ (5 : ℕ)) ^ ((172 : ℝ) / 1000) ≤ 4 := by
    apply le_of_pow_le_pow_left₀ (by decide : (250 : ℕ) ≠ 0) (by norm_num)
    rw [← Real.rpow_mul_natCast (by positivity), show (172 : ℝ) / 1000 * ↑(250 : ℕ) =
      ↑(43 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  calc
    _ ≤ ((5 : ℝ) ^ (5 * k)) ^ ((172 : ℝ) / 1000) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (layer k hk).2.1) (by norm_num)
    _ = (((5 : ℝ) ^ (5 : ℕ)) ^ ((172 : ℝ) / 1000)) ^ k := by
      rw [pow_mul, ← Real.rpow_natCast_mul (by positivity), mul_comm (k : ℝ),
        Real.rpow_mul_natCast (by positivity)]
    _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by positivity) hc _

private theorem large (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ (↑(((3 * (5 * k) + 1) * 5 ^ (5 * k)) ^ 2 : ℕ) : ℝ) ≤
      (block k : ℝ) ^ (2 + δ) := by
  let a : ℝ := 2 ^ (δ / 2)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 ha
  obtain ⟨k, hsmall, hk⟩ := ((ht.eventually (eventually_lt_nhds
    (by norm_num : (0 : ℝ) < 1 / 96))).and (eventually_ge_atTop 1)).exists
  obtain ⟨hl, _, hb⟩ := layer k hk
  have hp : 0 < (block k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hl)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hover : (↑((3 * (5 * k) + 1) * (5 * k + 1) : ℕ) : ℝ) ≤ (block k : ℝ) ^ (δ / 2) := by
    calc
      _ ≤ (16 * (k : ℝ)) * (6 * k) := by push_cast; gcongr <;> linarith
      _ = 96 * (k : ℝ) ^ 2 := by ring
      _ ≤ a ^ k := by
        have h := (div_lt_iff₀ (by positivity : 0 < a ^ k)).mp hsmall
        linarith
      _ = ((2 : ℝ) ^ k) ^ (δ / 2) := by
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm (k : ℝ),
          Real.rpow_mul_natCast (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl) (by positivity)
  refine ⟨k, hk, ?_⟩
  calc
    _ ≤ (↑(((3 * (5 * k) + 1) * (5 * k + 1)) * block k : ℕ) : ℝ) ^ 2 := by
      rw [mul_assoc (3 * (5 * k) + 1) (5 * k + 1), Nat.cast_pow]
      gcongr
    _ ≤ ((block k : ℝ) ^ (δ / 2) * block k) ^ 2 := by rw [Nat.cast_mul]; gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le, show (δ / 2) * ↑(2 : ℕ) = δ by push_cast; ring,
        mul_comm, Real.rpow_add hp, Real.rpow_two]

private theorem admissible [Infinite F] : HasRectangularCircuitExponent F (172 / 1000) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨k, hk, hR⟩ := large (ε / 2) (by positivity)
  obtain ⟨terms, ht⟩ := balance (F := F) (5 * k) k
  have hb : 2 ≤ block k := (Nat.le_self_pow (by omega : k ≠ 0) 2).trans (layer k hk).1
  have hin := decomposition_input_lower terms ht ⟨0, by change 0 < block k; omega⟩
  have hout := decomposition_output_lower terms ht ⟨0, by positivity⟩
  obtain ⟨D, hD, h⟩ := bound_from_decomposition (block k) (4 ^ k) _ (172 / 1000)
    (2 + ε / 2) (ε / 2) (by norm_num) (by positivity) (by positivity) hb hin hout
    (aspect k hk) hR terms ht
  refine ⟨D, hD, 1, le_rfl, ?_⟩
  rwa [show 2 + ε / 2 + ε / 2 = 2 + ε by ring] at h

end PartialProduct

/-- **Coppersmith's rectangular exponent.** For every field $F$, the rectangular matrix
multiplication exponent of the arithmetic-circuit model at aspect $0.172$ equals $2$: an
$n \times \lceil n^{0.172} \rceil$ matrix times an $\lceil n^{0.172} \rceil \times n$ matrix costs
$n^{2 + o(1)}$ arithmetic operations.

Source: C15b/LGU2018 Section 1.1, Coppersmith's 1982 exponent equality. -/
public theorem coppersmith1982Exponent :
    ∀ (F : Type u) [Field F], rectangularCircuitExponent F ((172 : ℝ) / 1000) = 2 := by
  intro F _
  refine le_antisymm ?_ (two_le_rectangularCircuitExponent F _)
  have h : HasRectangularCircuitExponent F (172 / 1000) 2 :=
    circuit_admissible_of_common_field F (PartialProduct.admissible (F := AlgebraicClosure F))
  simpa using rectangularCircuitExponent_le_of_admissible F h

end

end Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted
