/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Certificate

/-!
# Displacements by transvections on two letters

For two letters `i`, `j` the vector `disp u i j` is the sum of `u 1 - u τ` over the eight
transvections `τ` that involve only `i` and `j`. The certificate bounds the inner products of
these vectors for the first four letters.

## Main results

* `local_ineq`: the inequality between inner products of displacements.
* `local_nonneg`: the displacements on the letters `0`, `1` and on the letters `2`, `3` have a
  non-negative inner product.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration
open scoped InnerProductSpace

/-- The exponents of the four transvections with a given pair of letters: `(1, 0)`, `(-1, 0)`,
`(0, 1)` and `(0, -1)`. -/
def expo : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The transvection of the letters `i`, `j` with exponents `expo e`. -/
def transv {n : ℕ} (i j : Fin n) (e : Fin 4) : MulAut (FreeGroup (Fin n)) :=
  transvection i j (expo e).1 (expo e).2

/-- Every elementary transvection of the free group of rank `n` is `transv i j e` for some letters
`i`, `j` and some `e`. -/
theorem exists_transv {n : ℕ} {τ : MulAut (FreeGroup (Fin n))} (h : τ ∈ transvections (Fin n)) :
    ∃ i j e, transv i j e = τ := by
  obtain ⟨i, j, -, a, b, hab, rfl⟩ := h
  obtain ⟨e, he⟩ : ∃ e : Fin 4, expo e = (a, b) := by
    have : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  exact ⟨i, j, e, by rw [transv, he]⟩

/-- The permutation of the exponents that takes a transvection to its inverse: it exchanges `0` with
`1` and `2` with `3`. -/
def flipE : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The inverse of the transvection `transv i j e` is `transv i j (flipE e)`. -/
theorem transv_inv {n : ℕ} (i j : Fin n) (e : Fin 4) :
    (transv i j e)⁻¹ = transv i j (flipE e) := by
  rw [transv, transv, transvection_inv]
  congr 1 <;> revert e <;> decide

/- The code of the image of the letter `i` under the transvection of the letters `i`, `j` with
exponents `expo e`. -/
private def transCode (i j : ℕ) : Fin 4 → ℕ :=
  ![(2 * j + 2) + 16 * (2 * i + 2), (2 * j + 3) + 16 * (2 * i + 2),
    (2 * i + 2) + 16 * (2 * j + 2), (2 * i + 2) + 16 * (2 * j + 3)]

private theorem evL_two {n a b : ℕ} (ha : a < 16) (hb : b < 16) :
    evL n (a + 16 * b) = lv n a * lv n b := by
  rw [evL_step, show (a + 16 * b) % 16 = a by omega, show (a + 16 * b) / 16 = b by omega,
    evL_digit n hb]

private theorem lv_even {n k : ℕ} (hk : k < n) : lv n (2 * k + 2) = .of ⟨k, hk⟩ := by
  rw [← gen_eq_lv, gen, dite_eq_left hk]

private theorem lv_odd {n k : ℕ} (hk : k < n) : lv n (2 * k + 3) = (.of ⟨k, hk⟩)⁻¹ := by
  rw [← lv_even hk, ← lv_flip1, flip1_eq, ite_eq_left (by omega)]

/- A point whose table holds the code of a transvection is this transvection. -/
private theorem pt_eq_transv {n : ℕ} (hn : 6 ≤ n) {p i j : ℕ} {e : Fin 4} (hi : i < 6) (hj : j < 6)
    (hij : i ≠ j) (h : ∀ k < 6, F p (2 * k + 2) = if k = i then transCode i j e else 2 * k + 2) :
    pt n p = transv ⟨i, by omega⟩ ⟨j, by omega⟩ e := by
  have hr := (pt_rep hn p).1
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨j, by omega⟩ := by simpa using hij
  apply MulEquiv.toMonoidHom_injective
  ext k
  change pt n p (.of k) = transv _ _ e (.of k)
  rcases Nat.lt_or_ge k 6 with hk | hk
  · have hc := h k hk
    have he : pt n p (.of k) = evL n (F p (2 * k + 2)) := by
      rw [← hr.1 _ (by omega), lv_even k.2]
    rw [he, hc]
    split_ifs with hki
    · rw [show k = ⟨i, by omega⟩ from Fin.ext hki, transv, transvection_self hne]
      fin_cases e
      all_goals
        simp only [transCode, expo]
        simp [evL_two, lv_even, lv_odd, show i < n by omega, show j < n by omega,
          show 2 * i + 2 < 16 by omega, show 2 * j + 2 < 16 by omega,
          show 2 * j + 3 < 16 by omega]
    · rw [transv, transvection_of_ne (fun h => hki (congrArg Fin.val h)), evL_digit n (by omega),
        lv_even k.2]
  · rw [transv, transvection_of_ne (fun h => by
      have := congrArg Fin.val h
      simp only at this
      omega)]
    have := hr.2 k hk
    rwa [gen_val] at this

/- The points of the tables that are transvections. -/
private theorem table_transv : ∀ e : Fin 4, ∀ k < 6,
    (F (21 + e) (2 * k + 2) = if k = 0 then transCode 0 1 e else 2 * k + 2) ∧
    (F (21 + (4 + e)) (2 * k + 2) = if k = 1 then transCode 1 0 e else 2 * k + 2) ∧
    (F (68 + e) (2 * k + 2) = if k = 0 then transCode 0 2 e else 2 * k + 2) ∧
    (F (68 + (4 + e)) (2 * k + 2) = if k = 2 then transCode 2 0 e else 2 * k + 2) ∧
    (F (110 + e) (2 * k + 2) = if k = 2 then transCode 2 3 e else 2 * k + 2) ∧
    (F (110 + (4 + e)) (2 * k + 2) = if k = 3 then transCode 3 2 e else 2 * k + 2) := by
  decide +kernel

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The displacement of `u` on the letters `i` and `j`: the sum of `u 1 - u τ` over the eight
transvections `τ` on these letters, the four `transv i j e` and the four `transv j i e`. -/
noncomputable def disp (u : MulAut (FreeGroup (Fin n)) → E) (i j : Fin n) : E :=
  ∑ e, (u 1 - u (transv i j e)) + ∑ e, (u 1 - u (transv j i e))

omit [InnerProductSpace ℝ E] in
/- A displacement as a sum over the points of a table. -/
private theorem disp_eq (hn : 6 ≤ n) (u : MulAut (FreeGroup (Fin n)) → E) {i j p : ℕ} (hi : i < 6)
    (hj : j < 6) (hij : i ≠ j)
    (h : ∀ e : Fin 4, ∀ k < 6,
      (F (p + e) (2 * k + 2) = if k = i then transCode i j e else 2 * k + 2) ∧
      (F (p + (4 + e)) (2 * k + 2) = if k = j then transCode j i e else 2 * k + 2)) :
    disp u ⟨i, by omega⟩ ⟨j, by omega⟩ = ∑ s ∈ Finset.range 8, (u 1 - u (pt n (p + s))) := by
  have h1 (e : Fin 4) : transv ⟨i, by omega⟩ ⟨j, by omega⟩ e = pt n (p + e) :=
    (pt_eq_transv hn hi hj hij fun k hk => (h e k hk).1).symm
  have h2 (e : Fin 4) : transv ⟨j, by omega⟩ ⟨i, by omega⟩ e = pt n (p + (4 + e)) :=
    (pt_eq_transv hn hj hi hij.symm fun k hk => (h e k hk).2).symm
  rw [disp]
  simp_rw [h1, h2]
  rw [show (8 : ℕ) = 4 + 4 from rfl, Finset.sum_range_add, Finset.sum_range, Finset.sum_range]

/- An automorphism that fixes the first six generators and all later ones is the identity. -/
private theorem Rep.eq_one {f : ℕ → ℕ} {α : MulAut (FreeGroup (Fin n))} (h : Rep f α)
    (hf : ∀ k < 6, f (2 * k + 2) = 2 * k + 2) : α = 1 := by
  apply MulEquiv.toMonoidHom_injective
  ext k
  change α (.of k) = .of k
  rcases Nat.lt_or_ge k 6 with hk | hk
  · have := h.1 (2 * k + 2) (by omega)
    rwa [hf k hk, evL_digit n (by omega), lv_even k.2] at this
  · have := h.2 k hk
    rwa [gen_val] at this

private theorem sum_range_mul (f : ℕ → ℝ) (m : ℕ) : ∑ k ∈ Finset.range (8 * m), f k =
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range 8, f (8 * i + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    exact (Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range 8, f (8 * i + j)) m).symm

section

variable {u : MulAut (FreeGroup (Fin n)) → E} (hu : IsOrbitMap u)
include hu

/- The inner product of two sums of eight displacements. -/
private theorem IsOrbitMap.inner_disp {S T : ℕ → MulAut (FreeGroup (Fin n))} {c : ℝ}
    (hS : ∀ s < 8, kk u (S s) = c) (hT : ∀ t < 8, kk u (T t) = c) :
    ⟪∑ s ∈ Finset.range 8, (u 1 - u (S s)), ∑ t ∈ Finset.range 8, (u 1 - u (T t))⟫_ℝ =
      64 * kk u 1 - 128 * c +
        ∑ s ∈ Finset.range 8, ∑ t ∈ Finset.range 8, kk u ((S s)⁻¹ * T t) := by
  have h : ∀ s ∈ Finset.range 8, ∀ t ∈ Finset.range 8, ⟪u 1 - u (S s), u 1 - u (T t)⟫_ℝ =
      kk u 1 - 2 * c + kk u ((S s)⁻¹ * T t) := by
    intro s hs t ht
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hu.inner_eq (S s) 1, mul_one, hu.kk_inv,
      hu.inner_eq (S s), hS s (Finset.mem_range.mp hs)]
    change kk u 1 - kk u (T t) - _ = _
    rw [hT t (Finset.mem_range.mp ht)]
    ring
  rw [sum_inner, Finset.sum_congr rfl fun s hs => (inner_sum _ _ _).trans
    (Finset.sum_congr rfl (h s hs))]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  push_cast
  ring

variable (hn : 6 ≤ n)
include hn

private theorem kk_transvection {i : ℕ} (hi : i < 24) :
    kk u (pt n (nth 0 [21, 68, 110] (i / 8) + i % 8)) = cls u 1 := by
  obtain ⟨h1, h2⟩ := of_both (allB_spec (of_both chkTarget_ok).1 i hi)
  have h := kk_of_ent hu hn h2
  have e1 : pt n 0 = 1 := (pt_rep hn 0).1.eq_one (by decide +kernel)
  have e2 : mid n 0 = 1 := (hp_rep hn 0).1.1.eq_one (by decide +kernel)
  have h1 : item ssT i % 256 = 1 := Nat.eq_of_beq_eq_true h1
  rw [e1, e2, inv_one, one_mul, one_mul, h1] at h
  exact h

private theorem kk_pairs {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    kk u ((pt n (21 + i))⁻¹ * pt n (68 + j)) = cls u (item sBT (8 * i + j) % 256) ∧
      kk u ((pt n (21 + i))⁻¹ * pt n (110 + j)) = cls u (item sCT (8 * i + j) % 256) := by
  obtain ⟨h1, h2⟩ := of_both (allB_spec (allB_spec (of_both chkTarget_ok).2 i hi) j hj)
  have h1 := kk_of_ent hu hn h1
  have h2 := kk_of_ent hu hn h2
  have e2 : mid n 0 = 1 := (hp_rep hn 0).1.1.eq_one (by decide +kernel)
  rw [e2, mul_one] at h1 h2
  exact ⟨h1, h2⟩

omit [InnerProductSpace ℝ E] hu in
private theorem disp_table : disp u ⟨0, by omega⟩ ⟨1, by omega⟩ =
      ∑ s ∈ Finset.range 8, (u 1 - u (pt n (21 + s))) ∧
    disp u ⟨0, by omega⟩ ⟨2, by omega⟩ = ∑ s ∈ Finset.range 8, (u 1 - u (pt n (68 + s))) ∧
    disp u ⟨2, by omega⟩ ⟨3, by omega⟩ = ∑ s ∈ Finset.range 8, (u 1 - u (pt n (110 + s))) := by
  have h := table_transv
  exact ⟨disp_eq hn u (by norm_num) (by norm_num) (by norm_num) fun e k hk =>
      ⟨(h e k hk).1, (h e k hk).2.1⟩,
    disp_eq hn u (by norm_num) (by norm_num) (by norm_num) fun e k hk =>
      ⟨(h e k hk).2.2.1, (h e k hk).2.2.2.1⟩,
    disp_eq hn u (by norm_num) (by norm_num) (by norm_num) fun e k hk =>
      ⟨(h e k hk).2.2.2.2.1, (h e k hk).2.2.2.2.2⟩⟩

private theorem kk_points {s : ℕ} (hs : s < 8) : kk u (pt n (21 + s)) = cls u 1 ∧
    kk u (pt n (68 + s)) = cls u 1 ∧ kk u (pt n (110 + s)) = cls u 1 := by
  have h1 := kk_transvection hu hn (i := s) (by omega)
  have h2 := kk_transvection hu hn (i := 8 + s) (by omega)
  have h3 := kk_transvection hu hn (i := 16 + s) (by omega)
  rw [show s / 8 = 0 by omega, show s % 8 = s by omega] at h1
  rw [show (8 + s) / 8 = 1 by omega, show (8 + s) % 8 = s by omega] at h2
  rw [show (16 + s) / 8 = 2 by omega, show (16 + s) % 8 = s by omega] at h3
  exact ⟨h1, h2, h3⟩

/-- **Inner products of displacements.** Let `n ≥ 6`, let `u` be an orbit map, and let `d i j` be
its displacement on the letters `i`, `j`. The inner product of `d 0 1` with `u 1` is
`8 * (kk u 1 - cls u 1)`. Its inner products with `d 0 2` and with `d 2 3` are
`64 * kk u 1 - 128 * cls u 1` plus the sum of the values of the classes in the first `64` entries of
the table `sBT` and of the table `sCT`, respectively. -/
theorem inner_disps :
    ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, u 1⟫_ℝ = 8 * (kk u 1 - cls u 1) ∧
    ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨0, by omega⟩ ⟨2, by omega⟩⟫_ℝ =
      64 * kk u 1 - 128 * cls u 1 + ∑ i ∈ Finset.range 64, cls u (item sBT i % 256) ∧
    ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨2, by omega⟩ ⟨3, by omega⟩⟫_ℝ =
      64 * kk u 1 - 128 * cls u 1 + ∑ i ∈ Finset.range 64, cls u (item sCT i % 256) := by
  obtain ⟨h1, h2, h3⟩ := disp_table (u := u) hn
  have hk (s : ℕ) (hs : s < 8) := kk_points hu hn hs
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ s ∈ Finset.range 8, ⟪u 1 - u (pt n (21 + s)), u 1⟫_ℝ = kk u 1 - cls u 1 := by
      intro s hs
      rw [inner_sub_left, hu.inner_eq (pt n (21 + s)), mul_one, hu.kk_inv,
        (hk s (Finset.mem_range.mp hs)).1]
      rfl
    rw [h1, sum_inner, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  · rw [h1, h2, hu.inner_disp (fun s hs => (hk s hs).1) fun s hs => (hk s hs).2.1,
      show (64 : ℕ) = 8 * 8 from rfl, sum_range_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      (kk_pairs hu hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).1
  · rw [h1, h3, hu.inner_disp (fun s hs => (hk s hs).1) fun s hs => (hk s hs).2.2,
      show (64 : ℕ) = 8 * 8 from rfl, sum_range_mul]
    congr 1
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      (kk_pairs hu hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).2

/-- **The local inequality.** Let `n ≥ 6`, let `u` be an orbit map, and let `d i j` be its
displacement on the letters `i`, `j`. The inner product of `d 0 1` with `u 1` is at most `64` times
that of `d 0 1` with `d 0 2` plus `96` times that of `d 0 1` with `d 2 3`. -/
theorem local_ineq : ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, u 1⟫_ℝ ≤
    64 * ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨0, by omega⟩ ⟨2, by omega⟩⟫_ℝ +
      96 * ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨2, by omega⟩ ⟨3, by omega⟩⟫_ℝ := by
  obtain ⟨h1, h2, h3⟩ := inner_disps hu hn
  rw [h1, h2, h3]
  linarith [class_ineq hn hu]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] hu in
/- Two commuting transvections in the tables. -/
private theorem three_points : pt n 21 = transv ⟨0, by omega⟩ ⟨1, by omega⟩ 0 ∧
    pt n 22 = (transv ⟨0, by omega⟩ ⟨1, by omega⟩ 0)⁻¹ ∧
      pt n 110 = transv ⟨2, by omega⟩ ⟨3, by omega⟩ 0 := by
  have h : ∀ k < 6, (F 21 (2 * k + 2) = if k = 0 then transCode 0 1 0 else 2 * k + 2) ∧
      (F 22 (2 * k + 2) = if k = 0 then transCode 0 1 1 else 2 * k + 2) ∧
      (F 110 (2 * k + 2) = if k = 2 then transCode 2 3 0 else 2 * k + 2) := by decide +kernel
  refine ⟨pt_eq_transv hn (by norm_num) (by norm_num) (by norm_num) fun k hk => (h k hk).1, ?_,
    pt_eq_transv hn (by norm_num) (by norm_num) (by norm_num) fun k hk => (h k hk).2.2⟩
  rw [transv, transvection_inv]
  exact pt_eq_transv hn (e := 1) (by norm_num) (by norm_num) (by norm_num) fun k hk => (h k hk).2.1

/-- For `n ≥ 6` and an orbit map, the displacements on the letters `0`, `1` and on the letters `2`,
`3` have a non-negative inner product. -/
theorem local_nonneg :
    0 ≤ ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨2, by omega⟩ ⟨3, by omega⟩⟫_ℝ := by
  have hc : ∀ k < 64, item sCT k % 256 = item sCT 0 % 256 := by decide +kernel
  rw [(inner_disps hu hn).2.2, Finset.sum_congr rfl fun i hi => by
    rw [hc i (Finset.mem_range.mp hi)], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨e1, e2, e3⟩ := three_points hn
  have k1 : kk u (pt n 21) = cls u 1 := (kk_points hu hn (s := 0) (by norm_num)).1
  have k2 : kk u (pt n 110) = cls u 1 := (kk_points hu hn (s := 0) (by norm_num)).2.2
  have k3 : kk u ((pt n 21)⁻¹ * pt n 110) = cls u (item sCT 0 % 256) :=
    (kk_pairs hu hn (i := 0) (j := 0) (by norm_num) (by norm_num)).2
  have k4 : kk u ((pt n 22)⁻¹ * pt n 110) = cls u (item sCT 8 % 256) :=
    (kk_pairs hu hn (i := 1) (j := 0) (by norm_num) (by norm_num)).2
  rw [hc 8 (by norm_num)] at k4
  generalize cls u (item sCT 0 % 256) = w at k3 k4 ⊢
  set s := transv (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ 0 with hs
  set t := transv (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩ 0 with ht
  rw [e1] at k1 k3
  rw [e3] at k2 k3 k4
  rw [e2, inv_inv] at k4
  have hcomm : t⁻¹ * (s * t) = s := by
    rw [hs, ht, transv, transv, transvection_comm (by simp) (by simp) (by simp),
      inv_mul_cancel_left]
  have h0 := real_inner_self_nonneg (x := u 1 - u s - u t + u (s * t))
  have i1 : ⟪u s, u s⟫_ℝ = kk u 1 := by rw [hu.inner_eq, inv_mul_cancel]
  have i2 : ⟪u t, u t⟫_ℝ = kk u 1 := by rw [hu.inner_eq, inv_mul_cancel]
  have i3 : ⟪u (s * t), u (s * t)⟫_ℝ = kk u 1 := by rw [hu.inner_eq, inv_mul_cancel]
  have i4 : ⟪u s, u t⟫_ℝ = w := by rw [hu.inner_eq, k3]
  have i5 : ⟪u s, u (s * t)⟫_ℝ = cls u 1 := by rw [hu.inner_eq, inv_mul_cancel_left, k2]
  have i6 : ⟪u t, u (s * t)⟫_ℝ = cls u 1 := by rw [hu.inner_eq, hcomm, k1]
  have i7 : ⟪u 1, u s⟫_ℝ = cls u 1 := k1
  have i8 : ⟪u 1, u t⟫_ℝ = cls u 1 := k2
  have i9 : ⟪u 1, u (s * t)⟫_ℝ = w := k4
  have i10 : ⟪u 1, u 1⟫_ℝ = kk u 1 := rfl
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right] at h0
  rw [real_inner_comm (u 1) (u s), real_inner_comm (u 1) (u t), real_inner_comm (u 1) (u (s * t)),
    real_inner_comm (u s) (u t), real_inner_comm (u s) (u (s * t)),
    real_inner_comm (u t) (u (s * t))] at h0
  push_cast
  linarith

end

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
