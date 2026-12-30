/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.LegalSubspace
public import CSLibExt.Computability.Complexity.QMA.GeometricLemma
public import CSLibExt.Computability.Complexity.QMA.PathPoincare
public import CSLibExt.Computability.Complexity.QMA.AcceptanceOperator
public import CSLibExt.Computability.Complexity.QMA.GroundEnergy

import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis
import CSLibExt.Computability.Complexity.QuantumGates.CircuitSemantics

/-!
# Soundness of the Feynman–Kitaev construction

For a verifier $g_1, \dots, g_T$ with $T \ge 1$ gates well-formed on $N = |x| + m + a$ qubits whose
acceptance probability is at most $s$ on every unit witness, every vector $\varphi$ on the $N$
system qubits followed by the $T$ clock qubits satisfies
$$\langle \varphi, H \varphi\rangle \ge \frac{1 - \sqrt{s}}{4 (T + 1)^3} \|\varphi\|^2$$
for the Feynman–Kitaev Hamiltonian $H$ (`fkHamiltonian_energy_ge_of_acceptOp_le`,
`fkHamiltonian_soundness`), and hence the ground energy of $H$ is at least
$(1 - \sqrt{s}) / (4 (T + 1)^3)$ (`groundEnergy_fkHamiltonian_ge`). Since
$\sqrt{s} \le (1 + s) / 2$, the bound $(1 - s) / (8 (T + 1)^3)$ follows
(`fkHamiltonian_soundness_of_le`, `groundEnergy_fkHamiltonian_ge_of_le`).

The proof follows Kitaev. The Hamiltonian preserves the legal clock subspace; off it the clock
Hamiltonian is at least $1$. On it, in the history frame $\sum_t (U_t \cdots U_1 y_t) \otimes
|t\rangle$, the propagation Hamiltonian becomes the block path Laplacian, with gap
$1 / (2 (T + 1)^2)$ above its kernel of constant histories, and the input and output Hamiltonians
dominate a projector $A$ whose kernel consists of histories with a valid initial state at time
$0$ and an accepting state at time $T$. The squared cosine of the angle between the two kernels is
at most $(T + \sqrt{s}) / (T + 1)$, and Kitaev's geometric lemma concludes.

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the
local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097 (arXiv:quant-ph/0406180),
Section 2; D. Aharonov and T. Naveh, Quantum NP - a survey, arXiv:quant-ph/0210077, Section 4.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.FeynmanKitaev

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open Matrix
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates Cslib.Complexity.Classes.QMA

/-! ## Linear algebra of the reduced problem -/

section Reduced

variable {κ : Type*} [Fintype κ]

private theorem snd_cs (u v : κ → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  rw [← inner_toLp, ← norm_toLp_sq, ← norm_toLp_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private theorem snd_nrm_nonneg (v : κ → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [re_star_dotProduct_self_eq_sum_sq]
  positivity

private theorem snd_re_sq_le (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [sq, Complex.sq_norm]
  exact Complex.re_sq_le_normSq z

private theorem snd_proj_form {P : Matrix κ κ ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (v : κ → ℂ) : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP.eq, hPP]

private theorem snd_adj {P : Matrix κ κ ℂ} (hP : P.IsHermitian) (u v : κ → ℂ) :
    star u ⬝ᵥ (P *ᵥ v) = star (P *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, star_mulVec, hP.eq]

private theorem snd_re_swap (u v : κ → ℂ) : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
  have h : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h, Complex.star_def, Complex.conj_re]

private theorem snd_one_sub_idem [DecidableEq κ] {P : Matrix κ κ ℂ} (hPP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]

-- Real arithmetic of the two-projector bound.
private theorem snd_pair_real (A B X w r : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hr : 0 ≤ r) (hS2 : (A + B) ^ 2 ≤ X * (A + B + 2 * w)) (hw2 : w ^ 2 ≤ r ^ 2 * A * B) :
    A + B ≤ (1 + r) * X := by
  have h2w : 2 * w ≤ r * (A + B) := by
    have h : (2 * w) ^ 2 ≤ (r * (A + B)) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (A - B))]
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h (by positivity))
  have h3 : (A + B) ^ 2 ≤ X * (A + B) * (1 + r) := by nlinarith
  by_contra hlt
  have hlt := not_le.mp hlt
  have hpos : 0 < A + B := lt_of_le_of_lt (by positivity) hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos]

/-- Two projectors $P$, $V$ with $\|V P \xi\|^2 \le s \|P \xi\|^2$ satisfy
$\|P\xi\|^2 + \|V\xi\|^2 \le (1 + \sqrt{s})\|\xi\|^2$. -/
private theorem snd_pair_bound {P V : Matrix κ κ ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hV : V.IsHermitian) (hVV : V * V = V) {s : ℝ} (hs : 0 ≤ s)
    (hsound : ∀ ξ : κ → ℂ, (star (V *ᵥ (P *ᵥ ξ)) ⬝ᵥ (V *ᵥ (P *ᵥ ξ))).re ≤
      s * (star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ)).re) (ξ : κ → ℂ) :
    (star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ)).re + (star (V *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)).re ≤
      (1 + Real.sqrt s) * (star ξ ⬝ᵥ ξ).re := by
  have hS : (star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ)).re + (star (V *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)).re =
      (star ξ ⬝ᵥ (P *ᵥ ξ + V *ᵥ ξ)).re := by
    rw [dotProduct_add, Complex.add_re, snd_proj_form hP hPP, snd_proj_form hV hVV]
  have hCS : ((star ξ ⬝ᵥ (P *ᵥ ξ + V *ᵥ ξ)).re) ^ 2 ≤ (star ξ ⬝ᵥ ξ).re *
      (star (P *ᵥ ξ + V *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ + V *ᵥ ξ)).re :=
    (snd_re_sq_le _).trans (snd_cs _ _)
  have hexp : (star (P *ᵥ ξ + V *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ + V *ᵥ ξ)).re =
      (star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ)).re + (star (V *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)).re +
        2 * (star (P *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)).re := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re,
      Complex.add_re, snd_re_swap (P *ᵥ ξ) (V *ᵥ ξ)]
    ring
  have hcross : ‖star (P *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)‖ ^ 2 ≤
      s * (star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ)).re * (star (V *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)).re := by
    have e : star (P *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ) = star (V *ᵥ (P *ᵥ ξ)) ⬝ᵥ (V *ᵥ ξ) := by
      conv_lhs => rw [show V *ᵥ ξ = V *ᵥ (V *ᵥ ξ) by rw [mulVec_mulVec, hVV]]
      exact snd_adj hV _ _
    rw [e]
    exact (snd_cs _ _).trans (mul_le_mul_of_nonneg_right (hsound ξ) (snd_nrm_nonneg _))
  have hw2 : ((star (P *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)).re) ^ 2 ≤ Real.sqrt s ^ 2 *
      (star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ)).re * (star (V *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ)).re := by
    rw [Real.sq_sqrt hs]
    exact (snd_re_sq_le _).trans hcross
  refine snd_pair_real _ _ _ _ _ (snd_nrm_nonneg _) (snd_nrm_nonneg _) (snd_nrm_nonneg _)
    (Real.sqrt_nonneg s) ?_ hw2
  rw [← hexp, hS]
  exact hCS

-- Block-diagonal matrices over the times `0, …, T`.
private def snd_blk {T : ℕ} (M : Fin (T + 1) → Matrix κ κ ℂ) :
    Matrix (Fin (T + 1) × κ) (Fin (T + 1) × κ) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then M i.1 i.2 j.2 else 0

private def snd_unc {T : ℕ} (y : Fin (T + 1) → κ → ℂ) : Fin (T + 1) × κ → ℂ :=
  fun i => y i.1 i.2

private theorem snd_blk_mulVec {T : ℕ} (M : Fin (T + 1) → Matrix κ κ ℂ)
    (y : Fin (T + 1) → κ → ℂ) : snd_blk M *ᵥ snd_unc y = snd_unc fun t => M t *ᵥ y t := by
  funext ⟨t, p⟩
  simp only [snd_blk, snd_unc, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun p' _ => ite_eq_right (Ne.symm ht')
  · simp

private theorem snd_unc_dot {T : ℕ} (u y : Fin (T + 1) → κ → ℂ) :
    star (snd_unc u) ⬝ᵥ snd_unc y = ∑ t, star (u t) ⬝ᵥ y t := by
  simp only [dotProduct, snd_unc, Pi.star_apply, Fintype.sum_prod_type]

omit [Fintype κ] in
private theorem snd_blk_isHermitian {T : ℕ} {M : Fin (T + 1) → Matrix κ κ ℂ}
    (hM : ∀ t, (M t).IsHermitian) : (snd_blk M).IsHermitian := by
  ext ⟨t, p⟩ ⟨t', p'⟩
  simp only [conjTranspose_apply, snd_blk, of_apply]
  by_cases h : t = t'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact congrFun (congrFun (hM t).eq p) p'
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

private theorem snd_sum_split {T : ℕ} (hT : 1 ≤ T) (f : Fin (T + 1) → ℝ) (c : ℝ)
    (hf : ∀ t, t ≠ 0 → t ≠ Fin.last T → f t = c) :
    ∑ t, f t = f 0 + f (Fin.last T) + ((T : ℝ) - 1) * c := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : ∀ i : Fin T', f i.castSucc.succ = c := fun i => hf _ (Fin.succ_ne_zero _) (by
    intro h
    have h1 := congrArg Fin.val h
    rw [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at h1
    have := i.isLt
    omega)
  simp only [hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.succ_last]
  push_cast
  ring

/-- **The reduced soundness bound.** Let $P$ and $R$ be orthogonal projectors on
$\mathbb{C}^\kappa$ with $\|(I - R) P \xi\|^2 \le s \|P \xi\|^2$ for all $\xi$, and $T \ge 1$.
For $y_0, \dots, y_T \in \mathbb{C}^\kappa$,
$\langle y_0, (I - P) y_0\rangle + \langle y_T, R y_T\rangle +
\frac12 \sum_{t < T} \|y_{t+1} - y_t\|^2 \ge \frac{1 - \sqrt{s}}{4 (T + 1)^3} \sum_t \|y_t\|^2$. -/
private theorem snd_reduced_bound [DecidableEq κ] {T : ℕ} (hT : 1 ≤ T) {P R : Matrix κ κ ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (hR : R.IsHermitian) (hRR : R * R = R) {s : ℝ}
    (hs : 0 ≤ s)
    (hsound : ∀ ξ : κ → ℂ, (star ((1 - R) *ᵥ (P *ᵥ ξ)) ⬝ᵥ ((1 - R) *ᵥ (P *ᵥ ξ))).re ≤
      s * (star (P *ᵥ ξ) ⬝ᵥ (P *ᵥ ξ)).re)
    (y : Fin (T + 1) → κ → ℂ) :
    (1 - Real.sqrt s) / (4 * ((T : ℝ) + 1) ^ 3) * ∑ t, (star (y t) ⬝ᵥ y t).re ≤
      (star (y 0) ⬝ᵥ ((1 - P) *ᵥ y 0)).re +
        (star (y (Fin.last T)) ⬝ᵥ (R *ᵥ y (Fin.last T))).re +
        1 / 2 * ∑ t : Fin T, (star (y t.succ - y t.castSucc) ⬝ᵥ (y t.succ - y t.castSucc)).re := by
  have h0l : (0 : Fin (T + 1)) ≠ Fin.last T := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  set blk : Fin (T + 1) → Matrix κ κ ℂ :=
    fun t => (if t = 0 then 1 - P else 0) + (if t = Fin.last T then R else 0) with hblkdef
  have hb0 : blk 0 = 1 - P := by simp [blk, h0l]
  have hbl : blk (Fin.last T) = R := by simp [blk, h0l.symm]
  have hblk : ∀ t, (blk t).IsHermitian ∧ blk t * blk t = blk t := by
    intro t
    by_cases h0 : t = 0
    · subst h0
      rw [hb0]
      exact ⟨isHermitian_one.sub hP, snd_one_sub_idem hPP⟩
    · by_cases hl : t = Fin.last T
      · subst hl
        rw [hbl]
        exact ⟨hR, hRR⟩
      · rw [show blk t = 0 by simp [blk, h0, hl]]
        exact ⟨isHermitian_zero, by simp⟩
  have hAh : (snd_blk blk).IsHermitian := snd_blk_isHermitian fun t => (hblk t).1
  set r := Real.sqrt s with hrdef
  have hr : 0 ≤ r := Real.sqrt_nonneg s
  set c := Real.sqrt ((T + r) / (T + 1)) with hcdef
  have hc2 : c ^ 2 * ((T : ℝ) + 1) = T + r := by
    rw [hcdef, Real.sq_sqrt (by positivity)]
    field_simp
  have hgapA : ∀ x : Fin (T + 1) × κ → ℂ, (∀ z, snd_blk blk *ᵥ z = 0 → star z ⬝ᵥ x = 0) →
      1 * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (snd_blk blk *ᵥ x)).re := by
    intro x hx
    have hAA : snd_blk blk *ᵥ (snd_blk blk *ᵥ x) = snd_blk blk *ᵥ x := by
      have hx' : x = snd_unc (fun t k => x (t, k)) := rfl
      rw [hx', snd_blk_mulVec, snd_blk_mulVec]
      congr 1
      funext t
      rw [mulVec_mulVec, (hblk t).2]
    have h := hx (x - snd_blk blk *ᵥ x) (by rw [mulVec_sub, hAA, sub_self])
    rw [star_sub, sub_dotProduct, sub_eq_zero] at h
    rw [one_mul]
    exact le_of_eq (by rw [h, snd_adj hAh x x])
  have hang : ∀ a b : Fin (T + 1) × κ → ℂ, snd_blk blk *ᵥ a = 0 →
      blockPathLaplacian T κ *ᵥ b = 0 →
      ‖star a ⬝ᵥ b‖ ^ 2 ≤ c ^ 2 * (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re := by
    intro a b ha hb
    obtain ⟨φ, hφ⟩ := (blockPathLaplacian_mulVec_eq_zero_iff b).mp hb
    set a' : Fin (T + 1) → κ → ℂ := fun t k => a (t, k) with ha'def
    have haa : a = snd_unc a' := rfl
    have hbb : b = snd_unc (fun _ => φ) := funext fun i => hφ i.1 i.2
    have hker : ∀ t, blk t *ᵥ a' t = 0 := by
      intro t
      funext k
      have := congrFun ha (t, k)
      rw [haa, snd_blk_mulVec] at this
      exact this
    have ha0 : P *ᵥ a' 0 = a' 0 := by
      have h := hker 0
      rw [hb0, sub_mulVec, one_mulVec, sub_eq_zero] at h
      exact h.symm
    have haT : (1 - R) *ᵥ a' (Fin.last T) = a' (Fin.last T) := by
      have h := hker (Fin.last T)
      rw [hbl] at h
      rw [sub_mulVec, one_mulVec, h, sub_zero]
    set M' : Fin (T + 1) → Matrix κ κ ℂ :=
      fun t => if t = 0 then P else if t = Fin.last T then 1 - R else 1 with hM'def
    have e0 : M' 0 = P := by simp [M']
    have el : M' (Fin.last T) = 1 - R := by simp [M', h0l.symm]
    have hM'h : ∀ t, (M' t).IsHermitian ∧ M' t *ᵥ a' t = a' t := by
      intro t
      by_cases h0 : t = 0
      · subst h0
        rw [e0]
        exact ⟨hP, ha0⟩
      · by_cases hl : t = Fin.last T
        · subst hl
          rw [el]
          exact ⟨isHermitian_one.sub hR, haT⟩
        · rw [show M' t = 1 by simp [M', h0, hl]]
          exact ⟨isHermitian_one, one_mulVec _⟩
    have hab : star a ⬝ᵥ b = star a ⬝ᵥ snd_unc (fun t => M' t *ᵥ φ) := by
      rw [haa, hbb, snd_unc_dot, snd_unc_dot]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [snd_adj (hM'h t).1, (hM'h t).2]
    have hnz : (star (snd_unc (fun t => M' t *ᵥ φ)) ⬝ᵥ snd_unc (fun t => M' t *ᵥ φ)).re ≤
        (T + r) * (star φ ⬝ᵥ φ).re := by
      rw [snd_unc_dot, Complex.re_sum,
        snd_sum_split hT _ (star φ ⬝ᵥ φ).re (fun t h0 hl => by simp [M', h0, hl]), e0, el]
      have hpair := snd_pair_bound hP hPP (isHermitian_one.sub hR) (snd_one_sub_idem hRR) hs
        hsound φ
      nlinarith
    have hnb : (star b ⬝ᵥ b).re = (T + 1) * (star φ ⬝ᵥ φ).re := by
      rw [hbb, snd_unc_dot, Complex.re_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hab]
    calc ‖star a ⬝ᵥ snd_unc (fun t => M' t *ᵥ φ)‖ ^ 2
        ≤ (star a ⬝ᵥ a).re *
            (star (snd_unc (fun t => M' t *ᵥ φ)) ⬝ᵥ snd_unc (fun t => M' t *ᵥ φ)).re :=
          snd_cs _ _
      _ ≤ (star a ⬝ᵥ a).re * ((T + r) * (star φ ⬝ᵥ φ).re) :=
          mul_le_mul_of_nonneg_left hnz (snd_nrm_nonneg a)
      _ = c ^ 2 * (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re := by
          rw [hnb, ← hc2]
          ring
  have hvB : (0 : ℝ) ≤ 1 / (2 * ((T : ℝ) + 1) ^ 2) := by positivity
  have hvB1 : 1 / (2 * ((T : ℝ) + 1) ^ 2) ≤ 1 := by
    have : (1 : ℝ) ≤ ((T : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    rw [div_le_one (by positivity)]
    linarith
  have hgeo := kitaev_geometric_lemma_min hAh (blockPathLaplacian_posSemidef T).isHermitian
    zero_le_one hvB (Real.sqrt_nonneg _) hgapA
    (fun x hx => blockPathLaplacian_gap_of_orthogonal x hx) hang (snd_unc y)
  have hEA : (star (snd_unc y) ⬝ᵥ (snd_blk blk *ᵥ snd_unc y)).re =
      (star (y 0) ⬝ᵥ ((1 - P) *ᵥ y 0)).re +
        (star (y (Fin.last T)) ⬝ᵥ (R *ᵥ y (Fin.last T))).re := by
    rw [snd_blk_mulVec, snd_unc_dot]
    have hpt : ∀ t, star (y t) ⬝ᵥ (blk t *ᵥ y t) =
        (if t = 0 then star (y t) ⬝ᵥ ((1 - P) *ᵥ y t) else 0) +
          (if t = Fin.last T then star (y t) ⬝ᵥ (R *ᵥ y t) else 0) := by
      intro t
      simp only [blk, add_mulVec, dotProduct_add]
      split_ifs <;> simp
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Complex.add_re]
  have hEB : (star (snd_unc y) ⬝ᵥ (blockPathLaplacian T κ *ᵥ snd_unc y)).re =
      1 / 2 * ∑ t : Fin T, (star (y t.succ - y t.castSucc) ⬝ᵥ (y t.succ - y t.castSucc)).re := by
    rw [blockPathLaplacian, star_dotProduct_kroneckerMap_one_mulVec, Complex.re_sum]
    simp_rw [pathLaplacian_form_re]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [re_star_dotProduct_self_eq_sum_sq]
    rfl
  have hnY : (star (snd_unc y) ⬝ᵥ snd_unc y).re = ∑ t, (star (y t) ⬝ᵥ y t).re := by
    rw [snd_unc_dot, Complex.re_sum]
  rw [add_mulVec, dotProduct_add, Complex.add_re, hEA, hEB, hnY, min_eq_right hvB1] at hgeo
  have h1c : (1 - r) / (2 * ((T : ℝ) + 1)) ≤ 1 - c := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (T : ℝ) + 1) (sq_nonneg (1 - c))]
  have hS0 : 0 ≤ ∑ t, (star (y t) ⬝ᵥ y t).re := Finset.sum_nonneg fun t _ => snd_nrm_nonneg _
  calc (1 - r) / (4 * ((T : ℝ) + 1) ^ 3) * ∑ t, (star (y t) ⬝ᵥ y t).re
      = 1 / (2 * ((T : ℝ) + 1) ^ 2) * ((1 - r) / (2 * ((T : ℝ) + 1))) *
          ∑ t, (star (y t) ⬝ᵥ y t).re := by
        field_simp
        ring
    _ ≤ 1 / (2 * ((T : ℝ) + 1) ^ 2) * (1 - c) * ∑ t, (star (y t) ⬝ᵥ y t).re :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1c hvB) hS0
    _ ≤ _ := hgeo

end Reduced

/-! ## The input penalty and the witness embedding -/

section Input

-- A basis index with the right input bits and zero ancillas is a witness index.
private theorem snd_good_of_bits {x : List Bool} {m a : ℕ} (s : Fin (2 ^ (x.length + m + a)))
    (hin : ∀ q : Fin x.length, qBit q s.val = if x[q] then 1 else 0)
    (hanc : ∀ j < a, qBit (x.length + m + j) s.val = 0) :
    ∃ w : Fin (2 ^ m), s.val = qNumOf x + 2 ^ x.length * w.val := by
  have hlt : s.val / 2 ^ (x.length + m) < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm a]
    exact s.isLt
  have hdiv : s.val / 2 ^ (x.length + m) = 0 := by
    have := fin_eq_of_qBit_eq (s := (⟨s.val / 2 ^ (x.length + m), hlt⟩ : Fin (2 ^ a)))
      (t := ⟨0, Nat.two_pow_pos a⟩) fun j hj => by
        simp only
        rw [← qBit_add_div, hanc j hj]
        exact (qBit_eq_zero_of_lt_two_pow (N := 0) 0 (by norm_num) (Nat.zero_le j)).symm
    exact congrArg Fin.val this
  have hmod : s.val % 2 ^ x.length = qNumOf x := by
    have := fin_eq_of_qBit_eq
      (s := (⟨s.val % 2 ^ x.length, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ x.length)))
      (t := ⟨qNumOf x, qNumOf_lt_pow x⟩) fun k hk => by
        simp only
        rw [qBit_mod_two_pow _ hk, qBit_qNumOf x k hk]
        exact hin ⟨k, hk⟩
    exact congrArg Fin.val this
  have hslt : s.val < 2 ^ x.length * 2 ^ m := by
    rw [← pow_add]
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hdiv
  refine ⟨⟨s.val / 2 ^ x.length, ?_⟩, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm]
    exact hslt
  · conv_lhs => rw [← Nat.mod_add_div s.val (2 ^ x.length)]
    rw [hmod]

private theorem snd_wrong_bit {k s : ℕ} {b : Bool} (h : qBit k s ≠ (if b then 1 else 0)) :
    ((qBit k s).val : ZMod 2) = (if b then 0 else 1) := by
  rcases Fin.exists_fin_two.mp ⟨qBit k s, rfl⟩ with h0 | h1
  · rw [h0]
    cases b <;> simp_all
  · rw [h1]
    cases b <;> simp_all

private theorem snd_witnessEmbedding_apply (x : List Bool) (m a : ℕ)
    (s : Fin (2 ^ (x.length + m + a))) (w : Fin (2 ^ m)) :
    witnessEmbedding x m a s w = if s.val = qNumOf x + 2 ^ x.length * w.val then 1 else 0 := by
  have hq := qNumOf_lt_pow x
  have he : 0 < 2 ^ x.length := Nat.two_pow_pos _
  have hL : 2 ^ (x.length + m) = 2 ^ x.length * 2 ^ m := pow_add _ _ _
  simp only [witnessEmbedding, Matrix.of_apply, tensorProd, basisState, zeroState,
    Pi.single_apply]
  by_cases h : s.val = qNumOf x + 2 ^ x.length * w.val
  · have hlt : s.val < 2 ^ (x.length + m) := by
      rw [hL, h]
      have := w.isLt
      have h1 : qNumOf x + 2 ^ x.length * w.val < 2 ^ x.length * (w.val + 1) := by
        rw [mul_add, mul_one]
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ this)
    rw [ite_eq_left h]
    have hmodL : s.val % 2 ^ (x.length + m) = s.val := Nat.mod_eq_of_lt hlt
    have hdivL : s.val / 2 ^ (x.length + m) = 0 := Nat.div_eq_of_lt hlt
    have hmod : s.val % 2 ^ x.length = qNumOf x := by
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
    have hdiv : s.val / 2 ^ x.length = w.val := by
      rw [h, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hq, zero_add]
    simp [hmodL, hdivL, hmod, hdiv]
  · rw [ite_eq_right h]
    split_ifs with h1 h2 h3 <;> simp only [mul_one, mul_zero]
    exfalso
    apply h
    simp only [Fin.ext_iff] at h1 h2 h3
    have hlt : s.val < 2 ^ (x.length + m) :=
      (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h3
    simp only [Nat.mod_eq_of_lt hlt] at h1 h2
    have key := Nat.mod_add_div s.val (2 ^ x.length)
    rw [h1, h2] at key
    exact key.symm

/-- **Initial-state projector.** For an input $x$, a witness register of $m$ qubits and $a$
ancillas, $E E^\dagger$ for the witness embedding $E$ is the diagonal projector onto the basis
states $x \otimes w \otimes 0$. -/
theorem witnessEmbedding_mul_conjTranspose (x : List Bool) (m a : ℕ) :
    witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ =
      diagonal fun s : Fin (2 ^ (x.length + m + a)) =>
        if ∃ w : Fin (2 ^ m), s.val = qNumOf x + 2 ^ x.length * w.val then 1 else 0 := by
  have he : 0 < 2 ^ x.length := Nat.two_pow_pos _
  ext s s'
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, snd_witnessEmbedding_apply]
  by_cases hss : s = s'
  · subst hss
    rw [diagonal_apply_eq]
    split_ifs with hg
    · obtain ⟨w0, hw0⟩ := hg
      rw [Finset.sum_eq_single w0]
      · simp [hw0]
      · intro w _ hw
        have hne : ¬ s.val = qNumOf x + 2 ^ x.length * w.val := fun hw' =>
          hw (Fin.ext (Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel (hw'.symm.trans hw0))))
        rw [ite_eq_right hne, zero_mul]
      · simp
    · refine Finset.sum_eq_zero fun w _ => ?_
      rw [ite_eq_right fun h => hg ⟨w, h⟩, zero_mul]
  · rw [diagonal_apply_ne _ hss]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : s.val = qNumOf x + 2 ^ x.length * w.val
    · have hne : ¬ s'.val = qNumOf x + 2 ^ x.length * w.val :=
        fun h2 => hss (Fin.ext (h1.trans h2.symm))
      rw [ite_eq_right hne, star_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem snd_diag_form {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ (diagonal d *ᵥ v)).re = ∑ p, (d p).re * ‖v p‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : star (v p) * (d p * v p) = d p * ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, RCLike.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem snd_bitProj_form {N q : ℕ} (c : ZMod 2) (v : Fin (2 ^ N) → ℂ) :
    (star v ⬝ᵥ (embedLocal N ![q] (localOuter ![c] ![c]) *ᵥ v)).re =
      ∑ p : Fin (2 ^ N),
        (if ((qBit q p.val).val : ZMod 2) = c then (1 : ℝ) else 0) * ‖v p‖ ^ 2 := by
  rw [localOuter_self_eq_diagonal, embedLocal_diagonal, snd_diag_form]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : localBits ![q] p.val = ![c] ↔ ((qBit q p.val).val : ZMod 2) = c := by
    constructor
    · intro h
      simpa [localBits] using congrFun h 0
    · intro h
      funext i
      fin_cases i
      simpa [localBits] using h
  simp only [hiff]
  split_ifs <;> simp

-- The input penalty on the system qubits, a sum of bit projectors.
private noncomputable def snd_sysIn (x : List Bool) (m a : ℕ) :
    Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ :=
  ∑ q : Fin x.length, embedLocal (x.length + m + a) ![(q : ℕ)]
      (localOuter ![if x[q] then 0 else 1] ![if x[q] then 0 else 1]) +
    ∑ j ∈ Finset.range a, embedLocal (x.length + m + a) ![x.length + m + j]
      (localOuter ![if false then 0 else 1] ![if false then 0 else 1])

private theorem snd_inputHamiltonian_energy_legalVec {x : List Bool} {m a T : ℕ}
    (f : Fin (T + 1) → Fin (2 ^ (x.length + m + a)) → ℂ) :
    star (legalVec f) ⬝ᵥ (inputHamiltonian x m a T *ᵥ legalVec f) =
      star (f 0) ⬝ᵥ (snd_sysIn x m a *ᵥ f 0) := by
  simp only [inputHamiltonian, snd_sysIn, add_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_sum]
  congr 1
  · exact Finset.sum_congr rfl fun q _ => inputTerm_energy_legalVec (by have := q.isLt; omega) _ f
  · exact Finset.sum_congr rfl fun j hj =>
      inputTerm_energy_legalVec (by rw [Finset.mem_range] at hj; omega) _ f

private theorem snd_sysIn_ge {x : List Bool} {m a : ℕ} (v : Fin (2 ^ (x.length + m + a)) → ℂ) :
    (star v ⬝ᵥ ((1 - witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ) *ᵥ v)).re ≤
      (star v ⬝ᵥ (snd_sysIn x m a *ᵥ v)).re := by
  classical
  rw [witnessEmbedding_mul_conjTranspose, ← diagonal_one, diagonal_sub, snd_diag_form]
  simp only [snd_sysIn, add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum,
    Complex.add_re, Complex.re_sum, snd_bitProj_form]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin x.length))),
    Finset.sum_comm (s := Finset.range a), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hw : 0 ≤ ‖v p‖ ^ 2 := by positivity
  have hF : ∀ q : Fin x.length, 0 ≤
      (if ((qBit (q : ℕ) p.val).val : ZMod 2) = (if x[q] then 0 else 1) then (1 : ℝ) else 0) *
        ‖v p‖ ^ 2 := fun q => mul_nonneg (by split_ifs <;> norm_num) hw
  have hG : ∀ j ∈ Finset.range a, 0 ≤
      (if ((qBit (x.length + m + j) p.val).val : ZMod 2) = (if false then 0 else 1) then (1 : ℝ)
        else 0) * ‖v p‖ ^ 2 := fun j _ => mul_nonneg (by split_ifs <;> norm_num) hw
  by_cases hg : ∃ w : Fin (2 ^ m), p.val = qNumOf x + 2 ^ x.length * w.val
  · simp only [hg, ↓reduceIte, sub_self, Complex.zero_re, zero_mul]
    exact add_nonneg (Finset.sum_nonneg fun q _ => hF q) (Finset.sum_nonneg hG)
  · simp only [hg, ↓reduceIte, sub_zero, Complex.one_re, one_mul]
    have hbad : (∃ q : Fin x.length, qBit q p.val ≠ if x[q] then 1 else 0) ∨
        (∃ j < a, qBit (x.length + m + j) p.val ≠ 0) := by
      by_contra hcon
      apply hg
      refine snd_good_of_bits p (fun q => ?_) (fun j hj => ?_)
      · by_contra hq
        exact hcon (Or.inl ⟨q, hq⟩)
      · by_contra hj'
        exact hcon (Or.inr ⟨j, hj, hj'⟩)
    rcases hbad with ⟨q, hq⟩ | ⟨j, hj, hj'⟩
    · have h1 := Finset.single_le_sum (fun q _ => hF q) (Finset.mem_univ q)
      rw [ite_eq_left (snd_wrong_bit hq), one_mul] at h1
      linarith [Finset.sum_nonneg hG]
    · have hj'' : qBit (x.length + m + j) p.val ≠ if false then 1 else 0 := by simpa using hj'
      have h1 := Finset.single_le_sum hG (Finset.mem_range.mpr hj)
      rw [ite_eq_left (snd_wrong_bit hj''), one_mul] at h1
      linarith [Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hF q]

end Input

/-! ## The rejection projector and the acceptance operator -/

section Accept

private theorem snd_psd_re {n : Type*} [Fintype n] {M : Matrix n n ℂ} (h : M.PosSemidef)
    (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re :=
  (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1

private theorem snd_adj' {l n : Type*} [Fintype l] [Fintype n] (U : Matrix l n ℂ) (u : n → ℂ)
    (w : l → ℂ) :
    star u ⬝ᵥ (Uᴴ *ᵥ w) = star (U *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem snd_acceptProjector_idem (N : ℕ) :
    acceptProjector N * acceptProjector N = acceptProjector N := by
  unfold acceptProjector
  rw [diagonal_mul_diagonal]
  congr 1
  funext s
  split_ifs <;> simp

-- The rejection projector `U† (1 - Π) U` of a circuit.
private noncomputable def snd_rej (N : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (circuitMatrix N gs)ᴴ * (1 - acceptProjector N) * circuitMatrix N gs

private theorem snd_rej_props {N : ℕ} {gs : List QGate} (hgs : ∀ g ∈ gs, QGateWellFormed N g) :
    (snd_rej N gs).IsHermitian ∧ snd_rej N gs * snd_rej N gs = snd_rej N gs ∧
      1 - snd_rej N gs = (circuitMatrix N gs)ᴴ * acceptProjector N * circuitMatrix N gs := by
  have hU := circuitMatrix_mem_unitaryGroup hgs
  set U := circuitMatrix N gs with hUdef
  have hUU : Uᴴ * U = 1 := by
    have h := hU
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
    exact h
  have hUU' : U * Uᴴ = 1 := by
    have h := hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h
    exact h
  set M := 1 - acceptProjector N with hMdef
  have hM : M.IsHermitian := (one_sub_acceptProjector_posSemidef N).isHermitian
  have hMM : M * M = M := snd_one_sub_idem (snd_acceptProjector_idem N)
  refine ⟨?_, ?_, ?_⟩
  · unfold snd_rej IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  · unfold snd_rej
    calc Uᴴ * M * U * (Uᴴ * M * U) = Uᴴ * (M * (U * Uᴴ) * M) * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * M * U := by rw [hUU', Matrix.mul_one, hMM]
  · change 1 - Uᴴ * M * U = Uᴴ * acceptProjector N * U
    rw [hMdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, sub_sub_cancel]

private theorem snd_sound_transfer {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ,
      (star ψ ⬝ᵥ (acceptOp x m a gs *ᵥ ψ)).re ≤ s * (star ψ ⬝ᵥ ψ).re)
    (ξ : Fin (2 ^ (x.length + m + a)) → ℂ) :
    (star ((1 - snd_rej (x.length + m + a) gs) *ᵥ
        ((witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ) *ᵥ ξ)) ⬝ᵥ
      ((1 - snd_rej (x.length + m + a) gs) *ᵥ
        ((witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ) *ᵥ ξ))).re ≤
      s * (star ((witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ) *ᵥ ξ) ⬝ᵥ
        ((witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ) *ᵥ ξ)).re := by
  have hU := circuitMatrix_mem_unitaryGroup hgs
  rw [(snd_rej_props hgs).2.2]
  set U := circuitMatrix (x.length + m + a) gs with hUdef
  set E := witnessEmbedding x m a with hEdef
  set Pi := acceptProjector (x.length + m + a) with hPidef
  have hUs : Uᴴ ∈ Matrix.unitaryGroup (Fin (2 ^ (x.length + m + a))) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  set η := Eᴴ *ᵥ ξ with hηdef
  have hQξ : (E * Eᴴ) *ᵥ ξ = E *ᵥ η := (mulVec_mulVec _ _ _).symm
  rw [hQξ]
  have h1 : (Uᴴ * Pi * U) *ᵥ (E *ᵥ η) = Uᴴ *ᵥ (Pi *ᵥ ((U * E) *ᵥ η)) := by
    simp only [← mulVec_mulVec]
  have h2 : star η ⬝ᵥ (acceptOp x m a gs *ᵥ η) =
      star ((U * E) *ᵥ η) ⬝ᵥ (Pi *ᵥ ((U * E) *ᵥ η)) := by
    have : acceptOp x m a gs *ᵥ η = (U * E)ᴴ *ᵥ (Pi *ᵥ ((U * E) *ᵥ η)) := by
      unfold acceptOp
      simp only [← mulVec_mulVec]
      rfl
    rw [this, snd_adj']
  have h3 : star (E *ᵥ η) ⬝ᵥ (E *ᵥ η) = star η ⬝ᵥ η := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, witnessEmbedding_conjTranspose_mul_self,
      one_mulVec]
  rw [h1, star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup hUs,
    snd_proj_form (acceptProjector_posSemidef _).isHermitian (snd_acceptProjector_idem _), ← h2,
    h3]
  exact hsound η

end Accept

/-! ## Soundness -/

section Main

variable {x : List Bool} {m a : ℕ} {gs : List QGate}

/-- **Soundness of the Feynman–Kitaev construction, quadratic-form version.** For a verifier with
$T \ge 1$ gates well-formed on $N = |x| + m + a$ qubits whose acceptance operator $Q_x$ satisfies
$\langle \psi, Q_x \psi\rangle \le s \|\psi\|^2$ for every witness vector $\psi$, every vector
$\varphi$ on the $N$ system qubits followed by the $T$ clock qubits satisfies
$\frac{1 - \sqrt{s}}{4 (T + 1)^3} \|\varphi\|^2 \le \langle \varphi, H \varphi\rangle$ for the
Feynman–Kitaev Hamiltonian $H$.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4. -/
theorem fkHamiltonian_energy_ge_of_acceptOp_le
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ,
      (star ψ ⬝ᵥ (acceptOp x m a gs *ᵥ ψ)).re ≤ s * (star ψ ⬝ᵥ ψ).re)
    (φ : Fin (2 ^ (x.length + m + a + gs.length)) → ℂ) :
    (1 - Real.sqrt s) / (4 * ((gs.length : ℝ) + 1) ^ 3) * (star φ ⬝ᵥ φ).re ≤
      (star φ ⬝ᵥ (fkHamiltonian x m a gs *ᵥ φ)).re := by
  have hN : 1 ≤ x.length + m + a := by
    have := (hgs _ (List.getElem_mem (show 0 < gs.length by omega))).2.1
    omega
  have hs : 0 ≤ s := by
    have h := hsound (Pi.single 0 1)
    have h1 : (star (Pi.single (0 : Fin (2 ^ m)) (1 : ℂ)) ⬝ᵥ Pi.single 0 1).re = 1 := by simp
    have h2 := snd_psd_re (acceptOp_posSemidef x m a gs) (Pi.single (0 : Fin (2 ^ m)) (1 : ℂ))
    rw [h1, mul_one] at h
    linarith
  have hH := (fkHamiltonian_posSemidef hgs hT).isHermitian
  rw [star_dotProduct_mulVec_eq_legal_add_illegal hH (fkHamiltonian_preservesLegal hgs) φ,
    star_dotProduct_self_eq_legal_add_illegal φ, Complex.add_re, Complex.add_re]
  set L := legalVec (clockSlice φ) with hLdef
  set I := φ - L with hIdef
  set ε := (1 - Real.sqrt s) / (4 * ((gs.length : ℝ) + 1) ^ 3) with hεdef
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    have := Real.sqrt_nonneg s
    have : (1 : ℝ) ≤ ((gs.length : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have hI0 : 0 ≤ (star I ⬝ᵥ I).re := snd_nrm_nonneg I
  have hill : (star I ⬝ᵥ I).re ≤ (star I ⬝ᵥ (fkHamiltonian x m a gs *ᵥ I)).re := by
    have hc := clockHamiltonian_energy_ge_of_illegal I
      (fun s hs => sub_legalVec_clockSlice_apply_eq_zero φ hs)
    unfold fkHamiltonian
    simp only [add_mulVec, dotProduct_add, Complex.add_re]
    have h1 := snd_psd_re (inputHamiltonian_posSemidef x m a hT) I
    have h2 := snd_psd_re (outputHamiltonian_posSemidef hN hT) I
    have h3 := snd_psd_re (propHamiltonian_posSemidef hgs) I
    linarith
  set y : Fin (gs.length + 1) → Fin (2 ^ (x.length + m + a)) → ℂ :=
    fun t => (circuitMatrix (x.length + m + a) (gs.take t))ᴴ *ᵥ clockSlice φ t with hydef
  have hL' : L = historyVec (x.length + m + a) gs y := legalVec_clockSlice_eq_historyVec hgs φ
  have hU0 : circuitMatrix (x.length + m + a) (gs.take ((0 : Fin (gs.length + 1)) : ℕ)) = 1 := by
    simp [circuitMatrix]
  have hin :
      (star (y 0) ⬝ᵥ ((1 - witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ) *ᵥ y 0)).re ≤
      (star (historyVec (x.length + m + a) gs y) ⬝ᵥ
        (inputHamiltonian x m a gs.length *ᵥ historyVec (x.length + m + a) gs y)).re := by
    rw [historyVec, snd_inputHamiltonian_energy_legalVec]
    rw [hU0, one_mulVec]
    exact snd_sysIn_ge _
  have hout : (star (historyVec (x.length + m + a) gs y) ⬝ᵥ
      (outputHamiltonian (x.length + m + a) gs.length *ᵥ historyVec (x.length + m + a) gs y)).re =
      (star (y (Fin.last gs.length)) ⬝ᵥ
        (snd_rej (x.length + m + a) gs *ᵥ y (Fin.last gs.length))).re := by
    rw [historyVec, outputHamiltonian_energy_legalVec hN hT]
    rw [Fin.val_last, List.take_length, snd_rej, ← mulVec_mulVec, ← mulVec_mulVec, snd_adj']
  have hclock : star (historyVec (x.length + m + a) gs y) ⬝ᵥ
      (clockHamiltonian (x.length + m + a) gs.length *ᵥ
        historyVec (x.length + m + a) gs y) = 0 := by
    rw [historyVec, clockHamiltonian_mulVec_legalVec, dotProduct_zero]
  have hprop : (star (historyVec (x.length + m + a) gs y) ⬝ᵥ
      (propHamiltonian (x.length + m + a) gs *ᵥ historyVec (x.length + m + a) gs y)).re =
      1 / 2 * ∑ t : Fin gs.length,
        (star (y t.succ - y t.castSucc) ⬝ᵥ (y t.succ - y t.castSucc)).re := by
    rw [propHamiltonian_energy_historyVec hgs, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  have hnorm : (star (historyVec (x.length + m + a) gs y) ⬝ᵥ
      historyVec (x.length + m + a) gs y).re = ∑ t, (star (y t) ⬝ᵥ y t).re := by
    rw [star_historyVec_dotProduct_self hgs, Complex.re_sum]
  have hE := witnessEmbedding_conjTranspose_mul_self x m a
  have hQQ : witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ *
      (witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ) =
      witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (witnessEmbedding x m a)ᴴ, hE, Matrix.one_mul]
  have hred := snd_reduced_bound hT (isHermitian_mul_conjTranspose_self _) hQQ
    (snd_rej_props hgs).1 (snd_rej_props hgs).2.1 hs (snd_sound_transfer hgs hsound) y
  have hleg : ε * (star L ⬝ᵥ L).re ≤ (star L ⬝ᵥ (fkHamiltonian x m a gs *ᵥ L)).re := by
    rw [hL', hnorm]
    unfold fkHamiltonian
    simp only [add_mulVec, dotProduct_add, Complex.add_re]
    rw [hclock, Complex.zero_re, hout, hprop]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hε1 hI0]

/-- **Acceptance bounds as a quadratic form.** If every unit witness is accepted with probability
at most $s$, then $\langle \psi, Q_x \psi\rangle \le s \|\psi\|^2$ for every witness vector
$\psi$, where $Q_x$ is the acceptance operator. -/
theorem acceptOp_form_le_of_acceptProb_le
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ s)
    (ψ : Fin (2 ^ m) → ℂ) :
    (star ψ ⬝ᵥ (acceptOp x m a gs *ᵥ ψ)).re ≤ s * (star ψ ⬝ᵥ ψ).re := by
  have hform : ∀ χ : Fin (2 ^ m) → ℂ,
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a χ)) =
        (star χ ⬝ᵥ (acceptOp x m a gs *ᵥ χ)).re :=
    fun χ => acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs χ
  have hn0 : 0 ≤ (star ψ ⬝ᵥ ψ).re := snd_nrm_nonneg ψ
  rcases hn0.eq_or_lt with h0 | hpos
  · have hψ : ψ = 0 := by
      funext i
      have hsum : ∑ j, ‖ψ j‖ ^ 2 = 0 := by
        rw [← re_star_dotProduct_self_eq_sum_sq]
        exact h0.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hsum i
        (Finset.mem_univ _)
      simpa using this
    simp [hψ]
  · set n := (star ψ ⬝ᵥ ψ).re with hndef
    set r : ℝ := (Real.sqrt n)⁻¹ with hrdef
    have hr2 : r ^ 2 * n = 1 := by
      rw [hrdef, inv_pow, Real.sq_sqrt hn0]
      field_simp
    have hscale : ∀ M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ,
        star ((r : ℂ) • ψ) ⬝ᵥ (M *ᵥ ((r : ℂ) • ψ)) = ((r ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ (M *ᵥ ψ)) := by
      intro M
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    have hunit : sqNorm ((r : ℂ) • ψ) = 1 := by
      rw [sqNorm_eq_re_star_dotProduct]
      have := hscale 1
      simp only [one_mulVec] at this
      rw [this, Complex.re_ofReal_mul, ← hndef, hr2]
    have h := hsound _ hunit
    rw [hform, hscale, Complex.re_ofReal_mul] at h
    have e : (star ψ ⬝ᵥ (acceptOp x m a gs *ᵥ ψ)).re =
        n * (r ^ 2 * (star ψ ⬝ᵥ (acceptOp x m a gs *ᵥ ψ)).re) := by
      rw [← mul_assoc, mul_comm n (r ^ 2), hr2, one_mul]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

/-- **Soundness of the Feynman–Kitaev construction.** For a verifier with $T \ge 1$ gates
well-formed on $N = |x| + m + a$ qubits that accepts every unit witness with probability at most
$s$, every unit vector $\varphi$ on the $N$ system qubits followed by the $T$ clock qubits has
energy at least $(1 - \sqrt{s}) / (4 (T + 1)^3)$ under the Feynman–Kitaev Hamiltonian.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4. -/
theorem fkHamiltonian_soundness
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ s)
    {φ : Fin (2 ^ (x.length + m + a + gs.length)) → ℂ} (hφ : sqNorm φ = 1) :
    (1 - Real.sqrt s) / (4 * ((gs.length : ℝ) + 1) ^ 3) ≤
      (star φ ⬝ᵥ (fkHamiltonian x m a gs *ᵥ φ)).re := by
  have h := fkHamiltonian_energy_ge_of_acceptOp_le hgs hT
    (acceptOp_form_le_of_acceptProb_le hgs hsound) φ
  rwa [← sqNorm_eq_re_star_dotProduct, hφ, mul_one] at h

/-- **Ground energy of the Feynman–Kitaev Hamiltonian on no-instances.** Under the hypotheses of
soundness, the ground energy of the Feynman–Kitaev Hamiltonian is at least
$(1 - \sqrt{s}) / (4 (T + 1)^3)$.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4. -/
theorem groundEnergy_fkHamiltonian_ge
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ s) :
    (1 - Real.sqrt s) / (4 * ((gs.length : ℝ) + 1) ^ 3) ≤
      groundEnergy (fkHamiltonian x m a gs) (fkHamiltonian_posSemidef hgs hT).isHermitian := by
  obtain ⟨φ, hφ, he⟩ :=
    exists_sqNorm_eq_one_re_star_dotProduct_eq (fkHamiltonian_posSemidef hgs hT).isHermitian
  rw [← he]
  exact fkHamiltonian_soundness hgs hT hsound hφ

private theorem snd_s_nonneg {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ s) : 0 ≤ s := by
  have hunit : sqNorm (Pi.single (0 : Fin (2 ^ m)) (1 : ℂ)) = 1 := by
    rw [sqNorm_eq_re_star_dotProduct]
    simp
  exact (acceptProb_nonneg _).trans (hsound _ hunit)

private theorem snd_rat_le {s D : ℝ} (hs : 0 ≤ s) (hD : 0 < D) :
    (1 - s) / (8 * D) ≤ (1 - Real.sqrt s) / (4 * D) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := Real.sq_sqrt hs
  nlinarith [mul_nonneg hD.le (sq_nonneg (Real.sqrt s - 1)), Real.sqrt_nonneg s]

/-- **Soundness with a rational bound.** Under the hypotheses of soundness, every unit vector has
energy at least $(1 - s) / (8 (T + 1)^3)$ under the Feynman–Kitaev Hamiltonian. -/
theorem fkHamiltonian_soundness_of_le
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ s)
    {φ : Fin (2 ^ (x.length + m + a + gs.length)) → ℂ} (hφ : sqNorm φ = 1) :
    (1 - s) / (8 * ((gs.length : ℝ) + 1) ^ 3) ≤
      (star φ ⬝ᵥ (fkHamiltonian x m a gs *ᵥ φ)).re :=
  (snd_rat_le (snd_s_nonneg hsound) (by positivity)).trans
    (fkHamiltonian_soundness hgs hT hsound hφ)

/-- **Ground energy with a rational bound.** Under the hypotheses of soundness, the ground energy
of the Feynman–Kitaev Hamiltonian is at least $(1 - s) / (8 (T + 1)^3)$. -/
theorem groundEnergy_fkHamiltonian_ge_of_le
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hT : 1 ≤ gs.length) {s : ℝ}
    (hsound : ∀ ψ : Fin (2 ^ m) → ℂ, sqNorm ψ = 1 →
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a ψ)) ≤ s) :
    (1 - s) / (8 * ((gs.length : ℝ) + 1) ^ 3) ≤
      groundEnergy (fkHamiltonian x m a gs) (fkHamiltonian_posSemidef hgs hT).isHermitian :=
  (snd_rat_le (snd_s_nonneg hsound) (by positivity)).trans
    (groundEnergy_fkHamiltonian_ge hgs hT hsound)

end Main

end Cslib.Complexity.Classes.QMA.FeynmanKitaev
