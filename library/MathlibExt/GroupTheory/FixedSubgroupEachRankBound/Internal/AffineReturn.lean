/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.Dynamics.FiniteTransformationPowers
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Balls
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.OrbitReturn
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.PeriodicPoints

/-!
# Affine orbits returning to a ball

Let `φ` be an automorphism of a free group of finite rank, and let `τ` and `τ'` be orbits of a
self-map of a finite set. A sequence `r (t + 1) = (w (τ t))⁻¹ * φ (r t) * w (τ' t)` stays in an
explicit ball between two times at which it lies in the ball of radius `B`. The radius depends on
the rank, on `B` and on a bound for the size of the finite set and for the lengths of the
coefficients `w i` and of the images of the generators under `φ` and its inverse.
-/

namespace MetaMathlibExt.FreeGroupOrbit.Internal

open FreeGroup MetaMathlibExt.FreeGroupBall.Internal

variable {n : ℕ}

private abbrev Fg (n : ℕ) := FreeGroup (Fin n)

section Extension

-- The free group of rank `n` inside the free group of rank `n + 2`.
private def emb (n : ℕ) : Fg n →* Fg (n + 2) := FreeGroup.map (Fin.castAdd 2)

private theorem emb_injective (n : ℕ) : Function.Injective (emb n) :=
  FreeGroup.map_injective (Fin.castAdd_injective n 2)

private def newGen (n : ℕ) (k : Fin 2) : Fg (n + 2) := of (Fin.natAdd n k)

private def extHom (Φ : Fg n →* Fg n) (W : Fin 2 → Fg n) : Fg (n + 2) →* Fg (n + 2) :=
  FreeGroup.lift (Fin.addCases (fun i => emb n (Φ (of i))) fun k => emb n (W k) * newGen n k)

private theorem extHom_emb (Φ : Fg n →* Fg n) (W : Fin 2 → Fg n) (x : Fg n) :
    extHom Φ W (emb n x) = emb n (Φ x) := by
  have : (extHom Φ W).comp (emb n) = (emb n).comp Φ := by
    ext i
    simp [extHom, emb]
  exact congrArg (fun f : Fg n →* Fg (n + 2) => f x) this

private theorem extHom_new (Φ : Fg n →* Fg n) (W : Fin 2 → Fg n) (k : Fin 2) :
    extHom Φ W (newGen n k) = emb n (W k) * newGen n k := by
  simp [extHom, newGen]

private theorem ext_hom {f g : Fg (n + 2) →* Fg (n + 2)} (h1 : ∀ x, f (emb n x) = g (emb n x))
    (h2 : ∀ k, f (newGen n k) = g (newGen n k)) : f = g := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · have := h1 (of i)
    simpa [emb] using this
  · exact h2 k

-- The automorphism of the free group of rank `n + 2` that extends `Φ` and multiplies the new
-- generators by the elements `W k`.
private def ext (Φ : MulAut (Fg n)) (W : Fin 2 → Fg n) : MulAut (Fg (n + 2)) :=
  MonoidHom.toMulEquiv (extHom Φ.toMonoidHom W)
    (extHom Φ.symm.toMonoidHom fun k => (Φ.symm (W k))⁻¹)
    (ext_hom (fun x => by
      rw [MonoidHom.comp_apply, extHom_emb, extHom_emb]
      change emb n (Φ.symm (Φ x)) = _
      rw [Φ.symm_apply_apply]; rfl)
      (fun k => by
        rw [MonoidHom.comp_apply, extHom_new, _root_.map_mul, extHom_emb, extHom_new,
          _root_.map_inv]
        change emb n (Φ.symm (W k)) * ((emb n (Φ.symm (W k)))⁻¹ * newGen n k) = _
        rw [mul_inv_cancel_left]; rfl))
    (ext_hom (fun x => by
      rw [MonoidHom.comp_apply, extHom_emb, extHom_emb]
      change emb n (Φ (Φ.symm x)) = _
      rw [Φ.apply_symm_apply]; rfl)
      (fun k => by
        rw [MonoidHom.comp_apply, extHom_new, _root_.map_mul, extHom_emb, extHom_new,
          _root_.map_inv, _root_.map_inv]
        change (emb n (Φ (Φ.symm (W k))))⁻¹ * (emb n (W k) * newGen n k) = _
        rw [Φ.apply_symm_apply, inv_mul_cancel_left]; rfl))

private theorem ext_apply (Φ : MulAut (Fg n)) (W : Fin 2 → Fg n) (x : Fg (n + 2)) :
    ext Φ W x = extHom Φ.toMonoidHom W x := rfl

private theorem norm_emb_le (x : Fg n) : (emb n x).norm ≤ x.norm := by
  have := norm_hom_le (emb n) (A := 1) (fun i => by simp [emb]) x
  rwa [one_mul] at this

-- The element that stands for `x` in the larger group. By `ext_lift'`, affine orbits become orbits
-- of the automorphisms `ext Φ W`.
private def lift' (x : Fg n) : Fg (n + 2) := (newGen n 0)⁻¹ * emb n x * newGen n 1

private theorem lift'_injective : Function.Injective (lift' (n := n)) := by
  intro x y h
  exact emb_injective n (mul_left_cancel (mul_right_cancel h))

private theorem norm_lift'_le (x : Fg n) : (lift' x).norm ≤ x.norm + 2 := by
  have h1 : (newGen n 0).norm = 1 := by simp [newGen]
  have h2 : (newGen n 1).norm = 1 := by simp [newGen]
  have h3 := FreeGroup.norm_mul_le ((newGen n 0)⁻¹ * emb n x) (newGen n 1)
  have h4 := FreeGroup.norm_mul_le (newGen n 0)⁻¹ (emb n x)
  have h5 := norm_emb_le x
  rw [norm_inv_eq] at h4
  unfold lift'
  omega

private theorem ext_lift' (Φ : MulAut (Fg n)) (W : Fin 2 → Fg n) (x : Fg n) :
    ext Φ W (lift' x) = lift' ((W 0)⁻¹ * Φ x * W 1) := by
  rw [ext_apply, lift', lift', _root_.map_mul, _root_.map_mul, _root_.map_inv, extHom_emb,
    extHom_new, extHom_new, _root_.map_mul, _root_.map_mul, _root_.map_inv]
  change (emb n (W 0) * newGen n 0)⁻¹ * emb n (Φ x) * (emb n (W 1) * newGen n 1) = _
  group

private theorem norm_ext_le {Φ : MulAut (Fg n)} {W : Fin 2 → Fg n} {A : ℕ}
    (hΦ : ∀ i, (Φ (of i)).norm ≤ A) (hW : ∀ k, (W k).norm ≤ A) (i : Fin (n + 2)) :
    (ext Φ W (of i)).norm ≤ A + 1 := by
  rw [ext_apply]
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · have h1 : (of (Fin.castAdd 2 i) : Fg (n + 2)) = emb n (of i) := by simp [emb]
    rw [h1, extHom_emb]
    exact (norm_emb_le _).trans ((hΦ i).trans (Nat.le_succ _))
  · change (extHom Φ.toMonoidHom W (newGen n k)).norm ≤ A + 1
    rw [extHom_new]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    have h2 : (newGen n k).norm = 1 := by simp [newGen]
    have := norm_emb_le (W k)
    have := hW k
    omega

end Extension

/-- The radius of a ball in which affine orbits stay between two visits to the ball of radius `B`,
if `N` bounds their data as in `affine_return`. -/
public def affineBound (n N B : ℕ) : ℕ :=
  (N + 2) ^ (N + N.factorial + (orbitReturnBound (n + 2) ((N + 1) ^ N.factorial + 1)
    ((N + 2) ^ (N + N.factorial) * (B + (2 * N + 2)) + 2) + (3 ^ (n + 2)).factorial) *
      N.factorial) * (B + (2 * N + 2))

-- The bound for affine orbits is primitive recursive.
public theorem primrec_affineBound (n : ℕ) : Primrec₂ (affineBound n) := by
  have hN : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hB : Primrec fun q : ℕ × ℕ => q.2 := Primrec.snd
  have hf : Primrec fun q : ℕ × ℕ => q.1.factorial := primrec_factorial.comp hN
  have h2 : Primrec fun q : ℕ × ℕ => q.1 + 2 := Primrec.nat_add.comp hN (Primrec.const 2)
  have hc : Primrec fun q : ℕ × ℕ => q.2 + (2 * q.1 + 2) :=
    Primrec.nat_add.comp hB (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
      (Primrec.const 2))
  have h1 : Primrec fun q : ℕ × ℕ => (q.1 + 1) ^ q.1.factorial + 1 :=
    Primrec.succ.comp (primrec₂_pow.comp (Primrec.succ.comp hN) hf)
  have h3 : Primrec fun q : ℕ × ℕ =>
      (q.1 + 2) ^ (q.1 + q.1.factorial) * (q.2 + (2 * q.1 + 2)) + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (primrec₂_pow.comp h2 (Primrec.nat_add.comp hN hf))
      hc) (Primrec.const 2)
  have h4 : Primrec fun q : ℕ × ℕ => orbitReturnBound (n + 2) ((q.1 + 1) ^ q.1.factorial + 1)
      ((q.1 + 2) ^ (q.1 + q.1.factorial) * (q.2 + (2 * q.1 + 2)) + 2) + (3 ^ (n + 2)).factorial :=
    Primrec.nat_add.comp ((primrec_orbitReturnBound (n + 2)).comp h1 h3) (Primrec.const _)
  exact (Primrec.nat_mul.comp (primrec₂_pow.comp h2 (Primrec.nat_add.comp
    (Primrec.nat_add.comp hN hf) (Primrec.nat_mul.comp h4 hf))) hc).to₂

section Affine

variable {ι : Type*} {φ : MulAut (Fg n)} {w : ι → Fg n} {δ : ι → ι} {N m : ℕ}
  {r : ℕ → Fg n} {τ τ' : ℕ → ι}

private theorem step_le (hφ : ∀ i, (φ (of i)).norm ≤ N) (hφ' : ∀ i, (φ.symm (of i)).norm ≤ N)
    (hw : ∀ i, (w i).norm ≤ N) {x y : Fg n} {i j : ι} (h : y = (w i)⁻¹ * φ x * w j) :
    y.norm + (2 * N + 2) ≤ (N + 2) * (x.norm + (2 * N + 2)) ∧
      x.norm + (2 * N + 2) ≤ (N + 2) * (y.norm + (2 * N + 2)) := by
  have h1 : (φ x).norm ≤ N * x.norm := norm_hom_le φ.toMonoidHom hφ x
  have h2 : (φ.symm (w i * y * (w j)⁻¹)).norm ≤ N * (w i * y * (w j)⁻¹).norm :=
    norm_hom_le φ.symm.toMonoidHom hφ' _
  have h3 : φ.symm (w i * y * (w j)⁻¹) = x := by
    rw [h]
    have : w i * ((w i)⁻¹ * φ x * w j) * (w j)⁻¹ = φ x := by group
    rw [this, φ.symm_apply_apply]
  rw [h3] at h2
  have h4 := FreeGroup.norm_mul_le ((w i)⁻¹ * φ x) (w j)
  have h5 := FreeGroup.norm_mul_le (w i)⁻¹ (φ x)
  have h6 := FreeGroup.norm_mul_le (w i * y) (w j)⁻¹
  have h7 := FreeGroup.norm_mul_le (w i) y
  rw [norm_inv_eq] at h5 h6
  have hi := hw i
  have hj := hw j
  rw [← h] at h4
  constructor
  · nlinarith
  · have h8 : N * (w i * y * (w j)⁻¹).norm ≤ N * (y.norm + 2 * N) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

private theorem steps_le (hφ : ∀ i, (φ (of i)).norm ≤ N) (hφ' : ∀ i, (φ.symm (of i)).norm ≤ N)
    (hw : ∀ i, (w i).norm ≤ N) (hr : ∀ t < m, r (t + 1) = (w (τ t))⁻¹ * φ (r t) * w (τ' t))
    (t k : ℕ) (hk : t + k ≤ m) :
    (r (t + k)).norm + (2 * N + 2) ≤ (N + 2) ^ k * ((r t).norm + (2 * N + 2)) ∧
      (r t).norm + (2 * N + 2) ≤ (N + 2) ^ k * ((r (t + k)).norm + (2 * N + 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := step_le hφ hφ' hw (hr (t + k) (by omega))
    constructor
    · refine h3.trans ?_
      rw [pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine h2.trans ?_
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ h4

-- The translation part of `k` steps.
private def trans (φ : MulAut (Fg n)) (w : ι → Fg n) (τ : ℕ → ι) (t : ℕ) : ℕ → Fg n
  | 0 => 1
  | k + 1 => φ (trans φ w τ t k) * w (τ (t + k))

private theorem r_add (hr : ∀ t < m, r (t + 1) = (w (τ t))⁻¹ * φ (r t) * w (τ' t)) (t k : ℕ)
    (hk : t + k ≤ m) :
    r (t + k) = (trans φ w τ t k)⁻¹ * (φ ^ k) (r t) * trans φ w τ' t k := by
  induction k with
  | zero => simp [trans]
  | succ k ih =>
    have h1 : (φ ^ (k + 1)) (r t) = φ ((φ ^ k) (r t)) := by rw [pow_succ']; rfl
    rw [← add_assoc, hr _ (by omega), ih (by omega), trans, trans, h1]
    simp only [_root_.map_mul, _root_.map_inv]
    group

private theorem norm_trans_le (hφ : ∀ i, (φ (of i)).norm ≤ N) (hw : ∀ i, (w i).norm ≤ N)
    (t k : ℕ) : (trans φ w τ t k).norm + 1 ≤ (N + 1) ^ k := by
  induction k with
  | zero => simp [trans]
  | succ k ih =>
    have h1 : (φ (trans φ w τ t k)).norm ≤ N * (trans φ w τ t k).norm :=
      norm_hom_le φ.toMonoidHom hφ _
    have h2 := FreeGroup.norm_mul_le (φ (trans φ w τ t k)) (w (τ (t + k)))
    have h3 := hw (τ (t + k))
    rw [trans, pow_succ']
    have h4 := Nat.mul_le_mul_left (N + 1) ih
    nlinarith

private theorem trans_congr {t t' : ℕ} (h : ∀ k, τ (t + k) = τ (t' + k)) (k : ℕ) :
    trans φ w τ t k = trans φ w τ t' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trans, trans, ih, h]

-- From the time `N` on, an orbit of a self-map of a set with at most `N` elements has period `N!`.
public theorem eventually_periodic {ι : Type*} {δ : ι → ι} {N : ℕ} {τ : ℕ → ι} [Fintype ι]
    (hι : Fintype.card ι ≤ N)
    (hτ : ∀ t, τ (t + 1) = δ (τ t)) {t : ℕ} (ht : N ≤ t) (l : ℕ) :
    τ (t + l * N.factorial) = τ t := by
  have h1 : ∀ s k, τ (s + k) = δ^[k] (τ s) := by
    intro s k
    induction k with
    | zero => rfl
    | succ k ih => rw [← add_assoc, hτ, ih, Function.iterate_succ_apply']
  have h2 : τ t ∈ Function.periodicPts δ := by
    have h3 := Function.iterate_card_mem_periodicPts δ (τ (t - Fintype.card ι))
    rwa [← h1, Nat.sub_add_cancel (hι.trans ht)] at h3
  rw [h1]
  exact (Function.isPeriodicPt_factorial_card_of_mem_periodicPts h2).trans_dvd
    ((Nat.factorial_dvd_factorial hι).mul_left l)

-- Let `N` bound the lengths of the images of the generators under `φ` and its inverse, the lengths
-- of the coefficients `w i`, and the number of indices `i`. If an affine orbit lies in the ball of
-- radius `B` at the times `0` and `m`, it lies in the ball of radius `affineBound n N B` at all
-- times in between.
public theorem affine_return {ι : Type*} [Fintype ι] {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)}
    {w : ι → FreeGroup (Fin n)} {δ : ι → ι} {N m B : ℕ} {r : ℕ → FreeGroup (Fin n)}
    {τ τ' : ℕ → ι} (hφ : ∀ i, (φ (of i)).norm ≤ N) (hφ' : ∀ i, (φ.symm (of i)).norm ≤ N)
    (hw : ∀ i, (w i).norm ≤ N) (hι : Fintype.card ι ≤ N)
    (hr : ∀ t < m, r (t + 1) = (w (τ t))⁻¹ * φ (r t) * w (τ' t))
    (hτ : ∀ t, τ (t + 1) = δ (τ t)) (hτ' : ∀ t, τ' (t + 1) = δ (τ' t))
    (h0 : (r 0).norm ≤ B) (hm : (r m).norm ≤ B) {t : ℕ} (ht : t ≤ m) :
    (r t).norm ≤ affineBound n N B := by
  set P := N.factorial with hP
  have hP0 : 0 < P := Nat.factorial_pos N
  set K := (3 ^ (n + 2)).factorial with hK
  have hK0 : 0 < K := Nat.factorial_pos _
  set c := 2 * N + 2 with hc
  set A := (N + 1) ^ P + 1 with hA
  set R := (N + 2) ^ (N + P) * (B + c) + 2 with hR
  set k := orbitReturnBound (n + 2) A R with hk
  have hG : ∀ {a b : ℕ}, a ≤ b → (N + 2) ^ a * (B + c) ≤ (N + 2) ^ b * (B + c) := fun h =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)
  have hfin : ∀ j ≤ N + P + (k + K) * P, (r t).norm + c ≤ (N + 2) ^ j * (B + c) →
      (r t).norm ≤ affineBound n N B := by
    intro j hj h
    have h1 : affineBound n N B = (N + 2) ^ (N + P + (k + K) * P) * (B + c) := rfl
    rw [h1]
    exact (Nat.le_add_right _ _).trans (h.trans (hG hj))
  have h0' : ∀ s ≤ m, (r s).norm + c ≤ (N + 2) ^ s * (B + c) := by
    intro s hs
    have := (steps_le hφ hφ' hw hr 0 s (by omega)).1
    rw [zero_add] at this
    exact this.trans (Nat.mul_le_mul_left _ (by omega))
  rcases Nat.lt_or_ge t N with htN | htN
  · exact hfin t (by omega) (h0' t ht)
  -- the arithmetic progression through `t`
  set t₀ := N + (t - N) % P with ht₀
  set l := (t - N) / P with hl
  have htl : t₀ + l * P = t := by
    have := Nat.div_add_mod (t - N) P
    rw [mul_comm, ← hl] at this; omega
  have hmod := Nat.mod_lt (t - N) hP0
  set L := (m - t₀) / P with hL
  have ht₀m : t₀ ≤ m := by omega
  have hLm := Nat.div_add_mod (m - t₀) P
  have hLmod := Nat.mod_lt (m - t₀) hP0
  rw [mul_comm, ← hL] at hLm
  have hlL : l ≤ L := (Nat.le_div_iff_mul_le hP0).2 (by omega)
  let W : Fin 2 → Fg n := ![trans φ w τ t₀ P, trans φ w τ' t₀ P]
  let ψ := ext (φ ^ P) W
  have hstep : ∀ j, j < L → ψ (lift' (r (t₀ + j * P))) = lift' (r (t₀ + (j + 1) * P)) := by
    intro j hj
    have h1 : t₀ + j * P + P ≤ m := by
      have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at this; omega
    have h2 := r_add hr (t₀ + j * P) P h1
    have h3 : ∀ {σ : ℕ → ι}, (∀ t, σ (t + 1) = δ (σ t)) →
        trans φ w σ (t₀ + j * P) P = trans φ w σ t₀ P := by
      intro σ hσ
      refine trans_congr (fun k => ?_) P
      rw [show t₀ + j * P + k = t₀ + k + j * P by omega]
      exact eventually_periodic hι hσ (by omega) j
    rw [h3 hτ, h3 hτ'] at h2
    rw [show t₀ + (j + 1) * P = t₀ + j * P + P by rw [Nat.succ_mul]; omega, h2]
    exact ext_lift' _ _ _
  have hiter : ∀ j ≤ L, (ψ ^ j) (lift' (r t₀)) = lift' (r (t₀ + j * P)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 : (ψ ^ (j + 1)) (lift' (r t₀)) = ψ ((ψ ^ j) (lift' (r t₀))) := by
        rw [pow_succ']; rfl
      rw [h1, ih (by omega), hstep j (by omega)]
  have hψ : ∀ i, (ψ (of i)).norm ≤ A := by
    refine norm_ext_le (fun i => ?_) fun k => ?_
    · have h1 : ∀ j, ((φ ^ j : MulAut (Fg n)) (of i)).norm ≤ (N + 1) ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have h2 : (φ ^ (j + 1) : MulAut (Fg n)) (of i) = φ ((φ ^ j : MulAut (Fg n)) (of i)) := by
            rw [pow_succ']; rfl
          have h3 := norm_hom_le (φ : Fg n ≃* Fg n).toMonoidHom hφ ((φ ^ j : MulAut (Fg n)) (of i))
          rw [h2, pow_succ']
          refine h3.trans (Nat.mul_le_mul (by omega) ih)
      exact h1 P
    · have h1 := norm_trans_le (τ := τ) hφ hw t₀ P
      have h2 := norm_trans_le (τ := τ') hφ hw t₀ P
      fin_cases k
      · change (trans φ w τ t₀ P).norm ≤ _; omega
      · change (trans φ w τ' t₀ P).norm ≤ _; omega
  have hstart : (lift' (r t₀)).norm ≤ R := by
    refine (norm_lift'_le _).trans ?_
    have h1 := h0' t₀ ht₀m
    have h2 := hG (show t₀ ≤ N + P by omega)
    omega
  by_cases hper : ∃ j, 0 < j ∧ (ψ ^ j) (lift' (r t₀)) = lift' (r t₀)
  · obtain ⟨j, hj0, hj⟩ := hper
    have h1 : (ψ ^ K) (lift' (r t₀)) = lift' (r t₀) := pow_factorial_apply_of_periodic ψ hj0 hj
    have h2 : ∀ a, (ψ ^ (K * a)) (lift' (r t₀)) = lift' (r t₀) := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.mul_succ, pow_add]
        change (ψ ^ (K * a)) ((ψ ^ K) (lift' (r t₀))) = _
        rw [h1, ih]
    have h3 : r (t₀ + l * P) = r (t₀ + l % K * P) := by
      apply lift'_injective
      rw [← hiter l hlL, ← hiter (l % K) ((Nat.mod_le _ _).trans hlL)]
      conv_lhs => rw [← Nat.mod_add_div l K, pow_add]
      change (ψ ^ (l % K)) ((ψ ^ (K * (l / K))) (lift' (r t₀))) = _
      rw [h2]
    have h4 : l % K * P ≤ K * P := Nat.mul_le_mul_right _ (Nat.mod_lt _ hK0).le
    have h5 : l % K * P ≤ l * P := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    refine hfin (t₀ + l % K * P) ?_ ?_
    · rw [Nat.add_mul]; omega
    · rw [← htl, h3]
      exact h0' _ (by omega)
  · push Not at hper
    have hend : ((ψ ^ L) (lift' (r t₀))).norm ≤ R := by
      rw [hiter L le_rfl]
      refine (norm_lift'_le _).trans ?_
      have h1 := (steps_le hφ hφ' hw hr (t₀ + L * P) (m - (t₀ + L * P)) (by omega)).2
      rw [show t₀ + L * P + (m - (t₀ + L * P)) = m by omega] at h1
      have h2 : (r (t₀ + L * P)).norm + c ≤ (N + 2) ^ (m - (t₀ + L * P)) * (B + c) :=
        h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _))
      have h3 := hG (show m - (t₀ + L * P) ≤ N + P by omega)
      omega
    have h1 := le_orbitReturnBound hψ hstart hend hper
    have h2 : l * P ≤ k * P := Nat.mul_le_mul_right _ (hlL.trans h1)
    refine hfin t ?_ (h0' t ht)
    rw [Nat.add_mul]; omega

end Affine

end MetaMathlibExt.FreeGroupOrbit.Internal
