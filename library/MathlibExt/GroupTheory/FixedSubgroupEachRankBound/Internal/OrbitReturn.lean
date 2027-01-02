/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Dynamics.IntegerMatrixOrbit
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Balls
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.PeriodicPoints
import MathlibExt.GroupTheory.FreeGroup.PolynomialFunctions

/-!
# Orbits of free group automorphisms returning to a ball

Let `α` be an automorphism of the free group of rank `n` that maps the generators to elements of
length at most `A`. If `a` is not periodic under `α`, and `a` and `α ^ k a` lie in the ball of
radius `R`, then `k` is at most a primitive recursive function of `A` and `R`.
-/

namespace MetaMathlibExt.FreeGroupOrbit.Internal

open FreeGroup MathlibExt.GroupTheory.PolynomialFunctions

variable {n : ℕ}

private abbrev Fr (n : ℕ) := FreeGroup (Fin n)

-- The value of a word in the positive generators.
private abbrev posWord (l : List (Fin n)) : Fr n := (l.map of).prod

section Interpolation

-- There is a function on a free group of finite rank with prescribed differences in the directions
-- of the generators.
private theorem exists_integral (f : Fin n → Fr n → ℤ) :
    ∃ g : Fr n → ℤ, g 1 = 0 ∧ ∀ i w, g (w * of i) = g w + f i w := by
  let p : Fin n → Equiv.Perm (Fr n × ℤ) := fun i =>
    { toFun := fun x => (x.1 * (of i)⁻¹, x.2 - f i (x.1 * (of i)⁻¹))
      invFun := fun x => (x.1 * of i, x.2 + f i x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  let Φ : Fr n →* Equiv.Perm (Fr n × ℤ) := FreeGroup.lift p
  have hΦ : ∀ (w x : Fr n) (z : ℤ), (Φ w (x, z)).1 = x * w⁻¹ := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => intro x z; simp
    | of i => intro x z; simp only [Φ, lift_apply_of]; rfl
    | inv_of i _ =>
      intro x z
      rw [_root_.map_inv, inv_inv]; simp only [Φ, lift_apply_of]; rfl
    | mul a b ha hb =>
      intro x z
      rw [_root_.map_mul, Equiv.Perm.mul_apply]
      have := ha (Φ b (x, z)).1 (Φ b (x, z)).2
      rw [Prod.mk.eta, hb] at this
      rw [this]; group
  refine ⟨fun w => (Φ w⁻¹ (1, 0)).2, by simp, fun i w => ?_⟩
  have h1 := hΦ w⁻¹ 1 0
  rw [one_mul, inv_inv] at h1
  have h2 : Φ (w * of i)⁻¹ (1, 0) = (p i)⁻¹ (Φ w⁻¹ (1, 0)) := by
    rw [mul_inv_rev, _root_.map_mul, Equiv.Perm.mul_apply, _root_.map_inv]
    simp only [Φ, lift_apply_of]
  change (Φ (w * of i)⁻¹ (1, 0)).2 = (Φ w⁻¹ (1, 0)).2 + f i w
  rw [h2]
  change (Φ w⁻¹ (1, 0)).2 + f i (Φ w⁻¹ (1, 0)).1 = _
  rw [h1]

private theorem translate_mem {d : ℕ} {g : Fr n → ℤ} (hg : g ∈ polyLT (Fr n) d) (h : Fr n) :
    (fun w => g (w * h)) ∈ polyLT (Fr n) d := by
  have h1 : (fun w => g (w * h)) = g + diff h g := by ext w; simp [diff]
  rw [h1]
  refine Submodule.add_mem _ hg ?_
  cases d with
  | zero => rw [mem_polyLT_zero.mp hg]; exact mem_polyLT_zero.mpr (by ext w; simp [diff])
  | succ d => exact polyLT_mono d.le_succ (hg h)

-- If the differences of a function on a free group of finite rank in the directions of the
-- generators are polynomial of degree less than `d`, the function is polynomial of degree less than
-- `d + 1`.
private theorem mem_polyLT_of_gen {d : ℕ} {g : Fr n → ℤ}
    (hg : ∀ i, diff (of i) g ∈ polyLT (Fr n) d) : g ∈ polyLT (Fr n) (d + 1) := by
  intro h
  change diff h g ∈ polyLT (Fr n) d
  induction h using FreeGroup.induction_on with
  | one =>
    have : diff (1 : Fr n) g = 0 := by ext w; simp [diff]
    rw [this]; exact Submodule.zero_mem _
  | of i => exact hg i
  | inv_of i _ =>
    have : diff (of i)⁻¹ g = -(fun w => diff (of i) g (w * (of i)⁻¹)) := by
      ext w; simp [diff]
    rw [this]
    exact Submodule.neg_mem _ (translate_mem (hg i) _)
  | mul x y hx hy =>
    have : diff (x * y) g = (fun w => diff y g (w * x)) + diff x g := by
      ext w; simp [diff, mul_assoc]
    rw [this]
    exact Submodule.add_mem _ (translate_mem hy _) hx

-- Every function on the positive words of length less than `d` is the restriction of a polynomial
-- function of degree less than `d`.
private theorem exists_interpolation (d : ℕ) (h : List (Fin n) → ℤ) :
    ∃ g ∈ polyLT (Fr n) d, ∀ l : List (Fin n), l.length < d → g (posWord l) = h l := by
  induction d generalizing h with
  | zero => exact ⟨0, Submodule.zero_mem _, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ d ih =>
    choose f hf hfv using fun i : Fin n => ih fun l => h (l ++ [i]) - h l
    obtain ⟨g₀, hg₀, hg⟩ := exists_integral f
    refine ⟨fun w => g₀ w + h [], mem_polyLT_of_gen fun i => ?_, fun l hl => ?_⟩
    · have : diff (of i) (fun w => g₀ w + h []) = f i := by
        ext w; simp only [diff]; rw [hg]; ring
      rw [this]; exact hf i
    · induction l using List.reverseRecOn with
      | nil => simp [posWord, hg₀]
      | append_singleton l i ihl =>
        have h1 : l.length < d := by simp at hl; omega
        have h2 : posWord (l ++ [i]) = posWord l * of i := by simp [posWord]
        have h3 := ihl (by omega)
        change g₀ (posWord (l ++ [i])) + h [] = _
        rw [h2, hg, hfv i l h1]
        change g₀ (posWord l) + h [] = _ at h3
        omega

-- Let `M ≥ 0` bound the absolute values of a polynomial function `g` of degree less than `d` on the
-- positive words of length less than `d`. Then `|g w| ≤ M * (2 * w.norm + 1) ^ d`.
private theorem abs_le_of_short {d : ℕ} {g : Fr n → ℤ} (hg : g ∈ polyLT (Fr n) d) {M : ℤ}
    (hM : ∀ l : List (Fin n), l.length < d → |g (posWord l)| ≤ M) (hM0 : 0 ≤ M) (w : Fr n) :
    |g w| ≤ M * (2 * w.norm + 1) ^ d := by
  induction d generalizing g M w with
  | zero => rw [mem_polyLT_zero.mp hg]; simpa using hM0
  | succ d ih =>
    have hdiff : ∀ (i : Fin n) (x : Fr n), |diff (of i) g x| ≤ 2 * M * (2 * x.norm + 1) ^ d := by
      intro i x
      refine ih (g := diff (of i) g) (hg (of i)) (M := 2 * M) (fun l hl => ?_) (by omega) x
      have h2 : posWord l * of i = posWord (l ++ [i]) := by simp [posWord]
      rw [diff, h2]
      have h3 := hM (l ++ [i]) (by simp; omega)
      have h4 := hM l (by omega)
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * M := by omega
    have key : ∀ L : List (Fin n × Bool),
        |g (mk L)| ≤ M + L.length * (2 * M * (2 * (L.length : ℤ) + 1) ^ d) := by
      intro L
      induction L using List.reverseRecOn with
      | nil => simpa [posWord, one_eq_mk] using hM [] (Nat.succ_pos d)
      | append_singleton L x ihL =>
        obtain ⟨i, b⟩ := x
        have hmono : ∀ y : Fr n, y.norm ≤ L.length + 1 →
            |diff (of i) g y| ≤ 2 * M * (2 * ((L.length + 1 : ℕ) : ℤ) + 1) ^ d := by
          intro y hy
          refine (hdiff i y).trans (mul_le_mul_of_nonneg_left ?_ (by omega))
          have : ((y.norm : ℕ) : ℤ) ≤ ((L.length + 1 : ℕ) : ℤ) := by exact_mod_cast hy
          exact pow_le_pow_left₀ (by positivity) (by omega) d
        have hL : (L.length : ℤ) * (2 * M * (2 * (L.length : ℤ) + 1) ^ d) ≤
            L.length * (2 * M * (2 * ((L.length + 1 : ℕ) : ℤ) + 1) ^ d) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by omega)) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by push_cast; omega) d
        have hstep : |g (mk (L ++ [(i, b)]))| ≤
            |g (mk L)| + 2 * M * (2 * ((L.length + 1 : ℕ) : ℤ) + 1) ^ d := by
          rw [← mul_mk]
          have hnL : (mk L : Fr n).norm ≤ L.length := norm_mk_le
          cases b with
          | true =>
            have h5 : g (mk L * mk [(i, true)]) = g (mk L) + diff (of i) g (mk L) := by
              change g (mk L * of i) = _; rw [diff]; ring
            rw [h5]
            exact (abs_add_le _ _).trans (by have := hmono (mk L) (by omega); omega)
          | false =>
            have h5 : g (mk L * mk [(i, false)]) =
                g (mk L) - diff (of i) g (mk L * mk [(i, false)]) := by
              have : (mk L * mk [(i, false)] : Fr n) * of i = mk L := by
                have : (mk [(i, false)] : Fr n) = (of i)⁻¹ := rfl
                rw [this, inv_mul_cancel_right]
              rw [diff, this]; ring
            rw [h5]
            refine (abs_sub _ _).trans ?_
            have h6 : (mk L * mk [(i, false)] : Fr n).norm ≤ L.length + 1 := by
              rw [mul_mk]; exact norm_mk_le.trans (by simp)
            have := hmono _ h6; omega
        rw [List.length_append, List.length_singleton]
        calc |g (mk (L ++ [(i, b)]))| ≤ _ := hstep
          _ ≤ M + L.length * (2 * M * (2 * ((L.length + 1 : ℕ) : ℤ) + 1) ^ d) +
              2 * M * (2 * ((L.length + 1 : ℕ) : ℤ) + 1) ^ d := by omega
          _ = _ := by push_cast; ring
    have h7 := key w.toWord
    rw [mk_toWord] at h7
    refine h7.trans ?_
    change M + (w.norm : ℤ) * (2 * M * (2 * (w.norm : ℤ) + 1) ^ d) ≤ _
    have h8 : (1 : ℤ) ≤ (2 * (w.norm : ℤ) + 1) ^ d := one_le_pow₀ (by omega)
    rw [pow_succ]
    nlinarith

end Interpolation

section Coordinates

-- The positive words of length less than `d`.
private abbrev ShortPos (n d : ℕ) : Type := {l : List (Fin n) // l.length < d}

variable (n) in
private noncomputable instance instFintypeShortPos (d : ℕ) : Fintype (ShortPos n d) :=
  (List.finite_length_lt (Fin n) d).fintype

private theorem card_shortPos_le (d : ℕ) : Fintype.card (ShortPos n d) ≤ (n + 1) ^ d := by
  classical
  let f : ShortPos n d → (Fin d → Option (Fin n)) := fun l i => l.1[(i : ℕ)]?
  have hf : Function.Injective f := by
    intro l l' h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i d with hi | hi
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by have := l.2; omega),
        List.getElem?_eq_none (by have := l'.2; omega)]
  refine (Fintype.card_le_of_injective f hf).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

-- There are polynomially bounded coordinates in which every endomorphism acts by an integer matrix,
-- and which determine the values of the polynomial functions of degree less than `d`.
private theorem exists_coordinates (d : ℕ) :
    ∃ e : Fr n → ShortPos n d → ℤ,
      (∀ x s, |e x s| ≤ (2 * x.norm + 1) ^ d) ∧
      (∀ x y, e x = e y → ∀ g ∈ polyLT (Fr n) d, g x = g y) ∧
      ∀ φ : Fr n →* Fr n, ∃ A : Matrix (ShortPos n d) (ShortPos n d) ℤ,
        ∀ x, A.mulVec (e x) = e (φ x) := by
  classical
  choose δ hδ hδv using fun s : ShortPos n d =>
    exists_interpolation (n := n) d fun l => if l = s.1 then 1 else 0
  have hrep : ∀ g ∈ polyLT (Fr n) d, ∀ x, g x = ∑ s, g (posWord s.1) * δ s x := by
    intro g hg
    have h1 : g - ∑ s, g (posWord s.1) • δ s = 0 := by
      refine eq_zero_of_mem_polyLT (d := d) (Submodule.sub_mem _ hg
        (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hδ s))) fun l hl => ?_
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single ⟨l, hl⟩]
      · rw [Pi.smul_apply, hδv ⟨l, hl⟩ l hl, ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
      · intro s _ hs
        rw [Pi.smul_apply, hδv s l hl, ite_eq_right fun h => hs (Subtype.ext h.symm), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro x
    have h2 := congrFun h1 x
    rw [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, sub_eq_zero] at h2
    exact h2
  refine ⟨fun x s => δ s x, fun x s => ?_, fun x y h g hg => ?_, fun φ =>
    ⟨Matrix.of fun s s' => δ s (φ (posWord s'.1)), fun x => ?_⟩⟩
  · have h1 := abs_le_of_short (hδ s) (M := 1) (fun l hl => by
      rw [hδv s l hl]; split_ifs <;> simp) zero_le_one x
    rwa [one_mul] at h1
  · rw [hrep g hg x, hrep g hg y]
    exact Finset.sum_congr rfl fun s _ => by rw [show δ s x = δ s y from congrFun h s]
  · ext s
    exact (hrep _ (comp_mem_polyLT φ (hδ s)) x).symm

end Coordinates

section Return

-- The polynomial functions used for orbits have degree less than this number.
private def orbitDegree (n A R : ℕ) : ℕ := (2 * n + 1) * ((A + 1) ^ (3 ^ n).factorial * R) + 1

-- The bound for the number of coordinates.
private def orbitDim (n A R : ℕ) : ℕ := (n + 1) ^ orbitDegree n A R

-- The bound for the coordinates of the relevant points of an orbit.
private def orbitSize (n A R : ℕ) : ℕ :=
  (2 * ((A + 1) ^ (orbitDim n A R * (2 * orbitDim n A R).factorial) * R) + 1) ^ orbitDegree n A R

/-- The bound for the return times of nonperiodic points of the free group of rank `n` to the ball
of radius `R`, under automorphisms that map the generators to elements of length at most `A`. -/
public def orbitReturnBound (n A R : ℕ) : ℕ :=
  orbitDim n A R * ((2 * orbitDim n A R).factorial *
    (2 ^ orbitDim n A R * orbitSize n A R + 1) + 1)

private theorem norm_pow_apply_le {α : MulAut (Fr n)} {A : ℕ} (hA : ∀ i, (α (of i)).norm ≤ A)
    (j : ℕ) (x : Fr n) : ((α ^ j) x).norm ≤ (A + 1) ^ j * x.norm := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (α ^ (j + 1)) x = α ((α ^ j) x) := by rw [pow_succ']; rfl
    rw [h1, pow_succ', mul_assoc]
    exact (MetaMathlibExt.FreeGroupBall.Internal.norm_hom_le α.toMonoidHom hA _).trans
      (Nat.mul_le_mul (Nat.le_succ A) ih)

-- Let `α` map the generators to elements of length at most `A`. If `a` is not periodic under `α`,
-- and `a` and `(α ^ k) a` lie in the ball of radius `R`, then `k ≤ orbitReturnBound n A R`.
public theorem le_orbitReturnBound {α : MulAut (FreeGroup (Fin n))} {A : ℕ}
    (hA : ∀ i, (α (of i)).norm ≤ A) {a : FreeGroup (Fin n)} {R k : ℕ} (ha : a.norm ≤ R)
    (hk : ((α ^ k) a).norm ≤ R) (hper : ∀ j, 0 < j → (α ^ j) a ≠ a) :
    k ≤ orbitReturnBound n A R := by
  classical
  set N := orbitDim n A R with hN
  have hcard : Fintype.card (ShortPos n (orbitDegree n A R)) ≤ N := card_shortPos_le _
  obtain ⟨e, he, hsep, hlin⟩ := exists_coordinates (n := n) (orbitDegree n A R)
  obtain ⟨T, hT⟩ := hlin α.toMonoidHom
  have hpow : ∀ j, (T ^ j).mulVec (e a) = e ((α ^ j) a) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hT, pow_succ']; rfl
  have hbound : ∀ x : Fr n, x.norm ≤ (A + 1) ^ (N * (2 * N).factorial) * R →
      ∀ i, |e x i| ≤ (orbitSize n A R : ℕ) := by
    intro x hx i
    refine (he _ i).trans ?_
    rw [orbitSize, ← hN]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : (x.norm : ℤ) ≤ ((A : ℤ) + 1) ^ (N * (2 * N).factorial) * R := by exact_mod_cast hx
    linarith
  refine Matrix.le_of_abs_pow_mulVec_le (A := T) (v := e a) hcard (fun h => ?_)
    (fun j hj i => ?_) fun i => ?_
  · -- the orbit of the vector is infinite
    obtain ⟨g, hg, hne⟩ := exists_polyLT_orbit_ne α hper (Nat.factorial_pos (2 * N))
    rw [Matrix.isPreperiodicPt_mulVec_iff T _ hcard, hpow, hpow, pow_add] at h
    have h1 := hsep _ _ h _ (comp_mem_polyLT ((α ^ N)⁻¹ : MulAut (Fr n)).toMonoidHom
      (polyLT_mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (max_le
        ((norm_pow_apply_le hA _ a).trans (Nat.mul_le_mul_left _ ha))
        (ha.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos A)))))) 1) hg))
    exact hne (by simpa using h1)
  · rw [hpow]
    exact hbound _ ((norm_pow_apply_le hA j a).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos A) hj.le) ha)) i
  · rw [hpow]
    exact hbound _ (hk.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos A)))) i

end Return

section Computability

-- Exponentiation of natural numbers is primitive recursive.
public theorem primrec₂_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

-- The factorial is primitive recursive.
public theorem primrec_factorial : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun k r => (k + 1) * r) 1
    (Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ Primrec₂.left) Primrec₂.right)).of_eq fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.factorial_succ, ← ih]

-- The bound for the return times is primitive recursive.
public theorem primrec_orbitReturnBound (n : ℕ) : Primrec₂ (orbitReturnBound n) := by
  have hd : Primrec fun q : ℕ × ℕ => orbitDegree n q.1 q.2 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const _) (Primrec.nat_mul.comp
      (primrec₂_pow.comp (Primrec.succ.comp Primrec.fst) (Primrec.const _)) Primrec.snd))
  have hN : Primrec fun q : ℕ × ℕ => orbitDim n q.1 q.2 :=
    primrec₂_pow.comp (Primrec.const _) hd
  have hf : Primrec fun q : ℕ × ℕ => (2 * orbitDim n q.1 q.2).factorial :=
    primrec_factorial.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
  have hS : Primrec fun q : ℕ × ℕ => orbitSize n q.1 q.2 :=
    primrec₂_pow.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (primrec₂_pow.comp (Primrec.succ.comp Primrec.fst)
        (Primrec.nat_mul.comp hN hf)) Primrec.snd))) hd
  exact (Primrec.nat_mul.comp hN (Primrec.succ.comp (Primrec.nat_mul.comp hf (Primrec.succ.comp
    (Primrec.nat_mul.comp (primrec₂_pow.comp (Primrec.const 2) hN) hS))))).to₂

end Computability

end MetaMathlibExt.FreeGroupOrbit.Internal
