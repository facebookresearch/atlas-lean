/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairs of permutations of seven points whose primitive words are conjugate

Permutations of seven points are written as numbers with seven digits in base eight, and the pairs
are checked by the kernel.

## Main statements

* `PermSeven.mul_self_eq_one`: if a permutation `y` of seven points is conjugate to `x`, `x y`,
  `x⁻¹ y`, `x² y x y`, `x² y`, `x y²` and `y x⁻¹ y` for some `x`, then `y² = 1`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

namespace PermSeven

/-! ### Permutations of seven points as natural numbers in base eight -/

/- The digit of `c` at position `i`, in base eight. -/
def look (c i : ℕ) : ℕ := c / 8 ^ i % 8

/- The number with the given seven digits. -/
def enc (f : ℕ → ℕ) : ℕ :=
  f 0 + 8 * (f 1 + 8 * (f 2 + 8 * (f 3 + 8 * (f 4 + 8 * (f 5 + 8 * f 6)))))

/- Composition of codes. -/
def cmpc (c d : ℕ) : ℕ := enc fun i => look c (look d i)

/- Inversion of codes. -/
def invc (c : ℕ) : ℕ :=
  8 ^ look c 1 + (2 * 8 ^ look c 2 + (3 * 8 ^ look c 3 + (4 * 8 ^ look c 4 + (5 * 8 ^ look c 5 +
    6 * 8 ^ look c 6))))

/- One or zero, according to equality. -/
def ind (a b : ℕ) : ℕ := cond (Nat.beq a b) 1 0

/- The number of fixed points of a code. -/
def fx (c : ℕ) : ℕ :=
  ind (look c 0) 0 + (ind (look c 1) 1 + (ind (look c 2) 2 + (ind (look c 3) 3 +
    (ind (look c 4) 4 + (ind (look c 5) 5 + ind (look c 6) 6)))))

/- The numbers of fixed points of a code and of its square and cube. -/
def fxs (c : ℕ) : ℕ := fx c + 8 * (fx (cmpc c c) + 8 * fx (cmpc c (cmpc c c)))

/- The code of a permutation. -/
def code (σ : Equiv.Perm (Fin 7)) : ℕ := enc fun i => if h : i < 7 then σ ⟨i, h⟩ else 0

theorem look_enc {f : ℕ → ℕ} (hf : ∀ i < 7, f i < 8) {i : ℕ} (hi : i < 7) :
    look (enc f) i = f i := by
  have h0 := hf 0 (by omega)
  have h1 := hf 1 (by omega)
  have h2 := hf 2 (by omega)
  have h3 := hf 3 (by omega)
  have h4 := hf 4 (by omega)
  have h5 := hf 5 (by omega)
  have h6 := hf 6 (by omega)
  interval_cases i <;> simp only [look, enc] <;> norm_num <;> omega

theorem look_code (σ : Equiv.Perm (Fin 7)) {i : ℕ} (hi : i < 7) : look (code σ) i = σ ⟨i, hi⟩ := by
  rw [code, look_enc _ hi, dite_eq_left hi]
  intro j hj
  rw [dite_eq_left hj]; omega

theorem enc_congr {f g : ℕ → ℕ} (h : ∀ i < 7, f i = g i) : enc f = enc g := by
  simp only [enc, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega)]

theorem cmpc_code (σ τ : Equiv.Perm (Fin 7)) : cmpc (code σ) (code τ) = code (σ * τ) := by
  refine enc_congr fun i hi => ?_
  rw [look_code τ hi, look_code σ (τ ⟨i, hi⟩).2, dite_eq_left hi]; rfl

theorem code_eq_sum (σ : Equiv.Perm (Fin 7)) : code σ = ∑ i : Fin 7, (σ i : ℕ) * 8 ^ (i : ℕ) := by
  rw [Fin.sum_univ_seven]
  simp only [code, enc]
  norm_num
  ring

theorem invc_code (σ : Equiv.Perm (Fin 7)) : invc (code σ) = code σ⁻¹ := by
  have h : ∀ i, σ⁻¹ (σ i) = i := fun i => by simp
  rw [code_eq_sum σ⁻¹, ← Equiv.sum_comp σ, Fin.sum_univ_seven, invc]
  simp only [h]
  rw [look_code σ (by omega), look_code σ (by omega), look_code σ (by omega),
    look_code σ (by omega), look_code σ (by omega), look_code σ (by omega)]
  norm_num
  ring

/- The number of fixed points of a permutation. -/
private def fixN (σ : Equiv.Perm (Fin 7)) : ℕ := ∑ i : Fin 7, ind (σ i) i

private theorem fx_code (σ : Equiv.Perm (Fin 7)) : fx (code σ) = fixN σ := by
  rw [fixN, Fin.sum_univ_seven, fx, look_code σ (by omega), look_code σ (by omega),
    look_code σ (by omega), look_code σ (by omega), look_code σ (by omega), look_code σ (by omega),
    look_code σ (by omega)]
  simp only [add_assoc]
  rfl

private theorem fixN_conj (σ τ : Equiv.Perm (Fin 7)) : fixN (τ * σ * τ⁻¹) = fixN σ := by
  rw [fixN, fixN, ← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (τ * σ * τ⁻¹) (τ i) = τ (σ i) := by simp
  rw [h, ind, ind]
  congr 1
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  constructor
  · intro h; exact congrArg _ (τ.injective (Fin.ext h))
  · intro h; rw [Fin.ext h]

theorem fxs_conj (σ τ : Equiv.Perm (Fin 7)) : fxs (code (τ * σ * τ⁻¹)) = fxs (code σ) := by
  have h2 : τ * σ * τ⁻¹ * (τ * σ * τ⁻¹) = τ * (σ * σ) * τ⁻¹ := by group
  have h3 : τ * σ * τ⁻¹ * (τ * (σ * σ) * τ⁻¹) = τ * (σ * (σ * σ)) * τ⁻¹ := by group
  simp only [fxs, cmpc_code, h2, h3, fx_code, fixN_conj]

/-! ### Enumeration -/

/- Check a property of all codes of permutations of seven points. -/
def all7 (P : ℕ → Bool) : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => Nat.beq b a || (
  (List.range 7).all fun c => Nat.beq c a || Nat.beq c b || (
  (List.range 7).all fun d => Nat.beq d a || Nat.beq d b || Nat.beq d c || (
  (List.range 7).all fun e => Nat.beq e a || Nat.beq e b || Nat.beq e c || Nat.beq e d || (
  (List.range 7).all fun f => Nat.beq f a || Nat.beq f b || Nat.beq f c || Nat.beq f d ||
    Nat.beq f e || (
  (List.range 7).all fun g => Nat.beq g a || Nat.beq g b || Nat.beq g c || Nat.beq g d ||
    Nat.beq g e || Nat.beq g f ||
    P (a + 8 * (b + 8 * (c + 8 * (d + 8 * (e + 8 * (f + 8 * g)))))))))))

theorem of_all7 {P : ℕ → Bool} (h : all7 P = true) (σ : Equiv.Perm (Fin 7)) :
    P (code σ) = true := by
  have hne : ∀ i j : Fin 7, i ≠ j → Nat.beq (σ i) (σ j) = false := fun i j hij => by
    rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
    exact fun h => hij (σ.injective (Fin.ext h))
  have hmem : ∀ i : Fin 7, (σ i : ℕ) ∈ List.range 7 := fun i => List.mem_range.2 (σ i).2
  simp only [all7, List.all_eq_true] at h
  have h1 := h _ (hmem 0) _ (hmem 1)
  rw [hne 1 0 (by decide), Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 _ (hmem 2)
  rw [hne 2 0 (by decide), hne 2 1 (by decide), Bool.false_or, Bool.false_or,
    List.all_eq_true] at h2
  have h3 := h2 _ (hmem 3)
  rw [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), Bool.false_or, Bool.false_or,
    Bool.false_or, List.all_eq_true] at h3
  have h4 := h3 _ (hmem 4)
  rw [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide),
    Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or, List.all_eq_true] at h4
  have h5 := h4 _ (hmem 5)
  rw [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide),
    hne 5 4 (by decide), Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or,
    List.all_eq_true] at h5
  have h6 := h5 _ (hmem 6)
  rw [hne 6 0 (by decide), hne 6 1 (by decide), hne 6 2 (by decide), hne 6 3 (by decide),
    hne 6 4 (by decide), hne 6 5 (by decide), Bool.false_or, Bool.false_or, Bool.false_or,
    Bool.false_or, Bool.false_or, Bool.false_or] at h6
  exact h6

/- Representatives of the permutations that send `0` to `1` and `1` to `2`. -/
def reps : List ℕ :=
  [[1, 2, 0, 3, 4, 5, 6], [1, 2, 0, 4, 3, 5, 6], [1, 2, 0, 4, 3, 6, 5], [1, 2, 0, 4, 5, 3, 6],
    [1, 2, 0, 4, 5, 6, 3], [1, 2, 3, 0, 4, 5, 6], [1, 2, 3, 0, 5, 4, 6], [1, 2, 3, 0, 5, 6, 4],
    [1, 2, 3, 4, 0, 5, 6], [1, 2, 3, 4, 0, 6, 5], [1, 2, 3, 4, 5, 0, 6], [1, 2, 3, 4, 5, 6, 0]].map
    fun l => enc fun i => l.getD i 0

/- The test for a pair of codes: some primitive word has other fixed points than the second one. -/
def test (x y : ℕ) : Bool :=
  !(Nat.beq (fxs x) (fxs y)) || !(Nat.beq (fxs (cmpc x y)) (fxs y)) ||
  !(Nat.beq (fxs (cmpc (invc x) y)) (fxs y)) ||
  !(Nat.beq (fxs (cmpc x (cmpc (cmpc x y) (cmpc x y)))) (fxs y)) ||
  !(Nat.beq (fxs (cmpc x (cmpc x y))) (fxs y)) || !(Nat.beq (fxs (cmpc (cmpc x y) y)) (fxs y)) ||
  !(Nat.beq (fxs (cmpc y (cmpc (invc x) y))) (fxs y))

theorem check_reps : all7 (fun x => reps.all fun y => test x y) = true := by
  decide +kernel

/- The permutations of the last four points. -/
def tau (a b c : Fin 7) : Equiv.Perm (Fin 7) := Equiv.swap 3 a * (Equiv.swap 4 b * Equiv.swap 5 c)

theorem check_conj : all7 (fun y => !(Nat.beq (y % 64) 17) ||
    [3, 4, 5, 6].any fun a => [4, 5, 6].any fun b => [5, 6].any fun c =>
      reps.any fun r => Nat.beq (cmpc (invc (code (tau a b c))) (cmpc y (code (tau a b c)))) r) =
    true := by
  decide +kernel

/- **A criterion for involutions.** If the permutation `y` of seven points is conjugate to the
permutations `x`, `xy`, `x⁻¹y`, `x²yxy`, `x²y`, `xy²` and `yx⁻¹y`, then `y² = 1`. -/
theorem mul_self_eq_one {x y : Equiv.Perm (Fin 7)} (h0 : IsConj y x) (h1 : IsConj y (x * y))
    (h2 : IsConj y (x⁻¹ * y)) (h3 : IsConj y (x * (x * y * (x * y)))) (h4 : IsConj y (x * (x * y)))
    (h5 : IsConj y (x * y * y)) (h6 : IsConj y (y * (x⁻¹ * y))) : y * y = 1 := by
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p, y (y p) ≠ p := by
    by_contra! h
    exact hne (Equiv.ext h)
  have hp1 : p ≠ y p := fun h => hp (by rw [← h, ← h])
  have hp2 : y p ≠ y (y p) := fun h => hp1 (y.injective h)
  -- some permutation sends `0, 1, 2` to these three points
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_smul_eq_embedding (⟨![0, 1, 2], by decide⟩ : Fin 3 ↪ Fin 7)
    ⟨![p, y p, y (y p)], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hp, hp1.symm, hp2.symm]⟩
  have s0 : σ 0 = p := DFunLike.congr_fun hσ 0
  have s1 : σ 1 = y p := DFunLike.congr_fun hσ 1
  have s2 : σ 2 = y (y p) := DFunLike.congr_fun hσ 2
  -- the second permutation in normal form
  have k0 : (σ⁻¹ * y * σ) 0 = 1 := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, s0, ← s1]; simp
  have k1 : (σ⁻¹ * y * σ) 1 = 2 := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, s1, ← s2]; simp
  have hc := of_all7 check_conj (σ⁻¹ * y * σ)
  have hm : code (σ⁻¹ * y * σ) % 64 = 17 := by
    have e0 := look_code (σ⁻¹ * y * σ) (show 0 < 7 by omega)
    have e1 := look_code (σ⁻¹ * y * σ) (show 1 < 7 by omega)
    rw [show (⟨0, by omega⟩ : Fin 7) = 0 from rfl, k0] at e0
    rw [show (⟨1, by omega⟩ : Fin 7) = 1 from rfl, k1] at e1
    simp only [look] at e0 e1
    norm_num at e0 e1
    omega
  rw [hm, show Nat.beq 17 17 = true from rfl, Bool.not_true, Bool.false_or] at hc
  simp only [List.any_eq_true, Nat.beq_eq] at hc
  obtain ⟨a, _, b, _, c, _, r, hr, hc⟩ := hc
  rw [invc_code, cmpc_code, cmpc_code] at hc
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = σ * tau a b c := ⟨_, rfl⟩
  have e : (tau a b c)⁻¹ * (σ⁻¹ * y * σ * tau a b c) = ρ⁻¹ * y * ρ⁻¹⁻¹ := by rw [hρ]; group
  rw [e] at hc
  -- the first permutation in the same coordinates
  have ht := of_all7 check_reps (ρ⁻¹ * x * ρ⁻¹⁻¹)
  rw [List.all_eq_true] at ht
  have ht := ht r hr
  rw [← hc] at ht
  have key : ∀ w, IsConj y w → fxs (code (ρ⁻¹ * w * ρ⁻¹⁻¹)) = fxs (code (ρ⁻¹ * y * ρ⁻¹⁻¹)) := by
    intro w hw
    obtain ⟨g, rfl⟩ := isConj_iff.1 hw
    rw [fxs_conj, fxs_conj, fxs_conj]
  have m1 : ∀ u v : Equiv.Perm (Fin 7), cmpc (code (ρ⁻¹ * u * ρ⁻¹⁻¹)) (code (ρ⁻¹ * v * ρ⁻¹⁻¹)) =
      code (ρ⁻¹ * (u * v) * ρ⁻¹⁻¹) := fun u v => by rw [cmpc_code]; congr 1; group
  have m2 : ∀ u : Equiv.Perm (Fin 7), invc (code (ρ⁻¹ * u * ρ⁻¹⁻¹)) = code (ρ⁻¹ * u⁻¹ * ρ⁻¹⁻¹) :=
    fun u => by rw [invc_code]; congr 1
  simp only [test, m1, m2, key _ h0, key _ h1, key _ h2, key _ h3, key _ h4, key _ h5, key _ h6,
    Nat.beq_refl, Bool.not_true, Bool.or_false] at ht
  exact absurd ht (by decide)

end PermSeven

end MathlibExt.GroupTheory.BraidGroup
