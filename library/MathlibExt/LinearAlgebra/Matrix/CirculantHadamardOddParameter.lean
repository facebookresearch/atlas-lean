/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Star
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd square parameters for circulant Hadamard matrices

Push the integer sign row to its maximal cyclic quotient of power-of-two order. Whenever the
row has odd entries and its length and squared norm allow another halving, its opposite entries
agree modulo four. Pairing and averaging then preserves oddness. If the original parameter were
even, the terminal row would have incompatible squared norms modulo eight.
-/

namespace Matrix

namespace CirculantOddness

section

open Polynomial

/- The binary group algebra of the cyclic group of order `2 ^ s`. -/
private abbrev R (s : ℕ) := AddMonoidAlgebra (ZMod 2) (ZMod (2 ^ s))

/- Reversal sends the basis element at `i` to the basis element at `-i`. -/
private noncomputable def reverse {s : ℕ} : R s →+* R s :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (-AddMonoidHom.id _)

variable {s : ℕ}

private noncomputable def g (s : ℕ) : R s := AddMonoidAlgebra.single 1 1

private noncomputable def t (s : ℕ) : R s := 1 + g s

local instance : CharP (R s) 2 :=
  charP_of_injective_ringHom (f := (AddMonoidAlgebra.singleZeroRingHom : ZMod 2 →+* R s))
    AddMonoidAlgebra.single_right_injective 2

private lemma t_pow : t s ^ (2 ^ s) = 0 := by
  rw [t, add_pow_expChar_pow, one_pow]
  have hg : g s ^ (2 ^ s) = 1 := by
    rw [g, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    rfl
  rw [hg, CharTwo.add_self_eq_zero]

private lemma exists_polynomial (b : R s) : ∃ p : (ZMod 2)[X], aeval (g s) p = b := by
  induction b using AddMonoidAlgebra.induction_on with
  | of i =>
    refine ⟨X ^ i.val, ?_⟩
    simp [g, AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  | add a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p + q, map_add ..⟩
  | smul c b hb =>
    obtain ⟨p, rfl⟩ := hb
    exact ⟨c • p, map_smul ..⟩

private lemma eval_X_sub_one : aeval (g s) (X - C (1 : ZMod 2)) = t s := by
  simp [t, CharTwo.sub_eq_add, add_comm]

/- A polynomial nonzero at `1` evaluates to a unit: the difference from `1`
is a multiple of the nilpotent element `t`. -/
private lemma eval_isUnit {q : (ZMod 2)[X]} (hq : q.eval 1 ≠ 0) : IsUnit (aeval (g s) q) := by
  have h1 : q.eval 1 = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hq
  obtain ⟨v, hv⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := 1)
  have he := congrArg (aeval (g s)) hv
  rw [h1, map_sub, map_mul, eval_X_sub_one, C_1, map_one] at he
  have hn : IsNilpotent (t s * aeval (g s) v) :=
    (Commute.all ..).isNilpotent_mul_right ⟨2 ^ s, t_pow⟩
  rw [sub_eq_iff_eq_add.mp he]
  exact hn.isUnit_add_one

private lemma reverse_t_associated : Associated (reverse (t s)) (t s) := by
  have hinv : reverse (g s) * g s = 1 := by
    simp [reverse, g, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  refine ⟨Units.mkOfMulEqOne (g s) (reverse (g s)) (by rw [mul_comm, hinv]), ?_⟩
  change reverse (1 + g s) * g s = 1 + g s
  rw [map_add, map_one, add_mul, one_mul, hinv, add_comm]

/- Reversal preserves association because it sends `t` to an associate of `t`. -/
private lemma reverse_associated (b : R s) : Associated (reverse b) b := by
  obtain ⟨p, rfl⟩ := exists_polynomial b
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨q, hfac, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  have hu := eval_isUnit (s := s) (q := q) (fun h ↦ hq (dvd_iff_isRoot.mpr h))
  have hb := congrArg (aeval (g s)) hfac
  rw [map_mul, map_pow, eval_X_sub_one] at hb
  rw [hb, map_mul, map_pow]
  exact reverse_t_associated.pow_pow.mul_mul
    ((associated_one_iff_isUnit.mpr (hu.map reverse)).trans (associated_one_iff_isUnit.mpr hu).symm)

/- In the binary cyclic group algebra of order `2 ^ s`, zero norm implies zero square. -/
private theorem binary_sq_zero (b : R s) (h : b * reverse b = 0) : b ^ 2 = 0 := by
  obtain ⟨c, hc⟩ := (reverse_associated b).dvd
  calc
    b ^ 2 = b * b := pow_two b
    _ = b * (reverse b * c) := congrArg (b * ·) hc
    _ = 0 := by rw [← mul_assoc, h, zero_mul]

end

section

open AddMonoidAlgebra

private lemma half_lt_modulus (s : ℕ) : 2 ^ s < 2 ^ (s + 1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos s
  omega

/- Doubling identifies precisely the two indices separated by a half-period. -/
private lemma double_eq_double_iff (s : ℕ) (j i : ZMod (2 ^ (s + 1))) :
    j + j = i + i ↔ j = i ∨ j = i + (2 ^ s : ℕ) := by
  have hhalf : 2 * (j - i).val = 2 ^ (s + 1) ↔
      (j - i).val = ((2 ^ s : ℕ) : ZMod (2 ^ (s + 1))).val := by
    rw [ZMod.val_natCast_of_lt (half_lt_modulus s)]
    have := pow_succ (2 : ℕ) s
    omega
  calc
    j + j = i + i ↔ (j - i) + (j - i) = 0 := by
      rw [← sub_eq_zero (a := j + j), show j + j - (i + i) = (j - i) + (j - i) by abel]
    _ ↔ -(j - i) = j - i := neg_eq_iff_add_eq_zero.symm
    _ ↔ j - i = 0 ∨ 2 * (j - i).val = 2 ^ (s + 1) := ZMod.neg_eq_self_iff _
    _ ↔ j = i ∨ j = i + (2 ^ s : ℕ) := by
      rw [sub_eq_zero, hhalf, (ZMod.val_injective _).eq_iff, sub_eq_iff_eq_add, add_comm i]

/- Zero binary autocorrelations force opposite entries to agree. -/
private theorem binary_half_period (s : ℕ) (b : ZMod (2 ^ (s + 1)) → ZMod 2)
    (hc : ∀ t, (∑ i, b i * b (i + t)) = 0) :
    ∀ i, b i = b (i + (2 ^ s : ℕ)) := by
  classical
  let x : AddMonoidAlgebra (ZMod 2) (ZMod (2 ^ (s + 1))) := ∑ j, AddMonoidAlgebra.single j (b j)
  have hx (j) : x.coeff j = b j := by
    simp [x, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hrev : mapDomainRingHom (ZMod 2) (-AddMonoidHom.id _) x =
      ∑ j, AddMonoidAlgebra.single (-j) (b j) := by
    simp [x, mapDomainRingHom_apply]
  have hsquare := binary_sq_zero (s := s + 1) x (by
    change x * mapDomainRingHom (ZMod 2) (-AddMonoidHom.id _) x = 0
    ext t
    rw [hrev, Finset.mul_sum]
    simpa [Finsupp.finsetSum_apply, hx, mul_comm, add_comm] using hc t)
  intro i
  have hne : i ≠ i + (2 ^ s : ℕ) := by
    intro he
    have hz : ((2 ^ s : ℕ) : ZMod (2 ^ (s + 1))) = 0 := add_eq_left.mp he.symm
    have hval := ZMod.val_natCast_of_lt (half_lt_modulus s)
    rw [hz, ZMod.val_zero] at hval
    have := Nat.two_pow_pos s
    omega
  have hfiber : Finset.univ.filter (fun j => j + j = i + i) = {i, i + (2 ^ s : ℕ)} := by
    ext j
    simp [double_eq_double_iff]
  have : CharP (AddMonoidAlgebra (ZMod 2) (ZMod (2 ^ (s + 1)))) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by
      rw [natCast_def, ZMod.natCast_self, AddMonoidAlgebra.single_zero])
  have hb (r : ZMod 2) : r ^ 2 = r := by decide +revert
  apply CharTwo.add_eq_zero.mp
  calc
    b i + b (i + (2 ^ s : ℕ)) = ∑ j, if j + j = i + i then b j else 0 := by
      rw [← Finset.sum_filter, hfiber, Finset.sum_pair hne]
    _ = (x ^ 2).coeff (i + i) := by
      simp [x, sum_pow_char, two_mul, Finsupp.finsetSum_apply, Finsupp.single_apply, hb]
      exact Finset.sum_congr rfl fun _ _ => ite_cond_congr (propext eq_comm)
    _ = 0 := by rw [hsquare]; rfl

end

section

/- Binary half-periodicity of rows with vanishing autocorrelation implies congruence
modulo four at opposite positions of the original odd integer row. -/
private theorem center_mod_four (s : ℕ) (h8 : 8 ∣ 2 ^ (s + 1)) (r : ℤ) (hr : 4 ∣ r)
    (f : ZMod (2 ^ (s + 1)) → ℤ) (hf : ∀ i, Odd (f i))
    (hcor : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then r ^ 2 else 0) :
    ∀ i, Int.ModEq 4 (f i) (f (i + (2 ^ s : ℕ))) := by
  classical
  choose B hB using hf
  have hcard : Fintype.card (ZMod (2 ^ (s + 1))) = 2 ^ (s + 1) := ZMod.card _
  have h8' : (8 : ℤ) ∣ (Fintype.card (ZMod (2 ^ (s + 1))) : ℤ) := by
    exact_mod_cast hcard ▸ h8
  have hshift (i : ZMod (2 ^ (s + 1))) : ∑ t, f (i + t) = ∑ t, f t :=
    Equiv.sum_comp (Equiv.addLeft i) f
  -- Sum all shifts before using the value of the autocorrelation at zero.
  have hsq : (∑ i, f i) ^ 2 = r ^ 2 := calc
    (∑ i, f i) ^ 2 = ∑ t, ∑ i, f i * f (i + t) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hshift]
      rw [← Finset.sum_mul, pow_two]
    _ = r ^ 2 := by simp [hcor]
  have hsign : (∑ i, f i) = r ∨ (∑ i, f i) = -r := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hsum : (∑ i, f i) = 2 * (∑ i, B i) + Fintype.card (ZMod (2 ^ (s + 1))) := by
    simp only [hB, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have heven : (2 : ℤ) ∣ ∑ i, B i := by omega
  have hr8 : (8 : ℤ) ∣ r ^ 2 := by
    obtain ⟨k, hk⟩ := hr
    exact ⟨2 * k ^ 2, by rw [hk]; ring⟩
  have hcenter (t : ZMod (2 ^ (s + 1))) : (2 : ℤ) ∣ ∑ i, B i * B (i + t) := by
    have htranslate : ∑ i, B (i + t) = ∑ i, B i := Equiv.sum_comp (Equiv.addRight t) B
    have hexpand : (∑ i, f i * f (i + t)) = Fintype.card (ZMod (2 ^ (s + 1))) +
        4 * (∑ i, B i) + 4 * (∑ i, B i * B (i + t)) := calc
      _ = ∑ i, (1 + 2 * B i + 2 * B (i + t) + 4 * (B i * B (i + t))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hB i, hB (i + t)]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htranslate, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
        ring
    rw [hcor] at hexpand
    split at hexpand <;> omega
  have hbinary (t : ZMod (2 ^ (s + 1))) : ∑ i, (B i : ZMod 2) * (B (i + t) : ZMod 2) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, B i * B (i + t)) 2).2 (hcenter t)
    simpa only [Int.cast_sum, Int.cast_mul] using h
  intro i
  have hop := binary_half_period s (fun j ↦ (B j : ZMod 2)) hbinary i
  have h := (ZMod.intCast_eq_intCast_iff' _ _ 2).1 hop
  rw [hB i, hB (i + (2 ^ s : ℕ))]
  unfold Int.ModEq
  omega

end

section

open Finset

/- Reduction from the cyclic group of order `q * k` to the one of order `q`. -/
private abbrev cyclicQuotient (q k : ℕ) : ZMod (q * k) →+* ZMod q :=
  ZMod.castHom (dvd_mul_right q k) (ZMod q)

variable {q k : ℕ} [NeZero q] [NeZero (q * k)]

/- The coefficient at `j` is the sum of the coefficients whose indices reduce to `j`. -/
private def cyclicPush (f : ZMod (q * k) → ℤ) (j : ZMod q) : ℤ :=
  ∑ x with cyclicQuotient q k x = j, f x

omit [NeZero q] in
private lemma sum_shift_fiber (f : ZMod (q * k) → ℤ) (x : ZMod (q * k)) (t : ZMod q) :
    (∑ y with cyclicQuotient q k y = cyclicQuotient q k x + t, f y) =
      ∑ s with cyclicQuotient q k s = t, f (x + s) := by
  symm
  apply Finset.sum_equiv (Equiv.addLeft x)
  · intro s
    simp only [mem_filter, mem_univ, true_and]
    change _ ↔ cyclicQuotient q k (x + s) = _
    rw [map_add, add_right_inj]
  · intro s _
    rfl

/- Autocorrelation after projection is the fibre sum of the original autocorrelation. -/
private lemma cyclicPush_autocorrelation (f : ZMod (q * k) → ℤ) (t : ZMod q) :
    ∑ j, cyclicPush f j * cyclicPush f (j + t) =
      cyclicPush (fun s ↦ ∑ x, f x * f (x + s)) t := by
  let p := cyclicQuotient q k
  calc
    _ = ∑ j, ∑ x with p x = j, f x * cyclicPush f (p x + t) := by
      apply sum_congr rfl
      intro j _
      rw [cyclicPush, sum_mul]
      exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
    _ = ∑ x, f x * cyclicPush f (p x + t) := sum_fiberwise univ p _
    _ = ∑ x, ∑ s with p s = t, f x * f (x + s) := by
      apply sum_congr rfl
      intro x _
      rw [cyclicPush, sum_shift_fiber, mul_sum]
    _ = _ := Finset.sum_comm

/- A delta autocorrelation descends with the same coefficient at zero. -/
private lemma cyclicPush_delta (f : ZMod (q * k) → ℤ) (N : ℤ)
    (h : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then N else 0) (t : ZMod q) :
    ∑ j, cyclicPush f j * cyclicPush f (j + t) = if t = 0 then N else 0 := by
  rw [cyclicPush_autocorrelation, cyclicPush]
  simp_rw [h]
  simp only [sum_ite_eq', mem_filter, mem_univ, true_and, map_zero, eq_comm (a := (0 : ZMod q))]

/- Starting from any lift, the fibre coefficients are spaced exactly `q` apart. -/
private lemma cyclicPush_eq_sum_lift (f : ZMod (q * k) → ℤ) {j : ZMod q} (x : ZMod (q * k))
    (hx : cyclicQuotient q k x = j) :
    cyclicPush f j = ∑ a : Fin k, f (x + ((q * a.val : ℕ) : ZMod (q * k))) := by
  subst j
  rw [cyclicPush, ← add_zero (cyclicQuotient q k x), sum_shift_fiber]
  symm
  have hq : 0 < q := NeZero.pos q
  refine sum_bij (fun a _ ↦ ((q * a.val : ℕ) : ZMod (q * k))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right q a.val)
  · intro a _ b _ hab
    apply Fin.ext
    have ha := Nat.mul_lt_mul_of_pos_left a.isLt hq
    have hb := Nat.mul_lt_mul_of_pos_left b.isLt hq
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at hv
    exact Nat.eq_of_mul_eq_mul_left hq hv
  · intro s hs
    have hz := (mem_filter.mp hs).2
    have hd : q ∣ s.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [← map_natCast (cyclicQuotient q k), ZMod.natCast_zmod_val]
      exact hz)
    obtain ⟨a, ha⟩ := hd
    have hlt := s.val_lt
    rw [ha] at hlt
    exact ⟨⟨a, Nat.lt_of_mul_lt_mul_left hlt⟩, mem_univ _, by
      simp only [← ha, ZMod.natCast_zmod_val]⟩

/- An odd number of odd coefficients gives an odd coefficient in the quotient. -/
private lemma cyclicPush_odd (f : ZMod (q * k) → ℤ) (hk : Odd k)
    (hf : ∀ i, Odd (f i)) (j : ZMod q) :
    Odd (cyclicPush f j) := by
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (dvd_mul_right q k) j
  rw [cyclicPush_eq_sum_lift f x hx, ← ZMod.intCast_eq_one_iff_odd, Int.cast_sum]
  simpa [fun i ↦ (hf i).intCast_zmod_two] using hk.natCast_zmod_two

/- For a double cover, summing the fibre pairs a lift with its translate by `q`. -/
private lemma cyclicPush_two (f : ZMod (q * 2) → ℤ) {j : ZMod q} (x : ZMod (q * 2))
    (hx : cyclicQuotient q 2 x = j) :
    cyclicPush f j = f x + f (x + (q : ZMod (q * 2))) := by
  rw [cyclicPush_eq_sum_lift f x hx, Fin.sum_univ_two]
  simp

private lemma project_odd (f : ZMod (q * k) → ℤ) (N : ℤ) (hk : Odd k) (hf : ∀ i, Odd (f i))
    (h : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then N else 0) :
    ∃ g : ZMod q → ℤ, (∀ j, Odd (g j)) ∧
      ∀ t, ∑ j, g j * g (j + t) = if t = 0 then N else 0 :=
  ⟨cyclicPush f, cyclicPush_odd f hk hf, cyclicPush_delta f N h⟩

private lemma fold_even (f : ZMod (q * 2) → ℤ) (r : ℤ) (hf : ∀ i, Odd (f i))
    (hm : ∀ i, f i ≡ f (i + (q : ZMod (q * 2))) [ZMOD 4])
    (h : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then (2 * r) ^ 2 else 0) :
    ∃ g : ZMod q → ℤ, (∀ j, Odd (g j)) ∧
      ∀ t, ∑ j, g j * g (j + t) = if t = 0 then r ^ 2 else 0 := by
  let g := fun j ↦ cyclicPush f j / 2
  have hp (j : ZMod q) : Odd (g j) ∧ cyclicPush f j = 2 * g j := by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective (dvd_mul_right q 2) j
    obtain ⟨a, ha⟩ := hf x
    have hm' := hm x
    change f x % 4 = f (x + (q : ZMod (q * 2))) % 4 at hm'
    dsimp [g]
    rw [cyclicPush_two f x hx]
    constructor
    · exact ⟨((f x + f (x + (q : ZMod (q * 2)))) / 4), by omega⟩
    · omega
  refine ⟨g, fun j ↦ (hp j).1, fun t ↦ ?_⟩
  have he := cyclicPush_delta f _ h t
  have hscale : 4 * (∑ j, g j * g (j + t)) = ∑ j, cyclicPush f j * cyclicPush f (j + t) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [(hp j).2, (hp (j + t)).2]; ring
  rw [he] at hscale
  by_cases ht : t = 0
  · rw [ite_eq_left ht] at hscale ⊢
    rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring] at hscale
    omega
  · rw [ite_eq_right ht] at hscale ⊢
    omega

end

-- Compress the double cover and divide both the row and its scalar parameter by two.
private lemma fold_step (s : ℕ) (r : ℤ) (h8 : 8 ∣ 2 ^ (s + 1)) (hr : 4 ∣ r)
    (f : ZMod (2 ^ (s + 1)) → ℤ) (hf : ∀ i, Odd (f i))
    (hc : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then r ^ 2 else 0) :
    ∃ g : ZMod (2 ^ s) → ℤ, (∀ i, Odd (g i)) ∧
      ∀ t, ∑ i, g i * g (i + t) = if t = 0 then (r / 2) ^ 2 else 0 := by
  have h4 := center_mod_four s h8 r hr f hf hc
  have he : 2 * (r / 2) = r := by omega
  apply fold_even (q := 2 ^ s) f (r / 2) hf h4
  intro t
  rw [he]
  convert! hc t using 2

section

-- Read two rows of the Gram equation. Reversing the indexing once makes the lag positive.
private lemma integer_row {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (h : (circulant v).IsHadamard) :
    ∃ f : ZMod n → ℤ, (∀ i, Odd (f i)) ∧
      ∀ t, ∑ i, f i * f (i + t) = if t = 0 then (n : ℤ) else 0 := by
  classical
  have hsign (i : ZMod n) : v (-i) = 1 ∨ v (-i) = -1 := by
    have hu := (h.apply_mem (-i) 0).1
    have hs : v (-i) * v (-i) = 1 := by simpa using hu
    exact (sq_eq_one_iff).mp (by simpa [pow_two] using hs)
  let f (i : ZMod n) : ℤ := if v (-i) = 1 then 1 else -1
  have hf (i) : (f i : ℝ) = v (-i) := by rcases hsign i with h | h <;> norm_num [f, h]
  refine ⟨f, (fun i => ?_), ?_⟩
  · dsimp [f]; split <;> decide
  · intro t
    have e := congrArg (fun M : Matrix (ZMod n) (ZMod n) ℝ => M 0 (-t)) h.mul_conjTranspose
    have hg : ∑ i, v (-i) * v (-(i + t)) = if t = 0 then (n : ℝ) else 0 := by
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        neg_add_rev, sub_eq_add_neg, eq_comm, mul_comm] using e
    simp only [← hf] at hg
    by_cases ht : t = 0 <;> simp only [ht, reduceIte] at hg ⊢ <;> exact_mod_cast hg

private lemma odd_sq_mod_eight (x : ℤ) (hx : Odd x) : (x : ZMod 8)^2 = 1 := by
  obtain ⟨b, hb⟩ := hx
  have h : ∀ t : ZMod 8, (2 * t + 1) ^ 2 = 1 := by decide
  rw [hb]; push_cast; exact h _

-- A normalized row of length divisible by eight cannot have every coefficient odd
-- and squared length four times an odd square.
private lemma no_terminal {n : ℕ} [NeZero n] (h8 : 8 ∣ n) {v : ℕ} (hv : Odd v)
    (f : ZMod n → ℤ) (hf : ∀ i, Odd (f i))
    (hc : ∀ t, ∑ i, f i * f (i + t) = if t = 0 then ((2 * v : ℕ) : ℤ) ^ 2 else 0) : False := by
  have he : ∑ i, (f i) ^ 2 = ((2 * v : ℕ) : ℤ) ^ 2 := by simpa [pow_two] using hc 0
  have h8v : Odd (v : ℤ) := by exact_mod_cast hv
  have hs := congrArg (fun a : ℤ => (a : ZMod 8)) he
  push_cast at hs
  simp only [fun i => odd_sq_mod_eight (f i) (hf i), Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one] at hs
  have ht : (n : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff n 8).mpr h8
  have hv' := odd_sq_mod_eight (v : ℤ) h8v
  push_cast at hv'
  rw [ht, mul_pow, hv'] at hs
  norm_num at hs
  exact (by decide : (0 : ZMod 8) ≠ 4) hs

-- For u=2^a v with v odd, m stages remain. At stage m the length is 2^(a+2+m)
-- and the scalar in the autocorrelation equation is (2^(m+1) v)^2.
private lemma descend {a v : ℕ} (ha : 0 < a) (hv : Odd v) :
    ∀ (m : ℕ) (f : ZMod (2 ^ (a + 2 + m)) → ℤ), (∀ i, Odd (f i)) →
      (∀ t, ∑ i, f i * f (i + t) = if t = 0 then ((2 : ℤ) ^ (m + 1) * v) ^ 2 else 0) → False := by
  intro m
  induction m with
  | zero =>
    intro f hf hc
    have h8 : 8 ∣ 2 ^ (a + 2) := by
      exact (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
    exact no_terminal h8 hv f hf (by simpa using hc)
  | succ m ih =>
    intro f hf hc
    let s := a + 2 + m
    have hd : 8 ∣ 2 ^ (s + 1) := by
      exact (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by dsimp [s]; omega)
    have h4 : (4 : ℤ) ∣ 2 ^ (m + 1 + 1) * (v : ℤ) := by use 2 ^ m * v; ring
    obtain ⟨g, hg, he⟩ := fold_step s (2 ^ (m + 1 + 1) * v) hd h4 f hf hc
    apply ih g hg
    have norm : (2 ^ (m + 1 + 1) * (v : ℤ)) / 2 = 2 ^ (m + 1) * v := by
      rw [pow_succ, mul_right_comm (2 ^ (m + 1)) 2 (v : ℤ)]
      omega
    simpa only [norm] using he

end

end CirculantOddness

open CirculantOddness in
/-- **The square parameter of a real circulant Hadamard matrix is odd.**
If a real circulant Hadamard matrix has positive order $n=4u^2$, then $u$ is odd. The
circulant generator need not be symmetric.

Source: R. J. Turyn, *Character sums and difference sets*, Pacific J. Math. 15 (1965), 319–346,
[Theorem 8 and its corollary, pp. 335–336](https://doi.org/10.2140/pjm.1965.15.319), for the
cyclic difference-set obstruction.

Source: K. H. Leung and B. Schmidt, *New restrictions on possible
orders of circulant Hadamard matrices*, Des. Codes Cryptogr. 64 (2012), 143–151,
[author's copy](https://personal.ntu.edu.sg/bernhard/Publications/pub/chdm.pdf), §1, Result 1.2,
p. 2, for the oddness condition. The binary cyclic group-algebra descent is derived here. -/
public theorem IsHadamard.odd_of_circulant_order_four_mul_sq {n u : ℕ} [NeZero n]
    {v : ZMod n → ℝ} (h : (circulant v).IsHadamard) (hn : n = 4 * u ^ 2) : Odd u := by
  classical
  have hu : u ≠ 0 := by intro hu; have := NeZero.ne n; simp_all
  obtain ⟨a, w, hw, he⟩ := Nat.exists_eq_two_pow_mul_odd hu
  by_cases ha : a = 0
  · simpa [he, ha] using hw
  · have hlen : n = 2 ^ (a + 2 + a) * w ^ 2 := by
      rw [hn, he, pow_add, pow_add]; ring
    clear hn
    subst n
    obtain ⟨f, hodd, hcorr⟩ := integer_row v h
    let q := 2 ^ (a + 2 + a)
    have : NeZero q := ⟨by dsimp [q]; positivity⟩
    obtain ⟨g, hg, hgc⟩ := project_odd (q := q) (k := w ^ 2) f (↑(q * w ^ 2) : ℤ)
      (hw.pow) hodd hcorr
    exfalso
    apply descend (Nat.pos_of_ne_zero ha) hw a g hg
    have hscale : (↑(q * w ^ 2) : ℤ) = ((2 : ℤ) ^ (a + 1) * w) ^ 2 := by
      dsimp [q]; rw [pow_add, pow_add, pow_succ]; ring
    exact fun t => (hgc t).trans (by rw [hscale])

end Matrix
