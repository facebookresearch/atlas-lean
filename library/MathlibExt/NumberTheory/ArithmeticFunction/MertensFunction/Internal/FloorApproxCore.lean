/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.MertensFunction.FloorApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The floor-function certificate for the linear Mertens bound (internal)

Packed arithmetic, the coefficient lists `pos` and `neg`, and the invariant `state` that
`MertensFunction.LinearBound` carries over `2^20` steps; `grow` extends it by one block that
passes the kernel test `ok`. The kernel tests themselves are in the `FloorApproxBlocks` modules.
-/

namespace MetaMathlibExt.FloorApprox.Internal

open Finset

section Packing

/-- The packing base `2^40`. -/
@[expose] public def B : ℕ := 1099511627776
/-- The digit offset `2^39`. -/
@[expose] public def C : ℕ := 549755813888
/-- The natural number with `l` base-`2^40` digits, each equal to `1`. -/
@[expose] public def ones (l : ℕ) := (B ^ l - 1) / (B - 1)
private def vec (l : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range l, f i * B ^ i

/-- `∑ |g i|` when the first `l ≤ 8192` digits of `u` are `2^39 + g i` with `|g i| ≤ 10^8`. -/
@[expose] public def total (l u : ℕ) :=
  let t := ones l
  let s := ((u >>> 39) &&& t)
  let v := u &&& (s * (B - 1))
  (2 * (v + C * (t - s)) - u - C * t) % (B - 1)

private lemma ones_sum (l : ℕ) : ones l = ∑ i ∈ range l, B ^ i :=
  (Nat.geomSum_eq (show 2 ≤ B by decide) l).symm

private lemma vec_zero (f : ℕ → ℕ) : vec 0 f = 0 := by simp [vec]

private lemma vec_succ (l : ℕ) (f : ℕ → ℕ) :
    vec (l + 1) f = f 0 + vec l (fun i => f (i + 1)) * B := by
  unfold vec
  rw [sum_range_succ', sum_mul]
  simp only [pow_succ, ← mul_assoc, pow_zero, mul_one, add_comm]

private lemma vec_add (l : ℕ) (f g : ℕ → ℕ) :
    vec l (fun i => f i + g i) = vec l f + vec l g := by
  simp only [vec, add_mul, sum_add_distrib]

private lemma vec_mul (l c : ℕ) (f : ℕ → ℕ) :
    vec l (fun i => c * f i) = c * vec l f := by simp only [vec, mul_assoc, mul_sum]

private lemma vec_const (l c : ℕ) : vec l (fun _ => c) = c * ones l := by
  rw [vec, ones_sum, mul_sum]

private lemma vec_bound {l : ℕ} {f : ℕ → ℕ} (hf : ∀ i < l, f i < B) : vec l f < B ^ l := by
  have h : vec l f ≤ (B - 1) * ones l := by
    rw [vec, ones_sum, mul_sum]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (by have := hf i (mem_range.mp hi); omega)
  have hp : 0 < B ^ l := pow_pos (by decide) _
  rw [ones] at h
  exact (h.trans (Nat.mul_div_le _ _)).trans_lt (by omega)

private lemma digit {l i : ℕ} (h : i < l) {f : ℕ → ℕ} (hf : ∀ j < l, f j < B) :
    vec l f / B ^ i % B = f i := by
  induction l generalizing i f with
  | zero => omega
  | succ l ih =>
    rw [vec_succ]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt (hf _ (by omega)), zero_add]
      exact ih (by omega) (fun j hj => hf _ (by omega))

private lemma digits_sum (x l : ℕ) :
    x % B ^ l = vec l (fun i => x / B ^ i % B) := by
  unfold vec
  induction l with
  | zero => simp [Nat.mod_one]
  | succ l ih => rw [Nat.mod_pow_succ, ih, sum_range_succ, mul_comm (B ^ l)]

private lemma select {l : ℕ} (x : ℕ) {g : ℕ → ℕ} (hg : ∀ j < l, g j < B) :
    x &&& vec l g = vec l (fun i => x / B ^ i % B &&& g i) := by
  have hlt : x &&& vec l g < B ^ l := Nat.and_le_right.trans_lt (vec_bound hg)
  rw [← Nat.mod_eq_of_lt hlt, digits_sum]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [show (x &&& vec l g) / B ^ i % B = (x / B ^ i % B) &&& (vec l g / B ^ i % B) by
    rw [show B = 2 ^ 40 by decide, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow],
    digit (mem_range.mp hi) hg]

private def flags (f : ℕ → ℕ) (i : ℕ) := if C ≤ f i then 1 else 0

private lemma sign {l : ℕ} {f : ℕ → ℕ} (hf : ∀ i < l, f i < B) :
    (vec l f >>> 39) &&& ones l = vec l (flags f) := by
  rw [show ones l = vec l (fun _ => 1) by rw [vec_const, one_mul],
    select _ (by intros; decide)]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  have h : (vec l f >>> 39) / B ^ i % B &&& 1 = f i / C := by
    rw [Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (show 2 ∣ B by decide),
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, mul_comm (2 ^ 39),
      ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,
      show 2 ^ 39 * 2 = B by decide, digit (mem_range.mp hi) hf]
    rfl
  rw [h, flags]
  have hb := hf i (mem_range.mp hi)
  unfold B at hb
  unfold C
  split <;> congr 1 <;> omega

private lemma positive_part {l : ℕ} {f : ℕ → ℕ} (hf : ∀ i < l, f i < B) :
    vec l f &&& (vec l (flags f) * (B - 1)) = vec l (fun i => f i * flags f i) := by
  rw [mul_comm _ (B - 1), ← vec_mul]
  have h : ∀ j < l, (B - 1) * flags f j < B := by
    intro j _; unfold flags; split <;> simp [B]
  rw [select _ h]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [digit (mem_range.mp hi) hf]
  unfold flags
  split
  · rw [mul_one, mul_one, show B - 1 = 2 ^ 40 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show (2 : ℕ) ^ 40 = B by decide,
      Nat.mod_eq_of_lt (hf i (mem_range.mp hi))]
  · simp

private lemma total_eq {l : ℕ} {f : ℕ → ℕ} {g : ℕ → ℤ} (hl : l ≤ 8192)
    (hf : ∀ i < l, (f i : ℤ) = C + g i) (hg : ∀ i < l, (g i).natAbs ≤ 100000000) :
    total l (vec l f) = ∑ i ∈ range l, (g i).natAbs := by
  have hb : ∀ i < l, f i < B := by
    intro i hi
    have h := hf i hi
    unfold C at h
    have := hg i hi
    unfold B; omega
  have hs : vec l (flags f) ≤ ones l := by
    rw [vec, ones_sum]
    apply sum_le_sum
    intro i _
    unfold flags; split <;> simp
  have he : 2 * (vec l (fun i => f i * flags f i) + C * ones l) =
      vec l (fun i => (g i).natAbs) + vec l f + C * ones l + 2 * C * vec l (flags f) := by
    rw [← vec_const, ← vec_mul, ← vec_add, ← vec_mul, ← vec_add, ← vec_add, ← vec_add]
    refine sum_congr rfl fun i hi => ?_
    have h := hf i (mem_range.mp hi)
    apply congrArg (· * B ^ i)
    dsimp only
    unfold flags
    split <;> simp only [mul_one, mul_zero] <;> omega
  rw [total, sign hb, positive_part hb]
  rw [Nat.mul_sub, ← Nat.add_sub_assoc (Nat.mul_le_mul_left C hs), Nat.mul_sub,
    show 2 * (C * vec l (flags f)) = 2 * C * vec l (flags f) by ring, he]
  have hval : ∀ a b c d : ℕ, a + b + c + d - d - b - c = a := by intros; omega
  rw [hval]
  unfold vec
  rw [sum_nat_mod]
  have hm : ∀ i ∈ range l, (g i).natAbs * B ^ i % (B - 1) = (g i).natAbs := by
    intro i hi
    rw [Nat.mul_mod, Nat.pow_mod, show B % (B - 1) = 1 by decide, one_pow,
      show 1 % (B - 1) = 1 by decide, mul_one, Nat.mod_mod]
    exact Nat.mod_eq_of_lt ((hg i (mem_range.mp hi)).trans_lt (by decide))
  rw [sum_congr rfl hm]
  refine Nat.mod_eq_of_lt ?_
  calc
    _ ≤ ∑ _i ∈ range l, 100000000 := sum_le_sum fun i hi => hg i (mem_range.mp hi)
    _ < _ := by simp [B]; omega

end Packing

section Blocks

/-- `rep d k m = ∑_{i < m} (2^(40 d))^i`, computed by `k` rounds of halving. -/
@[expose] public def rep (d : ℕ) : ℕ → ℕ → ℕ
  | 0, m => (B ^ (d * m) - 1) / (B ^ d - 1)
  | k + 1, m => if m ≤ 1 then m else
    let j := m / 2
    let x := rep d k j
    let y := x + (x <<< (40 * d * j))
    if m % 2 = 0 then y else 1 + (y <<< (40 * d))

private lemma rep_sum {d : ℕ} (hd : 0 < d) (k m : ℕ) :
    rep d k m = ∑ i ∈ range m, (B ^ d) ^ i := by
  induction k generalizing m with
  | zero =>
    have h : 2 ≤ B ^ d := (show 2 ≤ B ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [rep, pow_mul, Nat.geomSum_eq h]
  | succ k ih =>
    rw [rep]
    split
    · interval_cases m <;> simp
    · let F := fun m => ∑ i ∈ range m, (B ^ d) ^ i
      have he : F (m / 2) + (F (m / 2) <<< (40 * d * (m / 2))) = F (m / 2 + m / 2) := by
        unfold F
        rw [Nat.shiftLeft_eq, pow_mul, pow_mul, show 2 ^ 40 = B by decide,
          sum_range_add, sum_mul]
        simp only [pow_add, mul_comm]
      have hs (j : ℕ) : 1 + (F j <<< (40 * d)) = F (j + 1) := by
        unfold F
        rw [Nat.shiftLeft_eq, pow_mul, show 2 ^ 40 = B by decide,
          sum_range_succ', pow_zero, sum_mul, add_comm 1]
        simp only [pow_succ]
      change (if m % 2 = 0 then rep d k (m/2) + (rep d k (m/2) <<< (40*d*(m/2))) else
        1 + ((rep d k (m/2) + (rep d k (m/2) <<< (40*d*(m/2)))) <<< (40*d))) = F m
      rw [show rep d k (m/2) = F (m/2) from ih _, he, hs]
      split <;> congr 1 <;> omega

/-- The multiples of `d` among `n + 1, …, n + l`, one base-`2^40` digit each. -/
@[expose] public def mask (n l d : ℕ) :=
  let r := n % d
  let k := (r + l) / d
  if k = 0 then 0 else rep d 16 k <<< (40 * (d - 1 - r))

private lemma mask_eq (n l : ℕ) {d : ℕ} (hd : 0 < d) :
    mask n l d = ∑ i ∈ range l, if d ∣ n + i + 1 then B ^ i else 0 := by
  have he : mask n l d = B ^ (d - 1 - n % d) *
      ∑ i ∈ range ((n % d + l) / d), (B ^ d) ^ i := by
    unfold mask
    dsimp only
    split
    · rename_i h; simp [h]
    · rw [rep_sum hd, Nat.shiftLeft_eq, pow_mul, show 2 ^ 40 = B by decide, mul_comm]
  rw [he]
  clear he
  induction l with
  | zero => simp [Nat.div_eq_of_lt (Nat.mod_lt n hd)]
  | succ k ih =>
    have he : d ∣ n % d + k + 1 ↔ d ∣ n + k + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, add_assoc, add_assoc n, Nat.mod_add_mod]
    rw [sum_range_succ (fun i => if d ∣ n + i + 1 then B ^ i else 0), ← ih,
      ← add_assoc, Nat.succ_div, if_congr he rfl rfl]
    by_cases h : d ∣ n + k + 1
    · rw [ite_eq_left h, ite_eq_left h, sum_range_succ, mul_add, ← pow_mul, ← pow_add]
      have hm := Nat.mul_div_cancel' (he.mpr h)
      rw [Nat.succ_div, ite_eq_left (he.mpr h), mul_add, mul_one] at hm
      have hmod := Nat.mod_lt n hd
      rw [show d - 1 - n % d + d * ((n % d + k) / d) = k by omega]
    · simp [h]

/-- The jumps of `∑_{a ∈ p} ⌊m / a⌋` over `m = n + 1, …, n + l`, one digit each. -/
@[expose] public def pack (p : List ℕ) (n l : ℕ) := (p.map (mask n l)).sum
private def jump (p : List ℕ) (n : ℕ) :=
  (p.map fun d => if d ∣ n + 1 then 1 else 0).sum

private lemma jump_le (p : List ℕ) (n : ℕ) : jump p n ≤ p.length := by
  induction p with
  | nil => simp [jump]
  | cons d p ih =>
    simp only [jump, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

private lemma jump_add (p : List ℕ) (n : ℕ) : quot p (n + 1) = quot p n + jump p n := by
  induction p with
  | nil => simp [quot, jump]
  | cons d p ih =>
    simp only [quot, jump, List.map_cons, List.sum_cons] at *
    rw [Nat.succ_div, ih]; omega

private lemma pack_eq (p : List ℕ) (hp : ∀ d ∈ p, 0 < d) (n l : ℕ) :
    pack p n l = vec l (fun i => jump p (n + i)) := by
  induction p with
  | nil => simp [pack, vec, jump]
  | cons d p ih =>
    simp only [List.forall_mem_cons] at hp
    have he : pack (d :: p) n l = mask n l d + pack p n l := by simp [pack]
    rw [he, mask_eq n l hp.1, ih hp.2]
    simp only [jump, List.map_cons, List.sum_cons, vec, add_mul, sum_add_distrib, ite_mul,
      one_mul, zero_mul]

private lemma jump_res (p q : List ℕ) (n : ℕ) :
    res p q (n + 1) = res p q n + jump p n - jump q n := by
  rw [res, res, jump_add, jump_add]; push_cast; ring

private lemma jump_bounds {p q : List ℕ} (hp : p.length ≤ 1103) (hq : q.length ≤ 1103)
    (n i : ℕ) : (res p q (n + i + 1) - res p q (n + i)).natAbs ≤ 1103 ∧
    (res p q (n + i + 1)).natAbs ≤ (res p q n).natAbs + (i + 1) * 1103 := by
  have hd (a : ℕ) : (res p q (a + 1) - res p q a).natAbs ≤ 1103 := by
    rw [jump_res]; have := jump_le p a; have := jump_le q a; omega
  refine ⟨hd _, ?_⟩
  induction i with
  | zero => rw [add_zero]; have := hd n; omega
  | succ i => have := hd (n + (i + 1)); rw [← add_assoc] at this ⊢; omega

private lemma vec_shift (l : ℕ) (f : ℕ → ℕ) :
    vec l f + f l * B ^ l = f 0 + vec l (fun i => f (i + 1)) * B := by
  rw [← vec_succ]
  exact (sum_range_succ _ _).symm

private lemma vec_congr {l : ℕ} {f g : ℕ → ℕ} (h : ∀ i < l, f i = g i) : vec l f = vec l g :=
  sum_congr rfl fun i hi => congrArg (· * B ^ i) (h i (mem_range.mp hi))

private lemma prefix_vec {l : ℕ} (f p q : ℕ → ℕ) (hf : ∀ i < l, f (i + 1) < B)
    (hq : ∀ i < l, q i < B) (he : ∀ i < l, f (i + 1) + q i = f i + p i) :
    ((f 0 + B ^ l + vec l p - vec l q) * ones l) % B ^ l =
      vec l (fun i => f (i + 1)) := by
  have hi := vec_congr he
  rw [vec_add, vec_add] at hi
  let g := vec l (fun i => f (i + 1))
  have hgb : g < B ^ l := vec_bound hf
  have hqb := vec_bound hq
  have hone : ones l * B + 1 = ones l + B ^ l := by
    rw [ones_sum, sum_mul, ← sum_range_succ (fun i => B ^ i)]
    simp only [sum_range_succ', pow_succ, pow_zero]
  have hx : f 0 + B ^ l + vec l p - vec l q + B * g = g + B ^ l + f l * B ^ l := by
    have h := vec_shift l f
    change g + _ = _ at hi
    change _ = f 0 + g * B at h
    rw [mul_comm g] at h
    omega
  have hmod : (f 0 + B ^ l + vec l p - vec l q + B * g) * ones l =
      (g + B ^ l + f l * B ^ l) * ones l := congrArg (· * ones l) hx
  have h₁ : (f 0 + B ^ l + vec l p - vec l q) * ones l + g * B ^ l =
      g + ((1 + f l) * ones l) * B ^ l := by
    linear_combination (norm := ring) hmod - g * hone
  have h₂ := congrArg (· % B ^ l) h₁
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgb] at h₂
  exact h₂

/-- With `a = r(n) + 2^39`: sums of `|r|`, `|r(m + 1) - r(m)|` over `l` steps; `r(n + l) + 2^39`. -/
@[expose] public def block (p q : List ℕ) (n l a : ℕ) :=
  let u := pack p n l
  let v := pack q n l
  let r := ((a + B ^ l + u - v) * ones l) % B ^ l
  let d := C * ones l + u - v
  (total l r, total l d, r / B ^ (l - 1) % B)

private lemma block_eq {p q : List ℕ} (hp : ∀ d ∈ p, 1 ≤ d) (hq : ∀ d ∈ q, 1 ≤ d)
    (hp' : p.length ≤ 1103) (hq' : q.length ≤ 1103) {n l a : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 8192)
    (ha : (a : ℤ) = C + res p q n) (hr : (res p q n).natAbs ≤ 1000000) :
    (block p q n l a).1 = ∑ i ∈ range l, (res p q (n + i + 1)).natAbs ∧
    (block p q n l a).2.1 = ∑ i ∈ range l, (res p q (n + i + 1) - res p q (n + i)).natAbs ∧
    ((block p q n l a).2.2 : ℤ) = C + res p q (n + l) := by
  let f := fun i => ((C : ℤ) + res p q (n + i)).toNat
  let u := fun i => jump p (n + i)
  let v := fun i => jump q (n + i)
  let d := fun i => C + u i - v i
  have hfb (i : ℕ) (hi : i ≤ l) : (res p q (n + i)).natAbs ≤ 100000000 := by
    cases i with
    | zero => simpa using hr.trans (by decide : 1000000 ≤ 100000000)
    | succ i =>
      rw [← add_assoc]
      have := (jump_bounds hp' hq' n i).2
      omega
  have he (i : ℕ) (hi : i ≤ l) : (f i : ℤ) = C + res p q (n + i) := by
    apply Int.toNat_of_nonneg
    have := hfb i hi
    unfold C; omega
  have hsmall (i : ℕ) (hi : i < l) : f (i + 1) < B := by
    have h := he (i + 1) hi
    have := hfb (i + 1) hi
    unfold C at h; unfold B; omega
  have hv (i : ℕ) : v i ≤ 1103 := (jump_le q _).trans hq'
  have hd (i : ℕ) : d i + v i = C + u i := by
    have := hv i; unfold d C; omega
  have hj (i : ℕ) (hi : i < l) : f (i + 1) + v i = f i + u i := by
    have h := he (i + 1) hi
    rw [← add_assoc n, jump_res] at h
    have := he i hi.le
    unfold u v; omega
  have heq : a = f 0 := by
    have := he 0 (by omega); rw [add_zero] at this; omega
  have hdv : C * ones l + vec l u - vec l v = vec l d := by
    have h := vec_congr (l := l) (f := fun i => d i + v i) (g := fun i => C + u i)
      (fun i _ => hd i)
    rw [vec_add, vec_add, vec_const] at h; omega
  have he' (i : ℕ) (hi : i < l) : (f (i + 1) : ℤ) = C + res p q (n + i + 1) := by
    rw [he _ hi, add_assoc n]
  have hd' (i : ℕ) (_ : i < l) :
      (d i : ℤ) = C + (res p q (n + i + 1) - res p q (n + i)) := by
    rw [jump_res]
    have h := hd i
    unfold v u at h; omega
  have hdec := prefix_vec f u v hsmall (fun i _ => (hv i).trans_lt (by decide)) hj
  unfold block
  rw [pack_eq p hp, pack_eq q hq, heq]
  simp only [← show u = (fun i => jump p (n + i)) from rfl,
    ← show v = (fun i => jump q (n + i)) from rfl, hdec, hdv]
  refine ⟨total_eq hl' he' ?_, total_eq hl' hd' ?_, ?_⟩
  · intro i hi; rw [add_assoc n]; exact hfb _ hi
  · exact fun i _ => (jump_bounds hp' hq' n i).1.trans (by decide)
  · rw [digit (by omega : l - 1 < l) hsmall, Nat.sub_add_cancel hl, he _ le_rfl]

end Blocks

section Data

/-- The first coefficient list of the certificate for `linear`. -/
@[expose] public def pos : List ℕ := [
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31, 37],
  [41, 42, 43, 47, 53, 59, 61, 66, 67, 70, 71, 73, 78],
  [79, 83, 89, 97, 101, 102, 103, 105, 107, 109, 110, 113, 114],
  [127, 130, 131, 137, 138, 139, 149, 151, 154, 157, 163, 165, 167],
  [170, 173, 174, 179, 181, 182, 186, 190, 191, 193, 195, 197, 199],
  [211, 222, 223, 227, 229, 230, 231, 233, 238, 239, 241, 246, 251],
  [255, 257, 258, 263, 266, 269, 271, 273, 277, 281, 282, 283, 285],
  [286, 290, 293, 307, 310, 311, 313, 317, 318, 322, 331, 337, 345],
  [347, 349, 353, 354, 357, 359, 366, 367, 370, 373, 374, 379, 383],
  [385, 389, 397, 399, 401, 402, 406, 409, 410, 418, 419, 421, 426],
  [429, 430, 431, 433, 434, 435, 438, 439, 442, 443, 449, 455, 457],
  [461, 463, 465, 467, 470, 474, 479, 483, 487, 491, 494, 498, 499],
  [503, 506, 509, 518, 521, 523, 530, 534, 541, 547, 555, 557, 561],
  [563, 569, 571, 574, 577, 582, 587, 590, 593, 595, 598, 599, 601],
  [602, 606, 607, 609, 610, 613, 615, 617, 618, 619, 627, 631, 638],
  [641, 642, 643, 645, 646, 647, 651, 653, 654, 658, 659, 661, 663],
  [665, 670, 673, 677, 678, 682, 683, 691, 701, 705, 709, 710, 715],
  [719, 727, 730, 733, 739, 741, 742, 743, 751, 754, 757, 759, 761],
  [762, 769, 773, 777, 782, 786, 787, 790, 795, 797, 805, 806, 809],
  [811, 814, 821, 822, 823, 826, 827, 829, 830, 834, 839, 853, 854],
  [857, 859, 861, 863, 874, 877, 881, 883, 885, 887, 890, 894, 897],
  [902, 903, 906, 907, 911, 915, 919, 929, 935, 937, 938, 941, 942],
  [946, 947, 953, 957, 962, 967, 969, 970, 971, 977, 978, 983, 986],
  [987, 991, 994, 997, 1001, 1002, 1005, 1009, 1010, 1013, 1015, 1019, 1021],
  [1022, 1023, 1030, 1031, 1033, 1034, 1038, 1039, 1045, 1049, 1051, 1054, 1061],
  [1063, 1065, 1066, 1069, 1070, 1074, 1085, 1086, 1087, 1090, 1091, 1093, 1095],
  [1097, 1102, 1103, 1105, 1106, 1109, 1113, 1117, 1118, 1123, 1129, 1130, 1131],
  [1146, 1151, 1153, 1158, 1162, 1163, 1166, 1171, 1173, 1178, 1181, 1182, 1185],
  [1187, 1193, 1194, 1201, 1209, 1213, 1217, 1221, 1222, 1223, 1229, 1231, 1235],
  [1237, 1239, 1245, 1246, 1249, 1258, 1259, 1265, 1266, 1270, 1277, 1279, 1281],
  [1283, 1289, 1291, 1295, 1297, 1298, 1301, 1303, 1307, 1309, 1310, 1311, 1319],
  [1321, 1327, 1334, 1335, 1338, 1342, 1353, 1358, 1361, 1362, 1367, 1370, 1373],
  [1374, 1378, 1381, 1390, 1394, 1398, 1399, 1406, 1407, 1409, 1414, 1419, 1423],
  [1426, 1427, 1429, 1433, 1434, 1435, 1439, 1442, 1443, 1446, 1447, 1451, 1453],
  [1455, 1459, 1462, 1463, 1471, 1474, 1479, 1481, 1483, 1487, 1489, 1490, 1491],
  [1493, 1495, 1498, 1499, 1505, 1506, 1510, 1511, 1515, 1523, 1526, 1531, 1533],
  [1534, 1542, 1543, 1545, 1547, 1549, 1551, 1553, 1558, 1559, 1562, 1567, 1570],
  [1571, 1578, 1579, 1581, 1582, 1583, 1586, 1595, 1597, 1598, 1599, 1601, 1605],
  [1606, 1607, 1609, 1613, 1614, 1615, 1619, 1621, 1626, 1627, 1630, 1634, 1635],
  [1637, 1645, 1653, 1657, 1659, 1662, 1663, 1667, 1669, 1670, 1677, 1686, 1693],
  [1695, 1697, 1698, 1699, 1702, 1705, 1709, 1721, 1723, 1729, 1730, 1733, 1738],
  [1741, 1742, 1743, 1747, 1749, 1753, 1758, 1759, 1767, 1771, 1777, 1778, 1783],
  [1786, 1787, 1789, 1790, 1798, 1801, 1802, 1810, 1811, 1823, 1826, 1831, 1833],
  [1834, 1842, 1846, 1847, 1855, 1861, 1866, 1867, 1869, 1871, 1873, 1877, 1878],
  [1879, 1885, 1886, 1887, 1889, 1898, 1901, 1902, 1905, 1907, 1910, 1913, 1918],
  [1930, 1931, 1933, 1946, 1947, 1949, 1951, 1955, 1958, 1965, 1970, 1973, 1978],
  [1979, 1986, 1987, 1990, 1993, 1997, 1999, 2001, 2003, 2006, 2011, 2013, 2014],
  [2015, 2017, 2022, 2027, 2029, 2035, 2037, 2039, 2053, 2054, 2055, 2063, 2065],
  [2067, 2069, 2074, 2081, 2082, 2083, 2085, 2086, 2087, 2089, 2091, 2093, 2094],
  [2099, 2109, 2110, 2111, 2113, 2114, 2118, 2121, 2129, 2131, 2134, 2135, 2137],
  [2139, 2141, 2143, 2146, 2153, 2154, 2158, 2161, 2162, 2163, 2179, 2185, 2193],
  [2198, 2202, 2203, 2207, 2211, 2213, 2221, 2222, 2230, 2233, 2235, 2237, 2238],
  [2239, 2242, 2243, 2247, 2251, 2255, 2261, 2265, 2266, 2267, 2269, 2270, 2273],
  [2274, 2278, 2281, 2282, 2287, 2289, 2290, 2293, 2294, 2297, 2298, 2301, 2309],
  [2310, 2311, 2314, 2318, 2330, 2333, 2334, 2337, 2338, 2339, 2341, 2343, 2345],
  [2347, 2351, 2354, 2355, 2357, 2365, 2371, 2373, 2377, 2378, 2379, 2381, 2382],
  [2383, 2387, 2389, 2390, 2393, 2397, 2398, 2399, 2405, 2406, 2409, 2410, 2411],
  [2414, 2417, 2422, 2423, 2431, 2437, 2438, 2441, 2445, 2447, 2451, 2454, 2459],
  [2465, 2467, 2473, 2477, 2482, 2485, 2486, 2494, 2503, 2505, 2506, 2510, 2514],
  [2521, 2522, 2526, 2531, 2534, 2539, 2542, 2543, 2546, 2549, 2551, 2553, 2555],
  [2557, 2570, 2579, 2585, 2586, 2591, 2593, 2595, 2598, 2607, 2609, 2613, 2617],
  [2621, 2626, 2630, 2633, 2634, 2635, 2639, 2647, 2657, 2658, 2659, 2663, 2665],
  [2666, 2667, 2671, 2674, 2677, 2678, 2679, 2683, 2685, 2686, 2687, 2689, 2690],
  [2693, 2694, 2697, 2698, 2699, 2702, 2703, 2707, 2710, 2711, 2713, 2714, 2715],
  [2717, 2719, 2726, 2729, 2730, 2731, 2737, 2739, 2741, 2742, 2749, 2751, 2753],
  [2755, 2758, 2765, 2766, 2767, 2769, 2770, 2774, 2777, 2778, 2782, 2786, 2789],
  [2791, 2794, 2795, 2797, 2801, 2802, 2803, 2806, 2810, 2819, 2821, 2822, 2829],
  [2830, 2833, 2834, 2837, 2843, 2847, 2849, 2851, 2857, 2861, 2865, 2874, 2877],
  [2879, 2882, 2887, 2895, 2897, 2903, 2905, 2909, 2914, 2915, 2917, 2919, 2922],
  [2927, 2930, 2937, 2938, 2939, 2945, 2946, 2953, 2954, 2955, 2957, 2963, 2967],
  [2969, 2971, 2985, 2994, 2999, 3001, 3002, 3009, 3011, 3014, 3018, 3019, 3021],
  [3023, 3026, 3034, 3037, 3041, 3049, 3054, 3055, 3058, 3059, 3061, 3067, 3070],
  [3074, 3079, 3081, 3082, 3083, 3089, 3109, 3110, 3111, 3115, 3119, 3121, 3122],
  [3126, 3129, 3130, 3137, 3138, 3145, 3154, 3157, 3163, 3165, 3167, 3169, 3170],
  [3171, 3178, 3181, 3182, 3187, 3191, 3201, 3203, 3206, 3209, 3217, 3219, 3221],
  [3229, 3237, 3243, 3245, 3246, 3251, 3253, 3257, 3259, 3262, 3266, 3271, 3278],
  [3282, 3286, 3289, 3297, 3298, 3299, 3301, 3302, 3307, 3310, 3311, 3313, 3319],
  [3322, 3323, 3329, 3331, 3333, 3335, 3342, 3343, 3345, 3346, 3347, 3355, 3358],
  [3359, 3361, 3363, 3367, 3370, 3371, 3373, 3374, 3378, 3382, 3389, 3391, 3395],
  [3399, 3405, 3406, 3407, 3413, 3414, 3417, 3422, 3423, 3426, 3433, 3434, 3435],
  [3441, 3445, 3449, 3451, 3454, 3457, 3461, 3462, 3463, 3467, 3469, 3470, 3471],
  [3477, 3478, 3485, 3490, 3491, 3495, 3499, 3502, 3507, 3511, 3514, 3515, 3517],
  [3522, 3526, 3527, 3529, 3530, 3531, 3533, 3535, 3538, 3539, 3541, 3547, 3553],
  [3557, 3558, 3559, 3562, 3565, 3567, 3570, 3571, 3581, 3583, 3585, 3586, 3590],
  [3593, 3594, 3597, 3598, 3605, 3606, 3607, 3613, 3614, 3615, 3617]].flatten

/-- The second coefficient list of the certificate for `linear`. -/
@[expose] public def neg : List ℕ := [
  [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39],
  [46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86],
  [87, 91, 93, 94, 95, 106, 111, 115, 118, 119, 122, 123, 129],
  [133, 134, 141, 142, 143, 145, 146, 155, 158, 159, 161, 166, 177],
  [178, 183, 185, 187, 194, 201, 202, 203, 205, 206, 209, 210, 213],
  [214, 215, 217, 218, 219, 221, 226, 235, 237, 247, 249, 253, 254],
  [259, 262, 265, 267, 274, 278, 287, 291, 295, 298, 299, 301, 302],
  [303, 305, 309, 314, 319, 321, 323, 326, 327, 329, 330, 334, 335],
  [339, 341, 346, 355, 358, 362, 365, 371, 377, 381, 382, 386, 390],
  [391, 393, 394, 395, 398, 403, 407, 411, 413, 415, 417, 422, 427],
  [437, 445, 446, 447, 451, 453, 454, 458, 462, 466, 469, 471, 473],
  [478, 481, 482, 485, 489, 493, 497, 501, 502, 505, 510, 511, 514],
  [515, 517, 519, 526, 527, 533, 535, 537, 538, 542, 543, 545, 546],
  [551, 553, 554, 559, 562, 565, 566, 570, 573, 579, 581, 583, 586],
  [589, 591, 597, 611, 614, 622, 623, 626, 629, 633, 634, 635, 649],
  [655, 662, 667, 669, 671, 674, 679, 681, 685, 687, 689, 690, 694],
  [695, 697, 698, 699, 703, 706, 707, 713, 714, 717, 718, 721, 723],
  [731, 734, 737, 745, 746, 749, 753, 755, 758, 763, 766, 767, 770],
  [771, 778, 779, 781, 785, 789, 791, 793, 794, 798, 799, 802, 803],
  [807, 813, 815, 817, 818, 831, 835, 838, 842, 843, 849, 851, 858],
  [862, 865, 866, 869, 870, 871, 878, 879, 886, 889, 893, 895, 898],
  [899, 901, 905, 910, 913, 914, 917, 921, 922, 923, 926, 930, 933],
  [934, 939, 943, 949, 951, 955, 958, 959, 965, 966, 973, 974, 979],
  [982, 985, 989, 993, 995, 998, 1003, 1006, 1007, 1011, 1018, 1027, 1037],
  [1041, 1042, 1043, 1046, 1047, 1055, 1057, 1059, 1067, 1073, 1077, 1079, 1081],
  [1082, 1094, 1099, 1101, 1110, 1111, 1114, 1115, 1119, 1121, 1122, 1126, 1133],
  [1135, 1137, 1138, 1139, 1141, 1142, 1145, 1147, 1149, 1154, 1155, 1157, 1159],
  [1165, 1167, 1169, 1174, 1177, 1186, 1189, 1190, 1191, 1195, 1198, 1199, 1202],
  [1203, 1205, 1207, 1211, 1214, 1218, 1219, 1226, 1227, 1230, 1234, 1238, 1241],
  [1243, 1247, 1253, 1254, 1255, 1257, 1261, 1262, 1263, 1267, 1271, 1273, 1282],
  [1285, 1286, 1290, 1293, 1294, 1299, 1302, 1306, 1313, 1315, 1317, 1318, 1322],
  [1326, 1329, 1330, 1333, 1337, 1339, 1343, 1345, 1346, 1347, 1349, 1351, 1354],
  [1355, 1357, 1363, 1365, 1366, 1371, 1379, 1382, 1383, 1385, 1387, 1389, 1391],
  [1393, 1397, 1401, 1402, 1403, 1405, 1410, 1411, 1415, 1417, 1418, 1430, 1437],
  [1438, 1441, 1454, 1457, 1461, 1465, 1466, 1469, 1473, 1477, 1478, 1482, 1486],
  [1497, 1501, 1502, 1507, 1509, 1513, 1514, 1517, 1518, 1522, 1527, 1529, 1535],
  [1537, 1538, 1541, 1546, 1554, 1555, 1561, 1563, 1565, 1569, 1574, 1577, 1585],
  [1589, 1590, 1591, 1594, 1603, 1610, 1618, 1622, 1623, 1631, 1633, 1639, 1641],
  [1642, 1643, 1646, 1649, 1651, 1654, 1655, 1658, 1661, 1671, 1673, 1678, 1679],
  [1685, 1687, 1689, 1691, 1703, 1706, 1707, 1711, 1713, 1714, 1717, 1718, 1722],
  [1726, 1727, 1731, 1735, 1739, 1745, 1751, 1754, 1757, 1761, 1762, 1763, 1765],
  [1766, 1769, 1770, 1774, 1779, 1781, 1785, 1793, 1794, 1795, 1797, 1799, 1803],
  [1806, 1807, 1814, 1817, 1819, 1821, 1822, 1829, 1830, 1835, 1837, 1838, 1839],
  [1841, 1843, 1851, 1853, 1857, 1858, 1865, 1870, 1874, 1882, 1883, 1891, 1893],
  [1894, 1895, 1897, 1903, 1906, 1909, 1914, 1915, 1919, 1921, 1923, 1927, 1929],
  [1934, 1937, 1938, 1939, 1941, 1942, 1943, 1945, 1954, 1957, 1959, 1961, 1963],
  [1966, 1967, 1969, 1974, 1977, 1981, 1982, 1983, 1985, 1991, 1994, 1995, 2002],
  [2005, 2010, 2018, 2019, 2021, 2026, 2030, 2031, 2033, 2038, 2041, 2042, 2045],
  [2046, 2047, 2049, 2051, 2059, 2062, 2066, 2071, 2073, 2077, 2078, 2090, 2095],
  [2098, 2101, 2102, 2103, 2105, 2117, 2119, 2122, 2123, 2126, 2127, 2130, 2138],
  [2145, 2147, 2149, 2155, 2157, 2159, 2165, 2167, 2170, 2171, 2173, 2174, 2177],
  [2181, 2182, 2183, 2186, 2189, 2190, 2191, 2194, 2195, 2199, 2201, 2206, 2210],
  [2215, 2217, 2218, 2219, 2226, 2227, 2229, 2231, 2234, 2245, 2246, 2249, 2253],
  [2257, 2258, 2262, 2263, 2271, 2279, 2283, 2285, 2291, 2302, 2305, 2306, 2307],
  [2315, 2317, 2319, 2321, 2323, 2326, 2327, 2329, 2335, 2342, 2346, 2353, 2359],
  [2361, 2362, 2363, 2369, 2370, 2374, 2386, 2391, 2395, 2402, 2407, 2413, 2415],
  [2418, 2419, 2426, 2427, 2429, 2433, 2434, 2435, 2442, 2443, 2446, 2449, 2453],
  [2455, 2458, 2461, 2462, 2463, 2469, 2470, 2471, 2474, 2478, 2479, 2481, 2483],
  [2487, 2489, 2490, 2491, 2495, 2497, 2498, 2501, 2507, 2509, 2513, 2515, 2517],
  [2518, 2519, 2530, 2533, 2537, 2545, 2554, 2558, 2559, 2561, 2562, 2563, 2566],
  [2567, 2569, 2571, 2573, 2577, 2578, 2581, 2582, 2587, 2589, 2590, 2594, 2599],
  [2602, 2603, 2605, 2606, 2611, 2614, 2615, 2618, 2622, 2623, 2627, 2629, 2631],
  [2638, 2641, 2642, 2643, 2649, 2651, 2653, 2654, 2661, 2669, 2670, 2681, 2701],
  [2705, 2706, 2721, 2722, 2723, 2733, 2734, 2735, 2743, 2746, 2747, 2757, 2759],
  [2761, 2762, 2771, 2773, 2779, 2785, 2787, 2798, 2805, 2807, 2811, 2813, 2814],
  [2815, 2818, 2823, 2827, 2831, 2838, 2839, 2841, 2845, 2846, 2854, 2855, 2858],
  [2859, 2863, 2866, 2867, 2869, 2870, 2878, 2881, 2885, 2886, 2893, 2894, 2899],
  [2901, 2902, 2906, 2910, 2911, 2913, 2918, 2921, 2923, 2926, 2929, 2931, 2933],
  [2935, 2941, 2942, 2947, 2949, 2951, 2958, 2959, 2962, 2965, 2966, 2973, 2974],
  [2977, 2978, 2981, 2982, 2983, 2986, 2987, 2990, 2991, 2993, 2995, 2998, 3003],
  [3005, 3007, 3010, 3013, 3017, 3022, 3027, 3029, 3030, 3031, 3035, 3039, 3043],
  [3045, 3046, 3047, 3053, 3057, 3062, 3063, 3065, 3066, 3071, 3073, 3077, 3085],
  [3086, 3090, 3091, 3093, 3094, 3095, 3097, 3098, 3099, 3101, 3102, 3103, 3106],
  [3107, 3113, 3117, 3118, 3127, 3131, 3133, 3134, 3135, 3139, 3142, 3143, 3147],
  [3149, 3151, 3153, 3155, 3158, 3161, 3162, 3166, 3173, 3183, 3189, 3190, 3193],
  [3194, 3197, 3198, 3199, 3202, 3205, 3207, 3210, 3214, 3215, 3218, 3223, 3226],
  [3227, 3230, 3233, 3235, 3238, 3239, 3241, 3242, 3247, 3254, 3255, 3261, 3263],
  [3265, 3269, 3270, 3273, 3274, 3277, 3279, 3281, 3287, 3290, 3291, 3293, 3295],
  [3305, 3306, 3309, 3314, 3315, 3317, 3318, 3326, 3327, 3334, 3337, 3338, 3341],
  [3349, 3351, 3353, 3354, 3365, 3369, 3377, 3379, 3383, 3385, 3386, 3387, 3390],
  [3394, 3397, 3398, 3401, 3403, 3409, 3410, 3415, 3418, 3419, 3421, 3427, 3431],
  [3437, 3439, 3442, 3443, 3446, 3453, 3455, 3458, 3459, 3466, 3473, 3482, 3486],
  [3487, 3489, 3493, 3494, 3497, 3498, 3503, 3505, 3506, 3513, 3518, 3521, 3523],
  [3534, 3542, 3543, 3545, 3551, 3554, 3561, 3563, 3566, 3569, 3574, 3578, 3579],
  [3587, 3589, 3595, 3599, 3601, 3602, 3603, 3611]].flatten

private def approx (l : List ℕ) := (l.map (fun d => 10000000000 / d)).sum

private lemma approx_spec (l : List ℕ) (h : ∀ d ∈ l, 1 ≤ d) :
    (approx l : ℝ) ≤ 10000000000 * slope l ∧
      10000000000 * slope l ≤ (approx l : ℝ) + l.length := by
  induction l with
  | nil => simp [approx, slope]
  | cons d l ih =>
    simp only [List.forall_mem_cons] at h
    have hd : (0 : ℝ) < d := by exact_mod_cast h.1
    have hl := Nat.cast_div_le (α := ℝ) (m := 10000000000) (n := d)
    have hu := (Nat.cast_lt (α := ℝ)).mpr (Nat.lt_div_mul_add (a := 10000000000) h.1)
    push_cast at hl hu
    have hr : 10000000000 / (d : ℝ) ≤ (↑(10000000000 / d) : ℝ) + 1 :=
      (div_le_iff₀ hd).mpr (by linarith)
    have hi := ih h.2
    have he : slope (d :: l) = 1 / (d : ℝ) + slope l := by simp [slope]
    have he' : approx (d :: l) = 10000000000 / d + approx l := by simp [approx]
    rw [he, he', Nat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one_div]
    constructor <;> linarith

/-- The two coefficient lists satisfy the hypotheses of `bound`. -/
public lemma data : (∀ d ∈ pos, 1 ≤ d) ∧ (∀ d ∈ neg, 1 ≤ d) ∧ pos.length ≤ 1103 ∧
    neg.length ≤ 1103 ∧ |slope pos - slope neg| ≤ 0.00001 := by
  have ha : ∀ d ∈ pos, 1 ≤ d := by decide +kernel
  have hb : ∀ d ∈ neg, 1 ≤ d := by decide +kernel
  have hc : pos.length ≤ 1103 ∧ neg.length ≤ 1103 ∧
      approx pos + 1103 ≤ approx neg + 100000 ∧ approx neg + 1103 ≤ approx pos + 100000 := by
    decide +kernel
  refine ⟨ha, hb, hc.1, hc.2.1, ?_⟩
  have h₁ := approx_spec pos ha
  have h₂ := approx_spec neg hb
  have h₃ := (Nat.cast_le (α := ℝ)).mpr hc.1
  have h₄ := (Nat.cast_le (α := ℝ)).mpr hc.2.1
  have h₅ := (Nat.cast_le (α := ℝ)).mpr hc.2.2.1
  have h₆ := (Nat.cast_le (α := ℝ)).mpr hc.2.2.2
  push_cast at h₃ h₄ h₅ h₆
  rw [abs_le]; constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃, h₄, h₅, h₆]

end Data

section Invariant

open BalazardBordelles

/-- After `n` steps: `a = r(n) + 2^39`, `|r(n)| ≤ 10^6`, costs at most `x l / 10^10 + v / 2`. -/
@[expose] public def state (n a l v : ℕ) : Prop :=
  (a : ℤ) = C + res pos neg n ∧ (res pos neg n).natAbs ≤ 1000000 ∧
  ∀ x : ℝ, 0 ≤ x → ∑ i ∈ range n, cost pos neg x i ≤ x * l / 10000000000 + (v : ℝ) / 2

/-- The kernel-checked test of the block of `w` steps from `n`. -/
@[expose] public def ok (n w a b l v : ℕ) : Prop :=
  let t := block pos neg n w a
  1 ≤ w ∧ w ≤ 8192 ∧ t.2.2 = b ∧ C ≤ b + 1000000 ∧ b ≤ C + 1000000 ∧
    10000000000 * t.1 ≤ l * (n + 1) ^ 2 ∧ t.2.1 = v

/-- `ok` is decidable. -/
public instance decOk (n w a b l v : ℕ) : Decidable (ok n w a b l v) := by
  unfold ok
  dsimp only
  infer_instance

private lemma local_cost {n w a l v : ℕ} (ha : (a : ℤ) = C + res pos neg n)
    (hr : (res pos neg n).natAbs ≤ 1000000) {b : ℕ} (h : ok n w a b l v)
    (x : ℝ) (hx : 0 ≤ x) :
    (b : ℤ) = C + res pos neg (n + w) ∧ (res pos neg (n + w)).natAbs ≤ 1000000 ∧
    ∑ i ∈ range w, cost pos neg x (n + i) ≤ x * l / 10000000000 + (v : ℝ) / 2 := by
  obtain ⟨hw,hu,hb,hb₁,hb₂,hl,hv⟩ := h
  obtain ⟨hp,hq,hp',hq',_⟩ := data
  obtain ⟨he₁,he₂,he₃⟩ := block_eq hp hq hp' hq' hw hu ha hr
  rw [hb] at he₃
  refine ⟨he₃, by omega, ?_⟩
  rw [he₁] at hl
  rw [he₂] at hv
  have ht := (Nat.cast_le (α := ℝ)).mpr hl
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_sum] at ht
  have hcost : (∑ i ∈ range w, x * |(res pos neg (n + i + 1) : ℝ)| /
      (((n + i : ℕ) : ℝ) + 1) ^ 2) ≤ x * l / 10000000000 := by
    calc
      _ ≤ ∑ i ∈ range w, x * ((res pos neg (n + i + 1)).natAbs : ℝ) / ((n : ℝ) + 1) ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        gcongr
        exact Nat.le_add_right _ _
      _ ≤ _ := by
        rw [← sum_div, ← mul_sum, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [mul_le_mul_of_nonneg_left ht hx]
  simp only [cost, sum_add_distrib]
  refine add_le_add hcost (le_of_eq ?_)
  rw [← sum_div, ← hv, Nat.cast_sum]
  apply congrArg (fun t : ℝ => t / 2)
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- A passing block test carries `state` over `w` more steps. -/
public lemma grow {n a l v : ℕ} (s : state n a l v) (w u t : ℕ) {b : ℕ}
    (h : ok n w a b u t) : state (n + w) b (l + u) (v + t) := by
  have hh := local_cost s.1 s.2.1 h
  refine ⟨(hh 0 le_rfl).1, (hh 0 le_rfl).2.1, fun x hx => ?_⟩
  rw [sum_range_add, Nat.cast_add, Nat.cast_add]
  linarith only [s.2.2 x hx, (hh x hx).2.2]

/-- The invariant holds at step `0`. -/
public lemma start : state 0 549755813889 0 0 := by
  have he : res pos neg 0 = 1 := by simp [res, quot]
  unfold state
  rw [he]
  norm_num [C]

end Invariant

end MetaMathlibExt.FloorApprox.Internal
