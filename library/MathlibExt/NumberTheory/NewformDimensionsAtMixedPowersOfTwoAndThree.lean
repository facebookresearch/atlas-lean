/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two local second differences in the oldform dimension formula -/

namespace MetaMathlibExt
open Finset
private def T (f : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range (n + 1), ((n + 1 - i : ℕ) : ℚ) * f i

private theorem increment (f : ℕ → ℚ) (n : ℕ) :
    T f (n + 1) = T f n + ∑ i ∈ range (n + 2), f i := by
  unfold T;
  rw [sum_range_succ _ (n + 1), sum_range_succ f (n + 1), ← add_assoc,
    add_right_comm (∑ i ∈ range (n + 1), _)];
  have h :
    ∑ i ∈ range (n + 1), ((n + 1 + 1 - i : ℕ) : ℚ) * f i =
      ∑ i ∈ range (n + 1), ((n + 1 - i : ℕ) : ℚ) * f i + ∑ i ∈ range (n + 1), f i := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i hi; have b := mem_range.mp hi;
    rw [show n + 1 + 1 - i = (n + 1 - i) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  rw [h]; simp; ring

private def diff (f : ℕ → ℚ) (i : ℕ) :=
  f (i + 2) - 2 * f (i + 1) + f i

private theorem inverse (f : ℕ → ℚ) (n : ℕ) : diff (T f) n = f (n + 2) := by
  unfold diff
  rw [increment f (n + 1), increment f n, sum_range_succ f (n + 2)]; ring

private def psi (p n : ℕ) : ℚ :=
  (p : ℚ) ^ (n - 1) * (p + 1)

private def cusp (p n : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), (Nat.totient (p ^ min i (n - i)) : ℚ)

private def phiSum (p r : ℕ) : ℚ :=
  ∑ i ∈ range (r + 1), (Nat.totient (p ^ i) : ℚ)

private theorem phisum {p : ℕ} (hp : Nat.Prime p) (r : ℕ) : phiSum p r = (p : ℚ) ^ r := by
  induction r with
  | zero => simp [phiSum]
  | succ r ih =>
    unfold phiSum at ih ⊢
    rw [sum_range_succ, ih, Nat.totient_prime_pow_succ hp, Nat.cast_mul,
      Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p), Nat.cast_one, Nat.cast_pow,
      pow_succ];
    ring

private theorem evenC (p : ℕ) (hp : p.Prime) (r : ℕ) :
    cusp p (2 * (r + 1)) = (p : ℚ) ^ r * (p + 1) := by
  let t := r + 1; let v (i : ℕ) : ℚ := Nat.totient (p ^ i)
  change (∑ i ∈ range (2 * t + 1), v (min i (2 * t - i))) = _
  rw [show 2 * t + 1 = (t + 1) + t by omega, sum_range_add, sum_range_succ _ t]
  have f : (∑ i ∈ range t, v (min i (2 * t - i))) = phiSum p r := by
    apply sum_congr rfl
    intro i hi; rw [min_eq_left (by have := mem_range.mp hi; omega)]
  have g : (∑ i ∈ range t, v (min (t + 1 + i) (2 * t - (t + 1 + i)))) = phiSum p r := by
    change _ = ∑ i ∈ range t, v i; rw [← sum_range_reflect v t]; apply sum_congr rfl;
    intro i hi; congr 1; have := mem_range.mp hi; omega
  rw [f, g, phisum hp, min_eq_left (by omega)]; dsimp [v, t];
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul,
    Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p), Nat.cast_one, Nat.cast_pow];
  ring

private theorem oddC (p : ℕ) (hp : p.Prime) (r : ℕ) : cusp p (2 * r + 1) = 2 * (p : ℚ) ^ r := by
  let v (i : ℕ) : ℚ := Nat.totient (p ^ i)
  change (∑ i ∈ range (2 * r + 1 + 1), v (min i (2 * r + 1 - i))) = _
  rw [show 2 * r + 1 + 1 = (r + 1) + (r + 1) by omega, sum_range_add]
  have f : (∑ i ∈ range (r + 1), v (min i (2 * r + 1 - i))) = phiSum p r := by
    apply sum_congr rfl; intro i hi; rw [min_eq_left (by have := mem_range.mp hi; omega)]
  have g :
    (∑ i ∈ range (r + 1), v (min (r + 1 + i) (2 * r + 1 - (r + 1 + i)))) = phiSum p r := by
    change _ = ∑ i ∈ range (r + 1), v i; rw [← sum_range_reflect v (r + 1)];
    apply sum_congr rfl; intro i hi; congr 1; have := mem_range.mp hi; omega
  rw [f, g, phisum hp]; ring

private theorem dpsi (p t : ℕ) : diff (psi p) (t + 1) = (p : ℚ) ^ t * (p + 1) * (p - 1) ^ 2 :=
  by simp [diff, psi, pow_succ]; ring

private theorem dcusp (p : ℕ) (hp : p.Prime) (t : ℕ) :
    diff (cusp p) (t + 1) =
      if (t + 3) % 2 = 0 then (p : ℚ) ^ ((t + 3) / 2 - 2) * (p - 1) ^ 2 else 0 := by
  obtain ⟨r, e | e⟩ : ∃ r, t = 2 * r ∨ t = 2 * r + 1 := ⟨t / 2, by omega⟩
  · subst t; rw [ite_eq_right (by omega)]; unfold diff
    rw [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
      show 2 * r + 1 + 1 = 2 * (r + 1) by omega, oddC p hp, evenC p hp, oddC p hp, pow_succ];
    ring
  · subst t; rw [ite_eq_left (by omega)]; unfold diff
    rw [show 2 * r + 1 + 1 + 2 = 2 * (r + 1 + 1) by omega,
      show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by omega,
      show 2 * r + 1 + 1 = 2 * (r + 1) by omega, evenC p hp, oddC p hp, evenC p hp,
      show 2 * (r + 1 + 1) / 2 - 2 = r by omega, pow_succ];
    ring

private def model (k a b : ℕ) : ℚ :=
  ((k : ℚ) - 1) * psi 2 a * psi 3 b / 12 - cusp 2 a * cusp 3 b / 2 + (if k = 2 then 1 else 0)

private def nine (f : ℕ → ℕ → ℚ) (a b : ℕ) :=
  diff (fun j ↦ diff (fun i ↦ f i j) a) b

private theorem isolate (n f : ℕ → ℕ → ℚ) (h : ∀ i j, f i j = T (fun v ↦ T (n v) j) i)
    (a b : ℕ) : nine f a b = n (a + 2) (b + 2) := by
  unfold nine; simp_rw [h]
  simp only [inverse]

private theorem mixed (k a b : ℕ) :
    nine (model k) (a + 2) (b + 1) =
      4 * (2 : ℚ) ^ (a + 1) * 3 ^ b * (k - 1 : ℚ) -
        (if (a + 4) % 2 = 0 ∧ (b + 3) % 2 = 0 then
          2 * 2 ^ ((a + 4) / 2 - 2) * 3 ^ ((b + 3) / 2 - 2)
        else 0) := by
  have e :
    nine (model k) (a + 2) (b + 1) =
      ((k : ℚ) - 1) * diff (psi 2) (a + 2) * diff (psi 3) (b + 1) / 12 -
        diff (cusp 2) (a + 2) * diff (cusp 3) (b + 1) / 2 :=
    by unfold nine model diff; ring
  rw [e, dpsi 2 (a + 1), dpsi 3 b, dcusp 2 (by decide) (a + 1), dcusp 3 (by decide) b];
  push_cast
  by_cases h : (a + 4) % 2 = 0 <;> by_cases u : (b + 3) % 2 = 0 <;> simp [h, u] <;> ring

private theorem result (k : ℕ) (f n : ℕ → ℕ → ℚ)
    (hf : ∀ i j, 2 ≤ i → 1 ≤ j → f i j = model k i j)
    (hn : ∀ i j, f i j = T (fun v ↦ T (n v) j) i) (a b : ℕ) (ha : 4 ≤ a) (hb : 3 ≤ b) :
    n a b =
      4 * (2 : ℚ) ^ (a - 3) * 3 ^ (b - 3) * (k - 1 : ℚ) -
        (if a % 2 = 0 ∧ b % 2 = 0 then 2 * 2 ^ (a / 2 - 2) * 3 ^ (b / 2 - 2) else 0) := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 4 := ⟨a - 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 3 := ⟨b - 3, by omega⟩
  have e : nine f (u + 2) (v + 1) = nine (model k) (u + 2) (v + 1) := by
    unfold nine diff
    simp (disch := omega) only [hf]
  exact ((isolate _ _ hn (u + 2) (v + 1)).symm.trans e).trans (mixed _ _ _)

/-- **Newform dimensions at mixed powers of two and three**

At $N=2^a3^b$ with $a\ge4,b\ge3$ and even $k\ge2$, the new dimension is
$4\cdot2^{a-3}3^{b-3}(k-1)$ minus $2\cdot2^{a/2-2}3^{b/2-2}$ if $a,b$ are both even;
otherwise there is no subtraction. The inputs are the oldform multiplicities
$(a-i+1)(b-j+1)$ at level $2^i3^j$, and the full dimension at the nine contributing
levels $M=2^i3^j$: $(k-1)\psi_2(i)\psi_3(j)/12-c_2(i)c_3(j)/2+[k=2]$, where
$\psi_p(e)=p^{e-1}(p+1)$ and $c_p(e)=\sum_{v=0}^e\varphi(p^{\min(v,e-v)})$.
The elliptic terms vanish there since $12\mid M$. Taking the second difference on
each axis removes the oldforms. For prime $p$, the cusp sums satisfy $c_p(2r)=p^{r-1}(p+1)$
for $r\ge1$ and $c_p(2r+1)=2p^r$. At levels $432,864,1296,2592,5184$ the
weight-two dimensions are $8,16,22,48,92$; at weight twelve they are $88,176,262,528,1052$.

Source: posed as an exercise in Henri Cohen, [An Introduction to Modular Forms](https://arxiv.org/pdf/1809.10907#page=47),
§6.4, Exercise 6.8, p. 47, using Theorem 6.4, p. 44. The dimension conclusion is
conditional on those formulas, not a construction of the spaces. -/
public theorem newform_dimensions_at_mixed_powers_of_two_and_three :
    let c (p e : ℕ) : ℚ := ∑ i ∈ range (e + 1), (Nat.totient (p ^ min i (e - i)) : ℚ)
    let ψ (p e : ℕ) : ℚ := (p : ℚ) ^ (e - 1) * (p + 1)
    (∀ p : ℕ,
        p.Prime →
          ∀ r,
            c p (2 * (r + 1)) = (p : ℚ) ^ r * (p + 1) ∧ c p (2 * r + 1) = 2 * (p : ℚ) ^ r) ∧
      ∀ (k : ℕ),
        2 ≤ k →
          Even k →
            ∀ (F N : ℕ → ℕ → ℚ),
              (∀ i j,
                  2 ≤ i →
                    1 ≤ j →
                      F i j =
                        (k - 1 : ℚ) * ψ 2 i * ψ 3 j / 12 - c 2 i * c 3 j / 2 +
                          (if k = 2 then 1 else 0)) →
                (∀ i j,
                    F i j =
                      ∑ u ∈ range (i + 1),
                        ((i + 1 - u : ℕ) : ℚ) *
                          (∑ v ∈ range (j + 1), ((j + 1 - v : ℕ) : ℚ) * N u v)) →
                  (∀ a b,
                      4 ≤ a →
                        3 ≤ b →
                          N a b =
                            4 * (2 : ℚ) ^ (a - 3) * 3 ^ (b - 3) * (k - 1 : ℚ) -
                              (if a % 2 = 0 ∧ b % 2 = 0 then
                                2 * 2 ^ (a / 2 - 2) * 3 ^ (b / 2 - 2)
                              else 0)) ∧
                    (k = 2 → [N 4 3, N 5 3, N 4 4, N 5 4, N 6 4] = [8, 16, 22, 48, 92]) ∧
                      (k = 12 →
                        [N 4 3, N 5 3, N 4 4, N 5 4, N 6 4] = [88, 176, 262, 528, 1052]) := by
  intro c ψ; constructor
  · intro p hp r; exact ⟨evenC p hp r, oddC p hp r⟩
  · intro k _ _ f n h m; have e := result k f n h m; refine ⟨e, ?_, ?_⟩
    · rintro rfl;
      rw [e 4 3 (by decide) (by decide), e 5 3 (by decide) (by decide),
        e 4 4 (by decide) (by decide), e 5 4 (by decide) (by decide),
        e 6 4 (by decide) (by decide)];
      norm_num
    · rintro rfl;
      rw [e 4 3 (by decide) (by decide), e 5 3 (by decide) (by decide),
        e 4 4 (by decide) (by decide), e 5 4 (by decide) (by decide),
        e 6 4 (by decide) (by decide)];
      norm_num

end MetaMathlibExt
