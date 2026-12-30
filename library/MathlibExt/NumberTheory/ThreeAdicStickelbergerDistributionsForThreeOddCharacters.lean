/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Twisted Stickelberger coefficients at three
-/
namespace TwistedStickelbergerThree
open Finset
private def N (s : Fin 3) : ℕ :=
  ![1, 4, 8] s

private def ch (s : Fin 3) (a : ℕ) : ℤ :=
  match s with
  | 0 => if a % 3 = 1 then 1 else if a % 3 = 2 then -1 else 0
  | 1 => if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0
  | 2 => if a % 8 = 1 ∨ a % 8 = 3 then 1 else if a % 8 = 5 ∨ a % 8 = 7 then -1 else 0

private def mass (s : Fin 3) (m a : ℕ) : ℚ :=
  (∑ i ∈ range (N s),
      (ch s (a + i * m) : ℚ) * ((N s * m : ℕ) - 2 * (a + i * m : ℕ) : ℚ)) /
    (N s * m : ℕ)

private def raw (s : Fin 3) (m a : ℕ) : ℚ :=
  -(∑ i ∈ range (N s),
        let u := a + i * m
        let q := N s * m
        (u : ℚ) * ch s u + (q - u : ℕ) * ch s (q - u)) /
    (N s * m : ℕ)

private def M (n : ℕ) : ℕ :=
  3 ^ (n + 1)

private def wt (s : Fin 3) (m a : ℕ) : ℤ :=
  ∑ i ∈ range (N s), ch s (a + i * m) * i

private lemma mods (n : ℕ) : M n % 8 = 1 ∨ M n % 8 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [M, pow_succ]; change 3 ^ (n + 1) % 8 = 1 ∨ 3 ^ (n + 1) % 8 = 3 at ih
    omega

private lemma three (n : ℕ) : M n % 3 = 0 := by simp [M, pow_succ]

private lemma negChar (s : Fin 3) (n a i : ℕ) (ha : a % 3 = 1) (h : a < M n)
    (hi : i < N s) : ch s (N s * M n - (a + i * M n)) = -ch s (a + i * M n) := by
  have le : a + i * M n ≤ N s * M n :=
    calc
      _ ≤ (i + 1) * M n := by rw [Nat.add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  have e := three n
  have u : (a + i * M n) % 3 = 1 := by rw [Nat.add_mod, Nat.mul_mod, e]; omega
  fin_cases s <;> dsimp [N, ch] at * <;> omega

private lemma rawEq (s : Fin 3) (n a : ℕ) (ha : a % 3 = 1) (h : a < M n) :
    raw s (M n) a = mass s (M n) a := by
  unfold raw mass; rw [← Finset.sum_neg_distrib]; congr 1; apply sum_congr rfl
  intro i hi; have il := mem_range.mp hi
  have le : a + i * M n ≤ N s * M n :=
    calc
      _ ≤ (i + 1) * M n := by rw [Nat.add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ il
  dsimp only; rw [negChar s n a i ha h il, Nat.cast_sub le]; push_cast; ring

private lemma exc (m a : ℕ) (hm : m ≠ 0) (ha : a % 3 = 1) :
    mass 0 m a = 1 - 2 * (a : ℚ) / m := by simp [mass, N, ch, ha]; field_simp

private lemma period (s : Fin 3) (hs : s ≠ 0) (a : ℕ) : ch s a = ch s (a % 8) := by
  fin_cases s
  · contradiction
  · dsimp [ch]; rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
  · dsimp [ch]; rw [Nat.mod_mod]

private def sums (s : Fin 3) (m a : ℕ) : ℤ :=
  ∑ i ∈ range (N s), ch s (a + i * m)

private lemma modular (s : Fin 3) (hs : s ≠ 0) (a m : ℕ) (i : ℕ) :
    ch s (a + i * m) = ch s (a % 8 + i * (m % 8)) := by
  rw [period s hs (a + i * m), period s hs (a % 8 + i * (m % 8))]; congr 1
  exact
    ((Nat.mod_modEq ..).symm.add ((Nat.mod_modEq ..).symm.mul_left i) :
      a + i * m ≡ a % 8 + i * (m % 8) [MOD 8])

private lemma sumData (s : Fin 3) (hs : s ≠ 0) (m a : ℕ) (hm : m % 8 = 1 ∨ m % 8 = 3) :
    sums s m a = 0 ∧ (N s : ℤ) ∣ 2 * wt s m a := by
  have f :
    ∀ s : Fin 3,
      s ≠ 0 →
        ∀ m a : Fin 8,
          m.val = 1 ∨ m.val = 3 →
            sums s m.val a.val = 0 ∧ (N s : ℤ) ∣ 2 * wt s m.val a.val :=
    by decide +kernel
  dsimp only [sums, wt] at *; simp_rw [modular s hs a m]
  exact f s hs ⟨m % 8, by omega⟩ ⟨a % 8, by omega⟩ hm

private lemma integral (s : Fin 3) (hs : s ≠ 0) (m a : ℕ) (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 3) : mass s m a = (-(2 * wt s m a) / (N s : ℤ) : ℤ) := by
  obtain ⟨z, ⟨d, hd⟩⟩ := sumData s hs m a hmod
  have hc : 0 < N s := by fin_cases s <;> decide
  have e : -(2 * wt s m a) / (N s : ℤ) = -d := by
    rw [hd, ← Int.mul_neg, Int.mul_ediv_cancel_left _ (by omega)]
  have equality :
    (∑ i ∈ range (N s),
        (ch s (a + i * m) : ℚ) * ((N s * m : ℕ) - 2 * (a + i * m : ℕ) : ℚ)) =
      (N s * m - 2 * a : ℚ) * (sums s m a : ℚ) - 2 * (m : ℚ) * (wt s m a : ℚ) := by
    dsimp only [sums, wt]; push_cast; rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intros; ring
  rw [mass, equality, z, e]; push_cast; apply (div_eq_iff (by positivity)).mpr
  have eq : 2 * (wt s m a : ℚ) = (N s : ℚ) * d := by exact_mod_cast hd
  linear_combination -(m : ℚ) * eq

private def Ico (s : Fin 3) (m a : ℕ) : ℤ :=
  -(2 * wt s (m % 8) (a % 8)) / (N s : ℤ)

private lemma intForm (s : Fin 3) (hs : s ≠ 0) (m a : ℕ) (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 3) : mass s m a = (Ico s m a : ℚ) := by
  rw [integral s hs m a hm hmod]; unfold Ico wt; simp_rw [modular s hs a m]

private lemma threeMass (s : Fin 3) (n a : ℕ) (ha : a % 3 = 1) :
    (∑ i : Fin 3, mass s (M (n + 1)) (a + i.val * M n)) = mass s (M n) a := by
  have e : M (n + 1) = 3 * M n := by unfold M; rw [pow_succ, mul_comm]
  have pos : 0 < M n := by unfold M; positivity
  have good (i : Fin 3) : (a + i.val * M n) % 3 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, three]; omega
  by_cases hs : s = 0
  · subst s
    simp_rw [fun i => exc (M (n + 1)) (a + i.val * M n) (by rw [e]; omega) (good i),
      exc _ _ pos.ne' ha]
    rw [e, Fin.sum_univ_three]; norm_num [Fin.val_zero, Fin.val_one, Fin.val_ofNat]
    field_simp; ring
  · simp_rw [intForm s hs _ _ (show 0 < M (n + 1) by unfold M; positivity) (mods _),
      intForm s hs _ _ pos (mods _)]
    rw [e]
    exact_mod_cast
      (by
        have h :
          ∀ d : Fin 3,
            d ≠ 0 →
              ∀ u v : Fin 8,
                u.val = 1 ∨ u.val = 3 →
                  ∑ i : Fin 3, Ico d (3 * u.val) (v.val + i.val * u.val) =
                    Ico d u.val v.val :=
          by decide +kernel
        have x := h s hs ⟨M n % 8, by omega⟩ ⟨a % 8, by omega⟩ (mods n); unfold Ico at *
        simp only [Nat.mod_mod] at x
        convert x using 1; apply sum_congr rfl; intro i _
        have k : 3 * M n ≡ 3 * (M n % 8) [MOD 8] := (Nat.mod_modEq ..).symm.mul_left 3
        have u : a + i.val * M n ≡ a % 8 + i.val * (M n % 8) [MOD 8] :=
          (Nat.mod_modEq ..).symm.add ((Nat.mod_modEq ..).symm.mul_left _)
        rw [show (3 * M n) % 8 = 3 * (M n % 8) % 8 from k,
          show (a + i.val * M n) % 8 = (a % 8 + i.val * (M n % 8)) % 8 from u] :
        (∑ i : Fin 3, Ico s (3 * M n) (a + i.val * M n)) = Ico s (M n) a)

private def c (s : Fin 3) : ℕ :=
  1 + 3 * N s

private def eta (s : Fin 3) (m a b : ℕ) : ℚ :=
  mass s m a - c s * mass s m b

private lemma etaInt (s : Fin 3) (n a b : ℕ) (ha : a % 3 = 1) (hb : b % 3 = 1)
    (h : c s * b ≡ a [MOD M n]) : ∃ z : ℤ, eta s (M n) a b = z := by
  have pos : 0 < M n := by unfold M; positivity
  by_cases hs : s = 0
  · subst s; obtain ⟨d, hd⟩ := Nat.modEq_iff_dvd.mp h; refine ⟨1 - c 0 - 2 * d, ?_⟩
    unfold eta; rw [exc _ _ pos.ne' ha, exc _ _ pos.ne' hb]
    have z : (a : ℚ) - c 0 * b = (M n : ℚ) * d := by exact_mod_cast hd
    push_cast; field_simp; linear_combination -2 * z
  · refine ⟨Ico s (M n) a - c s * Ico s (M n) b, ?_⟩
    simp only [eta, intForm s hs _ _ pos (mods n), Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]

private lemma sharp (n a : ℕ) (ha : a % 3 = 1) : (mass 0 (M n) a).den = M n := by
  have pos : 0 < M n := by unfold M; positivity
  rw [exc _ _ pos.ne' ha,
    show (1 : ℚ) - 2 * a / M n = ((M n : ℤ) - 2 * (a : ℤ) : ℤ) / (M n : ℚ) by
      push_cast
      field_simp]
  have h : Nat.Coprime (((M n : ℤ) - 2 * (a : ℤ)).natAbs) (M n) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    intro u
    have v : (3 : ℤ) ∣ (M n : ℤ) - 2 * (a : ℤ) := Int.natCast_dvd.mpr u
    have r := three n; omega
  have z :=
    @Rat.den_div_eq_of_coprime ((M n : ℤ) - 2 * (a : ℤ)) (M n) (by exact_mod_cast pos)
      (by simpa using h)
  exact_mod_cast z

private def mom (g : ℕ → ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ range 81, g j * (j.choose r : ℕ)

private def a4 (j : ℕ) : ℕ :=
  61 ^ j % 243

private def b4 (s : Fin 3) (j : ℕ) : ℕ :=
  (![61, 187, 175] : Fin 3 → ℕ) s * a4 j % 243

private lemma compatible (s : Fin 3) (n a b : ℕ) (ha : a % 3 = 1) (hb : b % 3 = 1)
    (hlt : a < M n) (eq : c s * b ≡ a [MOD M n]) :
    ∃ e : Equiv.Perm (Fin 3),
      (∀ i : Fin 3, c s * (b + i.val * M n) ≡ a + (e i).val * M n [MOD M (n + 1)]) ∧
        (∑ i : Fin 3, eta s (M (n + 1)) (a + (e i).val * M n) (b + i.val * M n)) =
          eta s (M n) a b := by
  let m := M n; let q := c s * b / m; let e := Equiv.addRight (⟨q % 3, by omega⟩ : Fin 3)
  have rem : c s * b % m = a := Eq.trans eq (Nat.mod_eq_of_lt hlt)
  have dec : a + m * q = c s * b := by rw [← rem]; exact Nat.mod_add_div ..
  have val (i : Fin 3) : (e i).val ≡ q + i.val [MOD 3] := by
    change ((i.val + q % 3) % 3) % 3 = (q + i.val) % 3; omega
  refine ⟨e, ?_, ?_⟩
  · intro i
    have a0 : (e i).val ≡ q + c s * i.val [MOD 3] := by
      apply (val i).trans; unfold c
      change (q + i.val) % 3 = (q + (1 + 3 * N s) * i.val) % 3
      rw [add_mul, one_mul, mul_assoc, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    have h := ((a0.mul_right' m).add_left a).symm
    have k : M (n + 1) = 3 * m := by dsimp [m, M]; rw [pow_succ, mul_comm]
    rw [k]; convert h using 1; linear_combination (norm := ring) dec.symm
  · unfold eta
    rw [sum_sub_distrib, ← mul_sum, ← threeMass s n a ha, ← threeMass s n b hb]; congr 1
    exact Equiv.sum_comp e (fun i => mass s (M (n + 1)) (a + i.val * M n))

private def expectM (s : Fin 3) (eta : Bool) : Fin 3 → ℚ :=
  if eta then ![![-1, -952, -46128], ![-12, 724, 75066], ![0, 8808, 413866]] s
  else ![![1 / 3, 632 / 3, 103312 / 9], ![1, -56, -6158], ![0, 308, 8866]] s

private lemma moments :
    ∀ s : Fin 3,
      ∀ b : Bool,
        ∀ r : Fin 3,
          mom (fun j => if b then eta s 243 (a4 j) (b4 s j) else mass s 243 (a4 j))
              r.val =
            expectM s b r :=
  by decide +kernel

/-- **Three twisted Stickelberger distributions at the prime three.**
Take the nontrivial character modulo three, or the odd quadratic character of
conductor four or eight. Put $N=1,4,8$, respectively, $M=3^{n+1}$ and $Q=NM$.
On the principal-unit classes $a=1\pmod3$, $1\le a<M$, the coefficient of
$[a]^{-1}$ in $\xi_n$ is $-Q^{-1}\sum u\chi(u)$, summed over $1\le u<Q$ with
$u\equiv\pm a\pmod M$; the character is zero at nonunits of its conductor.
For conductor four its signs at $1,3$ are $+,-$; for eight the positive
residues are $1,3$ and the negative ones $5,7$. At conductor three the
coefficient is $1-2a/M$, of exact denominator $M$. The other two are integers.

Write $c=1+3N$ and $\eta_n=(1-c[c]^{-1})\xi_n$. At $[a]^{-1}$ subtract $c$
times the coefficient for $b=c^{-1}a\pmod M$. Every resulting coefficient is
integral. Both distributions push forward to level $n-1$: each coefficient there is the sum of those
at the three lifted classes.

At $n=4$ take $X=[4]$, and use exponents $0$ through $80$ to represent the
group-ring polynomials. After substitution $X=1+T$, the constant, linear and
quadratic coefficients for $\eta_4$ are $-1,-952,-46128$ at conductor three,
$-12,724,75066$ at four, and $0,8808,413866$ at eight. For $\xi_4$ these
coefficients are $1/3,632/3,103312/9$; $1,-56,-6158$; and $0,308,8866$,
respectively. The choice of polynomial representative matters for these coefficients.

Source: posed as exercises in R. Harron, [p-adic L-functions: the known and unknown](https://swc-math.github.io/aws/2018/2018HarronProblems.pdf#page=13),
Problems 2.5–2.6, p. 13. The three characters, exact denominator and finite
coefficient values are the specialization computed here. -/
public theorem three_adic_stickelberger_distributions_for_three_odd_characters :
    let N : Fin 3 → ℕ := ![1, 4, 8]
    let M (n : ℕ) : ℕ := 3 ^ (n + 1)
    let c (s : Fin 3) : ℕ := 1 + 3 * N s
    let χ (s : Fin 3) (a : ℕ) : ℤ :=
      match s with
      | 0 => if a % 3 = 1 then 1 else if a % 3 = 2 then -1 else 0
      | 1 => if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0
      | 2 => if a % 8 = 1 ∨ a % 8 = 3 then 1 else if a % 8 = 5 ∨ a % 8 = 7 then -1 else 0
    let ξ (s : Fin 3) (n a : ℕ) : ℚ :=
      -(∑ i ∈ range (N s),
            let u := a + i * M n
            let Q := N s * M n
            (u : ℚ) * χ s u + (Q - u : ℕ) * χ s (Q - u)) /
        (N s * M n : ℕ)
    let η (s : Fin 3) (n a b : ℕ) : ℚ := ξ s n a - c s * ξ s n b
    let ok (n a : ℕ) : Prop := a % 3 = 1 ∧ a < M n
    (∀ n a : ℕ, ok n a → ξ 0 n a = 1 - 2 * (a : ℚ) / M n ∧ (ξ 0 n a).den = M n) ∧
      (∀ s n a, s ≠ 0 → ok n a → ∃ z : ℤ, ξ s n a = z) ∧
        (∀ s n a b, ok n a → ok n b → c s * b ≡ a [MOD M n] → ∃ z : ℤ, η s n a b = z) ∧
          (∀ s n a, ok n a → (∑ i : Fin 3, ξ s (n + 1) (a + i.val * M n)) = ξ s n a) ∧
            (∀ s n a b,
                ok n a →
                  ok n b →
                    c s * b ≡ a [MOD M n] →
                      ∃ e : Equiv.Perm (Fin 3),
                        (∀ i : Fin 3,
                            c s * (b + i.val * M n) ≡ a + (e i).val * M n [MOD
                              M (n + 1)]) ∧
                          (∑ i : Fin 3,
                              η s (n + 1) (a + (e i).val * M n) (b + i.val * M n)) =
                            η s n a b) ∧
              (∀ s : Fin 3,
                ∀ f : Bool,
                  ∀ r : Fin 3,
                    (∑ j ∈ range 81,
                        (let a := 61 ^ j % 243
                          let b := (![61, 187, 175] : Fin 3 → ℕ) s * a % 243
                          if f then η s 4 a b else ξ s 4 a) *
                          (j.choose r.val : ℕ)) =
                      (if f then
                        (![[(-1 : ℚ), -952, -46128], [(-12 : ℚ), 724, 75066],
                                  [(0 : ℚ), 8808, 413866]]
                                s)[r.val]?.getD
                          0
                      else
                        (![[1 / 3, 632 / 3, 103312 / 9], [1, -56, -6158], [0, 308, 8866]]
                                s)[r.val]?.getD
                          0)) := by
  intro N M c χ ξ η ok
  have eq (s n a) (h : ok n a) : ξ s n a = mass s (M n) a := rawEq s n a h.1 h.2
  have et (s n a b) (u : ok n a) (v : ok n b) : η s n a b = eta s (M n) a b := by
    change ξ s n a - c s * ξ s n b = _; rw [eq s n a u, eq s n b v]; rfl
  have up {n a : ℕ} (h : ok n a) (i : Fin 3) : ok (n + 1) (a + i.val * M n) := by
    obtain ⟨r, l⟩ := h; constructor
    · rw [Nat.add_mod, Nat.mul_mod, show M n % 3 = 0 from three n]; omega
    · change a + i.val * M n < 3 ^ (n + 1 + 1); rw [pow_succ]
      fin_cases i <;> dsimp [M] at * <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a h; rw [eq _ _ _ h]
    exact ⟨exc _ _ (by dsimp [M]; positivity) h.1, sharp n a h.1⟩
  · intro s n a hs h; rw [eq _ _ _ h]
    exact ⟨_, intForm _ hs _ _ (by dsimp [M]; positivity) (mods n)⟩
  · intro s n a b u v h; rw [et _ _ _ _ u v]; exact etaInt s n a b u.1 v.1 h
  · intro s n a h; simp_rw [fun i => eq s (n + 1) _ (up h i), eq s n a h]
    exact threeMass _ _ _ h.1
  · intro s n a b u v h; obtain ⟨e, H, h'⟩ := compatible s n a b u.1 v.1 u.2 h
    refine ⟨e, H, ?_⟩
    simp_rw [fun i => et s (n + 1) _ _ (up u (e i)) (up v i), et s n a b u v]; exact h'
  · intro s f r
    have ok4 :
      ∀ s : Fin 3,
        ∀ j : Fin 81,
          ok 4 (a4 j) ∧
            ok 4 (b4 s j) ∧
              (4 ^ j.val) * (a4 j) % 243 = 1 ∧ c s * (b4 s j) % 243 = a4 j :=
      by decide +kernel
    trans mom (fun j => if f then eta s 243 (a4 j) (b4 s j) else mass s 243 (a4 j)) r.val
    · apply sum_congr rfl; intro j hj; let i : Fin 81 := ⟨j, mem_range.mp hj⟩
      have h := ok4 s i; cases f
      · exact congrArg (fun a : ℚ => a * (j.choose r.val : ℕ)) (eq s 4 (a4 j) h.1)
      · exact
          congrArg (fun a : ℚ => a * (j.choose r.val : ℕ))
            (et s 4 (a4 j) (b4 s j) h.1 h.2.1)
    · rw [moments]; fin_cases s <;> cases f <;> fin_cases r <;> rfl


end TwistedStickelbergerThree
