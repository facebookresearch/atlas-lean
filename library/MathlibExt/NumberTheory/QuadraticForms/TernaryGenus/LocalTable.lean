/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Cert

/-!
# Finite certificates for local representations

To show that a ternary form `S` represents every positive integer `n` outside an exceptional set
over `ℤ_[p]`, write `n = p ^ (2 a) c` with `p² ∤ c`. A table of witnesses (`LocalWitness`) gives,
for every admissible residue `r` of `c` modulo `p ^ k`, an integer vector `x` with
`S(x) ≡ r (mod p ^ k)` and a coordinate `i` with `p ^ (e + 1) ∤ 2 (S x)ᵢ` for some `2 e < k`;
Hensel's lemma (`exists_padic_of_congr`) then represents `c`, hence `n`, over `ℤ_[p]`.
The table is checked by `localCheck`, designed to be evaluated by `decide`
(`exists_padic_of_localCheck`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

/-- The coordinates of `S x`. -/
def Sym3.row (S : Sym3) : Fin 3 → ℤ → ℤ → ℤ → ℤ
  | 0, x₀, x₁, x₂ => S.a00 * x₀ + S.a01 * x₁ + S.a02 * x₂
  | 1, x₀, x₁, x₂ => S.a01 * x₀ + S.a11 * x₁ + S.a12 * x₂
  | 2, x₀, x₁, x₂ => S.a02 * x₀ + S.a12 * x₁ + S.a22 * x₂

theorem Sym3.toMatrix_mulVec (S : Sym3) (x₀ x₁ x₂ : ℤ) (i : Fin 3) :
    (S.toMatrix *ᵥ ![x₀, x₁, x₂]) i = S.row i x₀ x₁ x₂ := by
  fin_cases i <;> simp [Sym3.toMatrix, Sym3.row, mulVec, dotProduct, Fin.sum_univ_three]

/-- A witness that the residue `r` is represented over `ℤ_[p]`: a vector `x` and a coordinate
`i` of the gradient whose exponent of `p` is at most `e`. -/
structure LocalWitness where
  /-- The residue. -/
  r : ℕ
  /-- The vector, coordinate `0`. -/
  x₀ : ℤ
  /-- The vector, coordinate `1`. -/
  x₁ : ℤ
  /-- The vector, coordinate `2`. -/
  x₂ : ℤ
  /-- The coordinate of the gradient that is not too divisible by `p`. -/
  i : Fin 3
  /-- An upper bound for the exponent of `p` in that coordinate of the gradient. -/
  e : ℕ
  deriving DecidableEq, Repr

/-- `w` witnesses the residue `r` modulo `p ^ k` for the form `S`. -/
def LocalWitness.valid (S : Sym3) (p k r : ℕ) (w : LocalWitness) : Bool :=
  decide (w.r = r) && decide ((S.eval w.x₀ w.x₁ w.x₂ - r) % ((p ^ k : ℕ) : ℤ) = 0) &&
    decide (2 * w.e < k) && decide ((2 * S.row w.i w.x₀ w.x₁ w.x₂) % ((p ^ (w.e + 1) : ℕ) : ℤ) ≠ 0)

/-- The residues that must be represented: not divisible by `p²`, and not in the exceptional
list `bad` modulo `p ^ kb`. -/
def goodRes (p kb : ℕ) (bad : List ℕ) (r : ℕ) : Bool :=
  decide (r % p ^ 2 ≠ 0) && !(bad.contains (r % p ^ kb))

/-- The checker: every admissible residue modulo `p ^ k` has a valid witness. -/
def localCheck (S : Sym3) (p k kb : ℕ) (bad : List ℕ) (tab : List LocalWitness) : Bool :=
  (List.range (p ^ k)).all fun r => !goodRes p kb bad r || tab.any (LocalWitness.valid S p k r)

/-- Every positive integer is `p ^ (2 a) c` with `p² ∤ c`. -/
theorem exists_eq_pow_mul_not_sq_dvd {p : ℕ} (hp : 1 < p) :
    ∀ n : ℕ, 0 < n → ∃ a c : ℕ, n = p ^ (2 * a) * c ∧ ¬ p ^ 2 ∣ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases h : p ^ 2 ∣ n
  · obtain ⟨n', rfl⟩ := h
    have hn' : 0 < n' := by
      rcases Nat.eq_zero_or_pos n' with h | h
      · rw [h, mul_zero] at hn; omega
      · exact h
    have hlt : n' < p ^ 2 * n' := lt_mul_left hn' (by nlinarith)
    obtain ⟨a, c, hac, hc⟩ := ih n' hlt hn'
    exact ⟨a + 1, c, by rw [hac, mul_add, pow_add, mul_one]; ring, hc⟩
  · exact ⟨0, n, by simp, h⟩

/-- **Local representations from a residue table.** -/
theorem exists_padic_of_localCheck {S : Sym3} {p k kb : ℕ} {bad : List ℕ}
    {tab : List LocalWitness} [Fact p.Prime] (h : localCheck S p k kb bad tab = true)
    (hk : 2 ≤ k) (hkb : kb ≤ k) {n : ℕ} (hn : 0 < n)
    (hexc : ∀ a c : ℕ, n = p ^ (2 * a) * c → ¬ p ^ 2 ∣ c → c % p ^ kb ∉ bad) :
    ∃ y : Fin 3 → ℤ_[p], qform (castP p S.toMatrix) y = n := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨a, c, hac, hc⟩ := exists_eq_pow_mul_not_sq_dvd hp n hn
  set r := c % p ^ k with hr
  have hrlt : r < p ^ k := Nat.mod_lt _ (pow_pos (by omega) k)
  have hgood : goodRes p kb bad r = true := by
    simp only [goodRes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    refine ⟨?_, ?_⟩
    · rw [hr, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hk)]
      exact fun h0 => hc (Nat.dvd_of_mod_eq_zero h0)
    · rw [hr, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hkb)]
      exact hexc a c hac hc
  simp only [localCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true] at h
  obtain ⟨w, -, hw⟩ := (h r hrlt).resolve_left (by simp [hgood])
  simp only [LocalWitness.valid, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hwr, hval⟩, hek⟩, hgrad⟩ := hw
  -- the congruence for `c`
  have hcong : (p : ℤ) ^ k ∣ qform S.toMatrix ![w.x₀, w.x₁, w.x₂] - c := by
    rw [Sym3.qform_toMatrix]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h1 : ((p ^ k : ℕ) : ℤ) ∣ S.eval w.x₀ w.x₁ w.x₂ - r := Int.dvd_of_emod_eq_zero hval
    have h2 : ((p ^ k : ℕ) : ℤ) ∣ (c : ℤ) - r := by
      refine ⟨(c / p ^ k : ℕ), ?_⟩
      have := Nat.mod_add_div c (p ^ k)
      rw [hr]; push_cast at this ⊢; linarith
    push_cast at h1 h2
    have := dvd_sub h1 h2
    convert this using 1; ring
  have hgrad' : ¬ (p : ℤ) ^ (w.e + 1) ∣ 2 * (S.toMatrix *ᵥ ![w.x₀, w.x₁, w.x₂]) w.i := by
    rw [Sym3.toMatrix_mulVec]
    intro hd
    apply hgrad
    apply Int.emod_eq_zero_of_dvd
    push_cast
    exact hd
  obtain ⟨y, hy⟩ := exists_padic_of_congr S.isSymm_toMatrix _ c w.i hcong hgrad' hek
  refine ⟨((p : ℤ_[p]) ^ a) • y, ?_⟩
  rw [qform_smul, hy, hac]
  push_cast
  ring

end MathlibExt.NumberTheory.TernaryGenus
