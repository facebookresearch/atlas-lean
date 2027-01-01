/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Reduction
public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Reflection

/-!
# Finite certificates for the forms of a given determinant

A `GenusCert` lists, for every reduced ternary form `H` of a determinant `d`
(`MathlibExt.NumberTheory.TernaryGenus.IsReduced`), a reason why `H` is harmless for the
local–global theorem of a form `T` of determinant `d`:

* `Verdict.equiv j W`: `H = Wᵀ Sⱼ W` for the `j`-th form `Sⱼ` of a list of target forms, so
  every integer represented by `H` is represented by `Sⱼ`;
* `Verdict.obsH w p k`: `H` represents `m = H(w)`, but no `T(x) - m s²` with `p ∤ s` is divisible
  by `p ^ k`, for a divisor `p > 1` of `2 d` and an exponent `k > 0`;
* `Verdict.obsT v p k`: the same with the roles of `T` and `H` exchanged.

The Boolean checker `GenusCert.check` enumerates the finitely many reduced forms of determinant
`d` and finds for each of them an entry of the certificate whose verdict it validates by integer
arithmetic; entries for other forms, and further entries for the same form, are not looked at. It
is designed to be evaluated by `decide`.
Its soundness theorems (`GenusCert.covers_of_check`, `noRep_sound`) are used in
`MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.LocalGlobal`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

/-- A symmetric `3 × 3` integer matrix, by its upper triangle. -/
structure Sym3 where
  /-- The entry `(0, 0)`. -/
  a00 : ℤ
  /-- The entries `(0, 1)` and `(1, 0)`. -/
  a01 : ℤ
  /-- The entries `(0, 2)` and `(2, 0)`. -/
  a02 : ℤ
  /-- The entry `(1, 1)`. -/
  a11 : ℤ
  /-- The entries `(1, 2)` and `(2, 1)`. -/
  a12 : ℤ
  /-- The entry `(2, 2)`. -/
  a22 : ℤ
  deriving DecidableEq, Repr

/-- An integer `3 × 3` matrix, entry by entry (`wij` is the entry in row `i`, column `j`). -/
structure Mat3 where
  /-- Row 0. -/
  w00 : ℤ
  /-- Row 0. -/
  w01 : ℤ
  /-- Row 0. -/
  w02 : ℤ
  /-- Row 1. -/
  w10 : ℤ
  /-- Row 1. -/
  w11 : ℤ
  /-- Row 1. -/
  w12 : ℤ
  /-- Row 2. -/
  w20 : ℤ
  /-- Row 2. -/
  w21 : ℤ
  /-- Row 2. -/
  w22 : ℤ
  deriving DecidableEq, Repr

namespace Sym3

/-- The matrix of a symmetric form. -/
def toMatrix (S : Sym3) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![S.a00, S.a01, S.a02; S.a01, S.a11, S.a12; S.a02, S.a12, S.a22]

/-- The upper triangle of a matrix. -/
def ofMatrix (H : Matrix (Fin 3) (Fin 3) ℤ) : Sym3 :=
  ⟨H 0 0, H 0 1, H 0 2, H 1 1, H 1 2, H 2 2⟩

/-- The bilinear form `uᵀ S v`. -/
def bil (S : Sym3) (u₀ u₁ u₂ v₀ v₁ v₂ : ℤ) : ℤ :=
  S.a00 * u₀ * v₀ + S.a11 * u₁ * v₁ + S.a22 * u₂ * v₂ + S.a01 * (u₀ * v₁ + u₁ * v₀) +
    S.a02 * (u₀ * v₂ + u₂ * v₀) + S.a12 * (u₁ * v₂ + u₂ * v₁)

/-- The value `xᵀ S x`. -/
def eval (S : Sym3) (x₀ x₁ x₂ : ℤ) : ℤ := S.bil x₀ x₁ x₂ x₀ x₁ x₂

/-- The congruent form `Wᵀ S W`. -/
def congr (S : Sym3) (W : Mat3) : Sym3 :=
  ⟨S.bil W.w00 W.w10 W.w20 W.w00 W.w10 W.w20, S.bil W.w00 W.w10 W.w20 W.w01 W.w11 W.w21,
    S.bil W.w00 W.w10 W.w20 W.w02 W.w12 W.w22, S.bil W.w01 W.w11 W.w21 W.w01 W.w11 W.w21,
    S.bil W.w01 W.w11 W.w21 W.w02 W.w12 W.w22, S.bil W.w02 W.w12 W.w22 W.w02 W.w12 W.w22⟩

theorem isSymm_toMatrix (S : Sym3) : S.toMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem qform_toMatrix (S : Sym3) (x : Fin 3 → ℤ) :
    qform S.toMatrix x = S.eval (x 0) (x 1) (x 2) := by
  rw [qform_three]
  simp [toMatrix, eval, bil]
  ring

theorem toMatrix_ofMatrix {H : Matrix (Fin 3) (Fin 3) ℤ} (hH : H.IsSymm) :
    (ofMatrix H).toMatrix = H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [toMatrix, ofMatrix, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, of_apply,
      cons_val', cons_val_zero, cons_val_fin_one, cons_val, cons_val_one] <;>
    exact hH.apply _ _

/-- The determinant of a symmetric form. -/
def det (S : Sym3) : ℤ :=
  S.a00 * (S.a11 * S.a22 - S.a12 ^ 2) - S.a01 * (S.a01 * S.a22 - S.a12 * S.a02) +
    S.a02 * (S.a01 * S.a12 - S.a11 * S.a02)

theorem det_toMatrix (S : Sym3) : S.toMatrix.det = S.det := by
  simp [toMatrix, det, det_fin_three]; ring

/-- Sylvester's criterion for ternary forms: the leading principal minors are positive. -/
def PosDef (S : Sym3) : Prop :=
  0 < S.a00 ∧ 0 < S.a00 * S.a11 - S.a01 ^ 2 ∧ 0 < S.det

instance (S : Sym3) : Decidable S.PosDef := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A form satisfying Sylvester's criterion is positive definite. -/
theorem PosDef.pos {S : Sym3} (hS : S.PosDef) (x : Fin 3 → ℤ) (hx : x ≠ 0) :
    0 < qform S.toMatrix x := by
  obtain ⟨ha, hf, hd⟩ := hS
  rw [qform_toMatrix]
  set a := S.a00
  set f := S.a00 * S.a11 - S.a01 ^ 2
  set g := S.a00 * S.a12 - S.a01 * S.a02
  have key : a * f * S.eval (x 0) (x 1) (x 2) =
      f * (a * x 0 + S.a01 * x 1 + S.a02 * x 2) ^ 2 + (f * x 1 + g * x 2) ^ 2 +
        a * S.det * x 2 ^ 2 := by
    simp only [eval, bil, det, a, f, g]; ring
  have hne : x 2 ≠ 0 ∨ (x 2 = 0 ∧ x 1 ≠ 0) ∨ (x 2 = 0 ∧ x 1 = 0 ∧ x 0 ≠ 0) := by
    rcases eq_or_ne (x 2) 0 with h2 | h2
    · rcases eq_or_ne (x 1) 0 with h1 | h1
      · rcases eq_or_ne (x 0) 0 with h0 | h0
        · exact absurd (by ext i; fin_cases i <;> assumption) hx
        · exact Or.inr (Or.inr ⟨h2, h1, h0⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl h2
  have hpos : 0 < a * f * S.eval (x 0) (x 1) (x 2) := by
    rw [key]
    rcases hne with h | ⟨h2, h1⟩ | ⟨h2, h1, h0⟩
    · have : 0 < a * S.det * x 2 ^ 2 := by positivity
      nlinarith [sq_nonneg (a * x 0 + S.a01 * x 1 + S.a02 * x 2), sq_nonneg (f * x 1 + g * x 2)]
    · rw [h2]
      have : 0 < (f * x 1) ^ 2 := by positivity
      nlinarith [sq_nonneg (a * x 0 + S.a01 * x 1 + S.a02 * 0)]
    · rw [h2, h1]
      have : 0 < f * (a * x 0) ^ 2 := by positivity
      nlinarith
  exact pos_of_mul_pos_right hpos (by positivity)

end Sym3

/-- The matrix of a `Mat3`. -/
def Mat3.toMatrix (W : Mat3) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![W.w00, W.w01, W.w02; W.w10, W.w11, W.w12; W.w20, W.w21, W.w22]

theorem Sym3.toMatrix_congr (S : Sym3) (W : Mat3) :
    (S.congr W).toMatrix = W.toMatrixᵀ * S.toMatrix * W.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sym3.congr, Sym3.toMatrix, Mat3.toMatrix, Sym3.bil, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- `noRep F m p k`: for `p > 1` and `k > 0`, no value `F(x) - m s²` with `p ∤ s` is divisible by
`p ^ k` (`noRep_sound`). Checked over residues modulo `p ^ k`. -/
def noRep (F : Sym3) (m : ℤ) (p k : ℕ) : Bool :=
  let M : ℕ := p ^ k
  let U : List ℤ :=
    ((List.range M).filter fun s => s % p ≠ 0).map fun s : ℕ => (m * (s : ℤ) ^ 2) % M
  (List.range M).all fun x => (List.range M).all fun y => (List.range M).all fun z =>
    !(U.contains (F.eval x y z % M))

theorem noRep_sound {F : Sym3} {m : ℤ} {p k : ℕ} (h : noRep F m p k = true) (hp : 1 < p)
    (hk : 0 < k) (x : Fin 3 → ℤ) (s : ℤ) (hs : ¬ (p : ℤ) ∣ s) :
    ¬ (p : ℤ) ^ k ∣ qform F.toMatrix x - m * s ^ 2 := by
  intro hdvd
  set M : ℕ := p ^ k with hM
  have hMpos : 0 < M := pow_pos (by omega) k
  have hMz : (0 : ℤ) < M := by exact_mod_cast hMpos
  have hpM : (p : ℤ) ∣ (M : ℤ) := by
    rw [hM]; push_cast; exact dvd_pow_self _ hk.ne'
  set x' : Fin 3 → ℤ := fun i => x i % M with hx'
  have hx'i : ∀ i, x' i = x i % M := fun i => rfl
  have hxx : ∀ i, (M : ℤ) ∣ x' i - x i := fun i =>
    ⟨-(x i / M), by rw [hx'i, Int.emod_def]; ring⟩
  set s' : ℤ := s % M with hs'
  have hss : (M : ℤ) ∣ s' - s := ⟨-(s / M), by rw [hs', Int.emod_def]; ring⟩
  have hcong : (M : ℤ) ∣ qform F.toMatrix x' - m * s' ^ 2 := by
    have h1 := qform_sub_dvd F.toMatrix hxx
    have h2 : (M : ℤ) ∣ m * s' ^ 2 - m * s ^ 2 := by
      have : m * s' ^ 2 - m * s ^ 2 = m * (s' + s) * (s' - s) := by ring
      rw [this]; exact hss.mul_left _
    have h3 : (M : ℤ) ∣ qform F.toMatrix x - m * s ^ 2 := by rw [hM]; push_cast; exact hdvd
    have := dvd_sub (dvd_add h1 h3) h2
    convert this using 1; ring
  have hnn : ∀ i, 0 ≤ x' i := fun i => by rw [hx'i]; exact Int.emod_nonneg _ hMz.ne'
  have hlt : ∀ i, (x' i).toNat < M := fun i => by
    have := Int.emod_lt_of_pos (x i) hMz; have := hx'i i; omega
  have hs0 : 0 ≤ s' := Int.emod_nonneg _ hMz.ne'
  have hslt : s'.toNat < M := by have := Int.emod_lt_of_pos s hMz; omega
  simp only [noRep, List.all_eq_true, List.mem_range] at h
  have hx := h (x' 0).toNat (hlt 0) (x' 1).toNat (hlt 1) (x' 2).toNat (hlt 2)
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hx
  apply hx
  rw [List.mem_map]
  refine ⟨s'.toNat, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨hslt, ?_⟩
    simp only [ne_eq, decide_eq_true_eq]
    intro hps
    apply hs
    have h1 : (p : ℤ) ∣ s' := by
      rw [← Int.toNat_of_nonneg hs0]; exact_mod_cast Nat.dvd_of_mod_eq_zero hps
    have := dvd_sub h1 (hpM.trans hss)
    simpa using this
  · simp only [Int.toNat_of_nonneg hs0, Int.toNat_of_nonneg (hnn _)]
    rw [← Sym3.qform_toMatrix]
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hcong)).symm

/-- The reason a reduced form is harmless; see the module docstring. -/
inductive Verdict
  /-- The form is `Wᵀ Sⱼ W` for the target `Sⱼ`. -/
  | equiv (j : ℕ) (W : Mat3)
  /-- The form represents `H(w)`, which `T` does not represent modulo `p ^ k` up to unit
  squares. -/
  | obsH (w₀ w₁ w₂ : ℤ) (p k : ℕ)
  /-- `T` represents `T(v)`, which the form does not represent modulo `p ^ k` up to unit
  squares. -/
  | obsT (v₀ v₁ v₂ : ℤ) (p k : ℕ)
  deriving DecidableEq, Repr

/-- A reduced form together with its verdict. -/
structure Entry where
  /-- The reduced form. -/
  form : Sym3
  /-- Why it is harmless. -/
  verdict : Verdict
  deriving DecidableEq, Repr

/-- The validity of one verdict for the form `T` of determinant `d` and the targets. -/
def Entry.valid (T : Sym3) (d : ℤ) (targets : List Sym3) (e : Entry) : Bool :=
  match e.verdict with
  | .equiv j W => decide (j < targets.length) && decide ((targets.getD j T).congr W = e.form)
  | .obsH w₀ w₁ w₂ p k => decide (1 < p) && decide (0 < k) && decide ((p : ℤ) ∣ 2 * d) &&
      noRep T (e.form.eval w₀ w₁ w₂) p k
  | .obsT v₀ v₁ v₂ p k => decide (1 < p) && decide (0 < k) && decide ((p : ℤ) ∣ 2 * d) &&
      noRep e.form (T.eval v₀ v₁ v₂) p k

/-- The integers `lo, lo + 1, …, hi`. -/
def intRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo + 1).toNat).map fun i : ℕ => lo + (i : ℤ)

theorem mem_intRange {lo hi x : ℤ} (h₁ : lo ≤ x) (h₂ : x ≤ hi) : x ∈ intRange lo hi := by
  rw [intRange, List.mem_map]
  refine ⟨(x - lo).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · omega

/-- The reduced form with parameters `a = H₀₀`, `b₁ = H₀₁`, `b₂ = H₀₂`, `f₁₁ = (schur H)₀₀`,
`f₁₂ = (schur H)₀₁` and determinant `d`, if these parameters satisfy the reduction conditions;
see `IsReduced`. -/
def reducedOf (d a b₁ b₂ f₁₁ f₁₂ : ℤ) : Option Sym3 :=
  let f₂₂ := (a * d + f₁₂ ^ 2) / f₁₁
  if 0 < a ∧ |2 * b₁| ≤ a ∧ |2 * b₂| ≤ a ∧ 0 < f₁₁ ∧ |2 * f₁₂| ≤ f₁₁ ∧ f₁₁ ∣ a * d + f₁₂ ^ 2 ∧
      f₁₁ ≤ f₂₂ ∧ a ∣ f₁₁ + b₁ ^ 2 ∧ a ∣ f₁₂ + b₁ * b₂ ∧ a ∣ f₂₂ + b₂ ^ 2 ∧
      a ≤ (f₁₁ + b₁ ^ 2) / a ∧ a ≤ (f₂₂ + b₂ ^ 2) / a then
    some ⟨a, b₁, b₂, (f₁₁ + b₁ ^ 2) / a, (f₁₂ + b₁ * b₂) / a, (f₂₂ + b₂ ^ 2) / a⟩
  else none

/-- A certificate: bounds `A` for `H₀₀` and `F` for `(schur H)₀₀`, a list of targets and a list
of entries. -/
structure GenusCert where
  /-- A bound for the first diagonal entry of a reduced form. -/
  boundA : ℕ
  /-- A bound for the first entry of the binary part of a reduced form. -/
  boundF : ℕ
  /-- The target forms. -/
  targets : List Sym3
  /-- The verdicts. -/
  entries : List Entry

/-- The checker: the bounds are bounds, every reduced form of determinant `d` has a valid entry.
-/
def GenusCert.check (C : GenusCert) (T : Sym3) (d : ℤ) : Bool :=
  decide (64 * d < 27 * ((C.boundA : ℤ) + 1) ^ 3) &&
  decide (4 * (C.boundA : ℤ) * d < 3 * ((C.boundF : ℤ) + 1) ^ 2) &&
  (List.range C.boundA).all fun a' =>
    (intRange (-(a' + 1 : ℤ)) (a' + 1)).all fun b₁ =>
      (intRange (-(a' + 1 : ℤ)) (a' + 1)).all fun b₂ =>
        (List.range C.boundF).all fun f' =>
          (intRange (-(f' + 1 : ℤ)) (f' + 1)).all fun f₁₂ =>
            match reducedOf d (a' + 1) b₁ b₂ (f' + 1) f₁₂ with
            | none => true
            | some H => C.entries.any fun e => decide (e.form = H) && e.valid T d C.targets

/-- **Soundness of the checker.** If the certificate checks, every reduced form of
determinant `d` has a valid entry. -/
theorem GenusCert.covers_of_check {C : GenusCert} {T : Sym3} {d : ℤ} (hC : C.check T d = true)
    {H : Matrix (Fin 3) (Fin 3) ℤ} (hred : IsReduced H d) :
    ∃ e ∈ C.entries, e.form = Sym3.ofMatrix H ∧ e.valid T d C.targets = true := by
  simp only [GenusCert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hC
  obtain ⟨⟨hA, hF⟩, hall⟩ := hC
  obtain ⟨hpos, hb1, hb2, h11, h22, hf0, hf12, hf, hdet, hsq, hcube⟩ := hred
  set a := H 0 0 with ha
  set f₁₁ := schur H 0 0 with hf₁₁
  set f₁₂ := schur H 0 1 with hf₁₂
  have hf11def : f₁₁ = a * H 1 1 - H 0 1 ^ 2 := by simp [hf₁₁, schur]; ring
  have hf12def : f₁₂ = a * H 1 2 - H 0 1 * H 0 2 := by
    simp only [hf₁₂, schur, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ha]
  have hf22def : schur H 1 1 = a * H 2 2 - H 0 2 ^ 2 := by simp [schur]; ring
  -- the parameters lie in the enumerated ranges
  have haA : a ≤ C.boundA := by
    by_contra hcon
    push Not at hcon
    have : (C.boundA : ℤ) + 1 ≤ a := by omega
    have h3 : ((C.boundA : ℤ) + 1) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    linarith
  have hfF : f₁₁ ≤ C.boundF := by
    by_contra hcon
    push Not at hcon
    have : (C.boundF : ℤ) + 1 ≤ f₁₁ := by omega
    have h2 : ((C.boundF : ℤ) + 1) ^ 2 ≤ f₁₁ ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    have hd : 0 ≤ d := by nlinarith
    have : 4 * a * d ≤ 4 * (C.boundA : ℤ) * d := by
      have := mul_le_mul_of_nonneg_right haA hd; linarith
    linarith
  have hb1' := abs_le.mp hb1
  have hb2' := abs_le.mp hb2
  have hf12' := abs_le.mp hf12
  have key := hall (a - 1).toNat (by omega) (H 0 1) (mem_intRange (by omega) (by omega))
    (H 0 2) (mem_intRange (by omega) (by omega)) (f₁₁ - 1).toNat (by omega) f₁₂
    (mem_intRange (by omega) (by omega))
  have hacast : ((a - 1).toNat : ℤ) + 1 = a := by omega
  have hfcast : ((f₁₁ - 1).toNat : ℤ) + 1 = f₁₁ := by omega
  rw [hacast, hfcast] at key
  -- the enumerated form is `H`
  have hf22eq : (a * d + f₁₂ ^ 2) / f₁₁ = schur H 1 1 := by
    rw [show a * d + f₁₂ ^ 2 = f₁₁ * schur H 1 1 by linarith]
    exact Int.mul_ediv_cancel_left _ hf0.ne'
  have hq11 : (f₁₁ + H 0 1 ^ 2) / a = H 1 1 := by
    rw [hf11def, show a * H 1 1 - H 0 1 ^ 2 + H 0 1 ^ 2 = a * H 1 1 by ring]
    exact Int.mul_ediv_cancel_left _ hpos.ne'
  have hq12 : (f₁₂ + H 0 1 * H 0 2) / a = H 1 2 := by
    rw [hf12def, show a * H 1 2 - H 0 1 * H 0 2 + H 0 1 * H 0 2 = a * H 1 2 by ring]
    exact Int.mul_ediv_cancel_left _ hpos.ne'
  have hq22 : (schur H 1 1 + H 0 2 ^ 2) / a = H 2 2 := by
    rw [hf22def, show a * H 2 2 - H 0 2 ^ 2 + H 0 2 ^ 2 = a * H 2 2 by ring]
    exact Int.mul_ediv_cancel_left _ hpos.ne'
  have hred' : reducedOf d a (H 0 1) (H 0 2) f₁₁ f₁₂ = some (Sym3.ofMatrix H) := by
    rw [reducedOf, hf22eq, hq11, hq22]
    have hcond : 0 < a ∧ |2 * H 0 1| ≤ a ∧ |2 * H 0 2| ≤ a ∧ 0 < f₁₁ ∧ |2 * f₁₂| ≤ f₁₁ ∧
        f₁₁ ∣ a * d + f₁₂ ^ 2 ∧ f₁₁ ≤ schur H 1 1 ∧ a ∣ f₁₁ + H 0 1 ^ 2 ∧
        a ∣ f₁₂ + H 0 1 * H 0 2 ∧ a ∣ schur H 1 1 + H 0 2 ^ 2 ∧ a ≤ H 1 1 ∧ a ≤ H 2 2 :=
      ⟨hpos, hb1, hb2, hf0, hf12, ⟨schur H 1 1, by linarith⟩, hf, ⟨H 1 1, by
        rw [hf11def]; ring⟩, ⟨H 1 2, by rw [hf12def]; ring⟩, ⟨H 2 2, by rw [hf22def]; ring⟩,
        h11, h22⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hq12]
    rfl
  rw [hred'] at key
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at key
  obtain ⟨e, he, hform, hvalid⟩ := key
  exact ⟨e, he, hform, hvalid⟩

end MathlibExt.NumberTheory.TernaryGenus
