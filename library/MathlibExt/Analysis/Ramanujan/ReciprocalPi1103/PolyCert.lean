/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic machinery: sparse integer polynomials, formal derivatives, Kronecker certificates

A polynomial in `u, v` is a list of monomials `(c, i, j)` meaning `c * u ^ i * v ^ j`. Lists are
never normalized: `++` is addition, `lmul` multiplication, `lneg` negation. For efficient
evaluation, the data are stored as rows `(j, [(c, i), ...])` and `flat` turns rows into a list.

`kronecker_zero` is the certificate principle. Suppose `L` has `u`-exponents `< N`, the sum of
the absolute values of its coefficients is `< B`, and `L(B, B^N) = 0` in `ℤ`. Then `L`
evaluates to `0` in every commutative ring.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace PolyCert

open Filter Topology

/- A monomial `(c, i, j)` stands for `c * u ^ i * v ^ j`. -/
abbrev Mono := ℤ × ℕ × ℕ

/- Evaluation in any commutative ring. -/
def evalM {R : Type*} [CommRing R] (L : List Mono) (u v : R) : R :=
  (L.map fun m => (m.1 : R) * u ^ m.2.1 * v ^ m.2.2).sum

@[simp] private theorem evalM_nil {R : Type*} [CommRing R] (u v : R) : evalM [] u v = 0 := rfl

theorem evalM_cons {R : Type*} [CommRing R] (m : Mono) (L : List Mono) (u v : R) :
    evalM (m :: L) u v = (m.1 : R) * u ^ m.2.1 * v ^ m.2.2 + evalM L u v := by
  simp [evalM]

theorem evalM_append {R : Type*} [CommRing R] (L₁ L₂ : List Mono) (u v : R) :
    evalM (L₁ ++ L₂) u v = evalM L₁ u v + evalM L₂ u v := by
  simp [evalM]

/- Negation. -/
def lneg (L : List Mono) : List Mono := L.map fun m => (-m.1, m.2)

theorem evalM_lneg {R : Type*} [CommRing R] (L : List Mono) (u v : R) :
    evalM (lneg L) u v = -evalM L u v := by
  induction L with
  | nil => simp [lneg]
  | cons m L ih =>
    simp only [lneg, List.map_cons] at ih ⊢
    rw [evalM_cons, evalM_cons, ih]; push_cast; ring

/- Scalar multiple. -/
def lscale (c : ℤ) (L : List Mono) : List Mono := L.map fun m => (c * m.1, m.2)

private theorem evalM_lscale {R : Type*} [CommRing R] (c : ℤ) (L : List Mono) (u v : R) :
    evalM (lscale c L) u v = c * evalM L u v := by
  induction L with
  | nil => simp [lscale]
  | cons m L ih =>
    simp only [lscale, List.map_cons] at ih ⊢
    rw [evalM_cons, evalM_cons, ih]; push_cast; ring

/- Unnormalized product: all pairwise monomial products. -/
def lmul (L₁ L₂ : List Mono) : List Mono :=
  L₁.flatMap fun a => L₂.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private theorem evalM_map_mul {R : Type*} [CommRing R] (a : Mono) (L₂ : List Mono) (u v : R) :
    evalM (L₂.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) u v =
      (a.1 : R) * u ^ a.2.1 * v ^ a.2.2 * evalM L₂ u v := by
  induction L₂ with
  | nil => simp
  | cons b L₂ ih =>
    simp only [List.map_cons]
    rw [evalM_cons, evalM_cons, ih]; push_cast; ring

private theorem lmul_cons (a : Mono) (L₁ L₂ : List Mono) :
    lmul (a :: L₁) L₂ =
      (L₂.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) ++ lmul L₁ L₂ := by
  simp [lmul]

theorem evalM_lmul {R : Type*} [CommRing R] (L₁ L₂ : List Mono) (u v : R) :
    evalM (lmul L₁ L₂) u v = evalM L₁ u v * evalM L₂ u v := by
  induction L₁ with
  | nil => simp [lmul]
  | cons a L₁ ih =>
    rw [lmul_cons, evalM_append, ih, evalM_cons, add_mul, evalM_map_mul]

/- The constant polynomial `1`. -/
def lone : List Mono := [(1, 0, 0)]

private theorem evalM_lone {R : Type*} [CommRing R] (u v : R) : evalM lone u v = 1 := by
  simp [lone, evalM]

/- Powers. -/
def lpow (L : List Mono) : ℕ → List Mono
  | 0 => lone
  | n + 1 => lmul (lpow L n) L

private theorem evalM_lpow {R : Type*} [CommRing R] (L : List Mono) (n : ℕ) (u v : R) :
    evalM (lpow L n) u v = evalM L u v ^ n := by
  induction n with
  | zero => simp [lpow, evalM_lone]
  | succ n ih => simp [lpow, evalM_lmul, ih, pow_succ]

/-! ### Absolute coefficient sum and `u`-degree -/

/- Sum of absolute values of the listed coefficients. -/
def l1 (L : List Mono) : ℕ := (L.map fun m => m.1.natAbs).sum

/- Largest `u`-exponent. -/
def maxU (L : List Mono) : ℕ := (L.map fun m => m.2.1).foldr max 0

theorem le_maxU {L : List Mono} {m : Mono} (h : m ∈ L) : m.2.1 ≤ maxU L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [maxU, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

@[simp] theorem l1_append (L₁ L₂ : List Mono) : l1 (L₁ ++ L₂) = l1 L₁ + l1 L₂ := by
  simp [l1]

@[simp] theorem l1_lneg (L : List Mono) : l1 (lneg L) = l1 L := by
  simp [l1, lneg, Function.comp_def]

private theorem l1_lscale (c : ℤ) (L : List Mono) : l1 (lscale c L) = c.natAbs * l1 L := by
  induction L with
  | nil => simp [l1, lscale]
  | cons m L ih =>
    simp only [l1, lscale, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.natAbs_mul, mul_add]

private theorem l1_map_mul (a : Mono) (L₂ : List Mono) :
    l1 (L₂.map fun b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) = a.1.natAbs * l1 L₂ := by
  induction L₂ with
  | nil => simp [l1]
  | cons b L₂ ih =>
    simp only [l1, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.natAbs_mul, mul_add]

theorem l1_lmul (L₁ L₂ : List Mono) : l1 (lmul L₁ L₂) = l1 L₁ * l1 L₂ := by
  induction L₁ with
  | nil => simp [l1, lmul]
  | cons a L₁ ih =>
    rw [lmul_cons, l1_append, ih, l1_map_mul]
    simp [l1, add_mul]

private theorem l1_lpow (L : List Mono) (n : ℕ) : l1 (lpow L n) = l1 L ^ n := by
  induction n with
  | zero => simp [lpow, lone, l1]
  | succ n ih => simp [lpow, l1_lmul, ih, pow_succ]

theorem mem_lmul_le {L₁ L₂ : List Mono} {d₁ d₂ : ℕ} (h₁ : ∀ m ∈ L₁, m.2.1 ≤ d₁)
    (h₂ : ∀ m ∈ L₂, m.2.1 ≤ d₂) : ∀ m ∈ lmul L₁ L₂, m.2.1 ≤ d₁ + d₂ := by
  intro m hm
  simp only [lmul, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  exact Nat.add_le_add (h₁ a ha) (h₂ b hb)

private theorem mem_lpow_le {L : List Mono} {d : ℕ} (h : ∀ m ∈ L, m.2.1 ≤ d) (n : ℕ) :
    ∀ m ∈ lpow L n, m.2.1 ≤ n * d := by
  induction n with
  | zero => intro m hm; simp only [lpow, lone, List.mem_singleton] at hm; subst hm; simp
  | succ n ih =>
    intro m hm
    have := mem_lmul_le ih h m hm
    simpa [lpow, Nat.succ_mul] using this

/-! ### Substitution of polynomials into an integer polynomial in several variables -/

/- An integer polynomial in `k` variables: terms `(c, [e₁, …, e_k])`. -/
abbrev MTerm := ℤ × List ℕ

/- Value of `∏ xᵢ ^ eᵢ`. -/
def monoVal {R : Type*} [CommRing R] : List R → List ℕ → R
  | x :: xs, e :: es => x ^ e * monoVal xs es
  | _, _ => 1

/- Value of an `MTerm` polynomial. -/
def mEval {R : Type*} [CommRing R] (K : List MTerm) (xs : List R) : R :=
  (K.map fun t => (t.1 : R) * monoVal xs t.2).sum

/- `∏ Lᵢ ^ eᵢ` as an unnormalized list. -/
def lmono : List (List Mono) → List ℕ → List Mono
  | L :: Ls, e :: es => lmul (lpow L e) (lmono Ls es)
  | _, _ => lone

/- Substitute polynomial lists into `K`. -/
def lsubst (K : List MTerm) (Ls : List (List Mono)) : List Mono :=
  K.flatMap fun t => lscale t.1 (lmono Ls t.2)

private theorem evalM_lmono {R : Type*} [CommRing R] (Ls : List (List Mono)) (es : List ℕ)
    (u v : R) :
    evalM (lmono Ls es) u v = monoVal (Ls.map fun L => evalM L u v) es := by
  induction Ls generalizing es with
  | nil => cases es <;> simp [lmono, monoVal, evalM_lone]
  | cons L Ls ih =>
    cases es with
    | nil => simp [lmono, monoVal, evalM_lone]
    | cons e es => simp [lmono, monoVal, evalM_lmul, evalM_lpow, ih]

theorem evalM_lsubst {R : Type*} [CommRing R] (K : List MTerm) (Ls : List (List Mono))
    (u v : R) : evalM (lsubst K Ls) u v = mEval K (Ls.map fun L => evalM L u v) := by
  induction K with
  | nil => simp [lsubst, mEval]
  | cons t K ih =>
    simp only [lsubst, mEval, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalM_append, ih, evalM_lscale, evalM_lmono]

/- `ℕ`-valued bound for `l1` after substitution. -/
def monoValN : List ℕ → List ℕ → ℕ
  | x :: xs, e :: es => x ^ e * monoValN xs es
  | _, _ => 1

/- `l1` bound for `lsubst`. -/
def l1Bound (K : List MTerm) (ls : List ℕ) : ℕ :=
  (K.map fun t => t.1.natAbs * monoValN ls t.2).sum

private theorem l1_lmono (Ls : List (List Mono)) (es : List ℕ) :
    l1 (lmono Ls es) = monoValN (Ls.map l1) es := by
  induction Ls generalizing es with
  | nil => cases es <;> simp [lmono, monoValN, lone, l1]
  | cons L Ls ih =>
    cases es with
    | nil => simp [lmono, monoValN, lone, l1]
    | cons e es => simp [lmono, monoValN, l1_lmul, l1_lpow, ih]

theorem l1_lsubst (K : List MTerm) (Ls : List (List Mono)) :
    l1 (lsubst K Ls) = l1Bound K (Ls.map l1) := by
  induction K with
  | nil => simp [lsubst, l1Bound, l1]
  | cons t K ih =>
    simp only [lsubst, l1Bound, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [l1_append, ih, l1_lscale, l1_lmono]

/- `u`-degree bound of a monomial product. -/
def degMono : List ℕ → List ℕ → ℕ
  | d :: ds, e :: es => e * d + degMono ds es
  | _, _ => 0

/- `u`-degree bound for `lsubst`. -/
def degBound (K : List MTerm) (ds : List ℕ) : ℕ :=
  (K.map fun t => degMono ds t.2).foldr max 0

private theorem mem_lmono_le (Ls : List (List Mono)) (es : List ℕ) :
    ∀ m ∈ lmono Ls es, m.2.1 ≤ degMono (Ls.map maxU) es := by
  induction Ls generalizing es with
  | nil =>
    cases es <;> intro m hm <;> simp only [lmono, lone, List.mem_singleton] at hm <;>
      subst hm <;> simp
  | cons L Ls ih =>
    cases es with
    | nil => intro m hm; simp only [lmono, lone, List.mem_singleton] at hm; subst hm; simp
    | cons e es =>
      intro m hm
      have := mem_lmul_le (mem_lpow_le (fun m hm => le_maxU hm) e) (ih es) m hm
      simpa [degMono] using this

theorem mem_lsubst_le (K : List MTerm) (Ls : List (List Mono)) :
    ∀ m ∈ lsubst K Ls, m.2.1 ≤ degBound K (Ls.map maxU) := by
  intro m hm
  simp only [lsubst, List.mem_flatMap] at hm
  obtain ⟨t, ht, hm⟩ := hm
  simp only [lscale, List.mem_map] at hm
  obtain ⟨m', hm', rfl⟩ := hm
  refine (mem_lmono_le Ls t.2 m' hm').trans ?_
  unfold degBound
  induction K with
  | nil => simp at ht
  | cons t' K ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-! ### Rows and fast Kronecker evaluation -/

/- Row format: `(j, [(c, i), …])` stands for `v ^ j * ∑ c * u ^ i`. -/
abbrev Rows := List (ℕ × List (ℤ × ℕ))

/- Rows as a monomial list. -/
def flat (r : Rows) : List Mono := r.flatMap fun row => row.2.map fun t => (t.1, t.2, row.1)

/- Fast integer evaluation at `(B, B ^ N)`. -/
def evalRK (r : Rows) (B N : ℕ) : ℤ :=
  (r.map fun row => ((B ^ (N * row.1) : ℕ) : ℤ) *
    (row.2.map fun t => t.1 * ((B ^ t.2 : ℕ) : ℤ)).sum).sum

theorem evalRK_eq (r : Rows) (B N : ℕ) :
    evalRK r B N = evalM (flat r) (B : ℤ) ((B ^ N : ℕ) : ℤ) := by
  induction r with
  | nil => simp [evalRK, flat]
  | cons row r ih =>
    simp only [evalRK, flat, List.map_cons, List.sum_cons, List.flatMap_cons] at ih ⊢
    rw [evalM_append, ← ih]
    congr 1
    obtain ⟨j, ts⟩ := row
    simp only
    induction ts with
    | nil => simp
    | cons t ts ih2 =>
      simp only [List.map_cons, List.sum_cons]
      rw [evalM_cons, mul_add, ih2]
      push_cast; rw [pow_mul]; ring

/- Canonical row form: rows strictly increasing in the `v`-exponent, each row nonempty with
strictly increasing `u`-exponents and nonzero coefficients. Decidable, so data can be checked
with `decide +kernel`. -/
def RowsCanonical (r : Rows) : Prop :=
  r.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ row ∈ r, row.2 ≠ [] ∧ row.2.Pairwise (fun a b => a.2 < b.2) ∧ ∀ t ∈ row.2, t.1 ≠ 0

instance (r : Rows) : Decidable (RowsCanonical r) := by
  unfold RowsCanonical; infer_instance

/- In canonical form every monomial `u ^ i * v ^ j` occurs exactly once, with a nonzero
coefficient: the list is the support of the polynomial. -/
theorem RowsCanonical.nodup {r : Rows} (h : RowsCanonical r) :
    ((flat r).map fun m => (m.2.1, m.2.2)).Nodup ∧ ∀ m ∈ flat r, m.1 ≠ 0 := by
  obtain ⟨hr, hrow⟩ := h
  constructor
  · simp only [flat, List.map_flatMap, List.map_map, Function.comp_def]
    rw [List.nodup_flatMap]
    refine ⟨fun row hrw => ?_, ?_⟩
    · obtain ⟨-, hp, -⟩ := hrow row hrw
      refine (List.pairwise_map.mpr (hp.imp ?_))
      intro a b hab heq
      exact absurd (congrArg Prod.fst heq) hab.ne
    · refine hr.imp ?_
      intro a b hab
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨t, -, rfl⟩ ⟨t', -, ht'⟩
      exact hab.ne (congrArg Prod.snd ht').symm
  · intro m hm
    simp only [flat, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨row, hrw, t, ht, rfl⟩ := hm
    exact (hrow row hrw).2.2 t ht

/- Row-level `∂/∂u`. -/
def rdU (r : Rows) : Rows := r.map fun row => (row.1, row.2.map fun t => (t.1 * t.2, t.2 - 1))

/- Row-level `∂/∂v`. -/
def rdV (r : Rows) : Rows := r.map fun row => (row.1 - 1, row.2.map fun t => (t.1 * row.1, t.2))

/- Formal `∂/∂u` of a monomial list. -/
def dU (L : List Mono) : List Mono := L.map fun m => (m.1 * m.2.1, m.2.1 - 1, m.2.2)

/- Formal `∂/∂v` of a monomial list. -/
def dV (L : List Mono) : List Mono := L.map fun m => (m.1 * m.2.2, m.2.1, m.2.2 - 1)

theorem flat_rdU (r : Rows) : flat (rdU r) = dU (flat r) := by
  simp [flat, rdU, dU, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem flat_rdV (r : Rows) : flat (rdV r) = dV (flat r) := by
  simp [flat, rdV, dV, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem maxU_dU_le (L : List Mono) : ∀ m ∈ dU L, m.2.1 ≤ maxU L := by
  intro m hm
  simp only [dU, List.mem_map] at hm
  obtain ⟨a, ha, rfl⟩ := hm
  exact (Nat.sub_le _ _).trans (le_maxU ha)

theorem maxU_dV_le (L : List Mono) : ∀ m ∈ dV L, m.2.1 ≤ maxU L := by
  intro m hm
  simp only [dV, List.mem_map] at hm
  obtain ⟨a, ha, rfl⟩ := hm
  exact le_maxU (m := a) ha

/-! ### Formal partials are the true partial derivatives -/

/- Chain rule along a curve `y ↦ (y, w y)`: the formal partials are the true partials. -/
theorem hasDerivAt_evalM (L : List Mono) {w : ℝ → ℝ} {w' x : ℝ} (hw : HasDerivAt w w' x) :
    HasDerivAt (fun y => evalM L y (w y))
      (evalM (dU L) x (w x) + evalM (dV L) x (w x) * w') x := by
  induction L with
  | nil => simpa [evalM, dU, dV] using hasDerivAt_const x (0 : ℝ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun y => (c : ℝ) * y ^ i * w y ^ j)
        ((c : ℝ) * (i * x ^ (i - 1)) * w x ^ j + (c : ℝ) * x ^ i * (j * w x ^ (j - 1) * w')) x :=
      ((hasDerivAt_pow i x).const_mul (c : ℝ)).mul (hw.pow j)
    have hf : (fun y => evalM ((c, i, j) :: L) y (w y)) =
        (fun y => (c : ℝ) * y ^ i * w y ^ j) + fun y => evalM L y (w y) := by
      funext y; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hU : dU ((c, i, j) :: L) = (c * i, i - 1, j) :: dU L := rfl
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hU, hV, evalM_cons, evalM_cons]
    push_cast
    ring

/- Chain rule in the second variable only. -/
theorem hasDerivAt_evalM_snd (L : List Mono) (u y : ℝ) :
    HasDerivAt (fun z => evalM L u z) (evalM (dV L) u y) y := by
  induction L with
  | nil => simpa [dV] using hasDerivAt_const y (0 : ℝ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun z => (c : ℝ) * u ^ i * z ^ j)
        ((c : ℝ) * u ^ i * (j * y ^ (j - 1))) y :=
      (hasDerivAt_pow j y).const_mul _
    have hf : (fun z => evalM ((c, i, j) :: L) u z) =
        (fun z => (c : ℝ) * u ^ i * z ^ j) + fun z => evalM L u z := by
      funext z; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hV, evalM_cons]; push_cast; ring

theorem deriv_fst (L : List Mono) (u v : ℝ) :
    deriv (fun x => evalM L x v) u = evalM (dU L) u v := by
  simpa using (hasDerivAt_evalM L (hasDerivAt_const u v)).deriv

theorem deriv_snd (L : List Mono) (u v : ℝ) :
    deriv (fun y => evalM L u y) v = evalM (dV L) u v := (hasDerivAt_evalM_snd L u v).deriv

/- Polynomial lists are smooth functions of `(u, v)`. -/
theorem contDiff_evalM (L : List Mono) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ => evalM L p.1 p.2) := by
  induction L with
  | nil => simpa [evalM] using (contDiff_const : ContDiff ℝ n fun _ : ℝ × ℝ => (0 : ℝ))
  | cons m L ih =>
    simp only [evalM, List.map_cons, List.sum_cons] at ih ⊢
    exact ((contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)).add ih

/-! ### The Kronecker principle -/

/- The monomial list as a multivariate polynomial. -/
private noncomputable def toMv (L : List Mono) : MvPolynomial (Fin 2) ℤ :=
  (L.map fun m => MvPolynomial.monomial (Finsupp.single 0 m.2.1 + Finsupp.single 1 m.2.2) m.1).sum

private theorem eval_toMv {R : Type*} [CommRing R] (L : List Mono) (u v : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (toMv L) = evalM L u v := by
  induction L with
  | nil => simp [toMv]
  | cons m L ih =>
    simp only [toMv, List.map_cons, List.sum_cons] at ih ⊢
    rw [MvPolynomial.eval₂_add, ih, evalM_cons, MvPolynomial.eval₂_monomial]
    congr 1
    rw [Finsupp.prod_add_index (by simp) (by intros; rw [pow_add])]
    simp [Finsupp.prod_single_index]
    ring

private theorem abs_coeff_toMv_le (L : List Mono) (n : Fin 2 →₀ ℕ) :
    |(toMv L).coeff n| ≤ (l1 L : ℤ) := by
  induction L with
  | nil => simp [toMv, l1]
  | cons m L ih =>
    simp only [toMv, l1, List.map_cons, List.sum_cons] at ih ⊢
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp

private theorem support_toMv_lt (L : List Mono) (N : ℕ) (hU : ∀ m ∈ L, m.2.1 < N) :
    ∀ n ∈ (toMv L).support, n 0 < N := by
  induction L with
  | nil => simp [toMv]
  | cons m L ih =>
    intro n hn
    simp only [toMv, List.map_cons, List.sum_cons] at hn
    rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with h | h
    · have := MvPolynomial.support_monomial_subset h
      simp only [Finset.mem_singleton] at this
      subst this
      simpa using hU m (by simp)
    · exact ih (fun m' hm' => hU m' (by simp [hm'])) n (by simpa [toMv] using h)

/- Digit lemma: `∑ cᵢ B^{eᵢ} = 0` with distinct exponents and `|cᵢ| < B`
forces all `cᵢ = 0`. -/
private theorem digits_zero {ι : Type*} (B : ℤ) (hB : 0 < B) (e : ι → ℕ) (c : ι → ℤ) :
    ∀ (s : Finset ι), Set.InjOn e s → (∀ i ∈ s, |c i| < B) →
      ∑ i ∈ s, c i * B ^ e i = 0 → ∀ i ∈ s, c i = 0 := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hinj hc hsum
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image e hne
    have hrest : ∀ i ∈ s.erase i₀, B ^ (e i₀ + 1) ∣ c i * B ^ e i := by
      intro i hi
      have hne' : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hi' := Finset.mem_of_mem_erase hi
      have hlt : e i₀ < e i :=
        lt_of_le_of_ne (hmin i hi') (fun h => hne' (hinj hi' hi₀ h.symm))
      exact Dvd.dvd.mul_left (pow_dvd_pow B hlt) _
    have hsplit := Finset.add_sum_erase s (fun i => c i * B ^ e i) hi₀
    have hdvd : B ^ (e i₀ + 1) ∣ c i₀ * B ^ e i₀ := by
      have h1 : B ^ (e i₀ + 1) ∣ ∑ i ∈ s.erase i₀, c i * B ^ e i := Finset.dvd_sum hrest
      have h2 : c i₀ * B ^ e i₀ = -∑ i ∈ s.erase i₀, c i * B ^ e i := by linarith
      rw [h2]; exact (dvd_neg).mpr h1
    have hci₀ : c i₀ = 0 := by
      rw [pow_succ, mul_comm (B ^ e i₀) B, mul_comm (c i₀)] at hdvd
      have hBpow : B ^ e i₀ ≠ 0 := pow_ne_zero _ hB.ne'
      have : B ∣ c i₀ := by
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨k, ?_⟩
        have := mul_left_cancel₀ hBpow (by rw [hk]; ring : B ^ e i₀ * c i₀ = B ^ e i₀ * (B * k))
        exact this
      exact Int.eq_zero_of_abs_lt_dvd this (hc i₀ hi₀)
    have hsum' : ∑ i ∈ s.erase i₀, c i * B ^ e i = 0 := by
      rw [hci₀] at hsplit; simp at hsplit; linarith
    intro i hi
    by_cases h : i = i₀
    · rw [h, hci₀]
    · exact ih (s.erase i₀) (Finset.erase_ssubset hi₀) (hinj.mono (by simp [Set.subset_def]; tauto))
        (fun j hj => hc j (Finset.mem_of_mem_erase hj)) hsum' i (Finset.mem_erase.mpr ⟨h, hi⟩)

private theorem mv_eq_zero_of_kronecker (p : MvPolynomial (Fin 2) ℤ) (B N : ℕ) (hB : 0 < B)
    (hdeg : ∀ n ∈ p.support, n 0 < N) (hcoef : ∀ n, |p.coeff n| < B)
    (h0 : MvPolynomial.eval ![(B : ℤ), ((B ^ N : ℕ) : ℤ)] p = 0) : p = 0 := by
  classical
  rw [MvPolynomial.eval_eq'] at h0
  have he : ∀ n : Fin 2 →₀ ℕ, (∏ i, ![(B : ℤ), ((B ^ N : ℕ) : ℤ)] i ^ n i) =
      (B : ℤ) ^ (n 0 + N * n 1) := by
    intro n
    simp [Fin.prod_univ_two, pow_add, pow_mul]
  simp_rw [he] at h0
  have hinj : Set.InjOn (fun n : Fin 2 →₀ ℕ => n 0 + N * n 1) p.support := by
    intro n hn n' hn' h
    simp only at h
    have h0n := hdeg n hn
    have h0n' := hdeg n' hn'
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) h0n
    have e1 : n 0 = n' 0 := by
      have := congrArg (· % N) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0n, Nat.mod_eq_of_lt h0n'] using this
    have e2 : n 1 = n' 1 := by
      rw [e1] at h
      exact Nat.eq_of_mul_eq_mul_left hN (by omega)
    ext i; fin_cases i <;> simp [e1, e2]
  have := digits_zero (B : ℤ) (by exact_mod_cast hB) (fun n => n 0 + N * n 1) (fun n => p.coeff n)
    p.support hinj (fun n _ => hcoef n) h0
  ext n
  by_cases hn : n ∈ p.support
  · simpa using this n hn
  · simpa using hn

/-- **Kronecker’s zero certificate for bivariate integer polynomials.** Suppose each monomial
has first exponent less than `N` and the sum of the absolute coefficients is less than `B`.
If evaluation at `(B, B^N)` in the integers is zero, then evaluation at every pair of elements
of every commutative ring is zero. -/
theorem kronecker_zero (L : List Mono) (B N : ℕ) (hU : ∀ m ∈ L, m.2.1 < N) (hB : l1 L < B)
    (h0 : evalM L (B : ℤ) ((B ^ N : ℕ) : ℤ) = 0) :
    ∀ {R : Type*} [CommRing R] (u v : R), evalM L u v = 0 := by
  have hp : toMv L = 0 := by
    refine mv_eq_zero_of_kronecker (toMv L) B N (lt_of_le_of_lt (Nat.zero_le _) hB)
      (support_toMv_lt L N hU) ?_ ?_
    · intro n
      exact lt_of_le_of_lt (abs_coeff_toMv_le L n) (by exact_mod_cast hB)
    · rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
        show RingHom.id ℤ = Int.castRingHom ℤ from Subsingleton.elim _ _, eval_toMv]
      exact h0
  intro R _ u v
  rw [← eval_toMv, hp, MvPolynomial.eval₂_zero]

end PolyCert

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
