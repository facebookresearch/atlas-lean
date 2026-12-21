/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PolyCert
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weber's modular polynomial of degree 41 and Guillera's polynomial `P`

`phi41Table` is Sutherland's table of the Weber modular polynomial `Φ₄₁(U, V)` (entries
`(c, i, j)` with `i ≥ j`; an entry with `i > j` stands for `c (Uⁱ Vʲ + Uʲ Vⁱ)`).
Guillera (arXiv:2003.06668, §5.1) splits `Φ₄₁ = Qe + U V R` into the even–even and odd–odd
monomials and squares: `P(u, v) = Qe(√u, √v)² - u v R(√u, √v)²`, a polynomial with 143 terms,
of degree 42 in each variable. `P41` evaluates its row data `Prows`.

The polynomial identities `P41_sq`, `P41_symm` and `P41_neg` hold in every commutative ring;
each is one integer evaluation checked by the kernel through `PolyCert.kronecker_zero`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

/-- **The Weber modular polynomial of level 41.** Entries `(c, i, j)` with `i ≥ j`, standing for
$c(X^iY^j + X^jY^i)$ ($cX^iY^i$ when $i = j$), as listed in A. V. Sutherland's public tables of
Weber modular polynomials, https://math.mit.edu/~drew/WeberModPolys.html. The proofs do not assume
the table is correct: `P41_weberF_sq` proves that the polynomial built from it vanishes at
$(\mathfrak f(z)^2, \mathfrak f(41 z)^2)$. -/
def phi41Table : List (ℤ × ℕ × ℕ) := [
  (1, 42, 0), (41, 41, 17), (-1, 41, 41), (943, 40, 10), (123, 40, 34), (574, 39, 3),
  (-4059, 39, 27), (40713, 38, 20), (-155554, 37, 13), (574, 37, 37), (72939, 36, 6),
  (3772, 36, 30), (-160310, 35, 23), (733531, 34, 16), (701100, 33, 9), (-2050, 33, 33),
  (15088, 32, 2), (339111, 32, 26), (-1753160, 31, 19), (-6494359, 30, 12), (-2488864, 29, 5),
  (-462726, 29, 29), (3112310, 28, 22), (20156994, 27, 15), (11736496, 26, 8), (10496, 25, 1),
  (-3571756, 25, 25), (-36004437, 24, 18), (-28050560, 23, 11), (10422528, 22, 4),
  (45567400, 21, 21), (49796960, 20, 14), (-41039360, 19, 7), (-57148096, 17, 17),
  (86812416, 16, 10), (-16625664, 15, 3), (-118457856, 13, 13), (15450112, 12, 6),
  (-8396800, 9, 9), (8060928, 8, 2), (37617664, 5, 5), (-1048576, 1, 1)]

/-- **The Weber modular polynomial $\Phi_{41}$.**
$\Phi_{41}(U, V) = \sum c\,(U^i V^j + U^j V^i)$ over the entries $(c, i, j)$, $i > j$, of
`phi41Table`, plus $c\,U^i V^i$ for its entries with $i = j$. -/
def phi41 {R : Type*} [CommRing R] (U V : R) : R :=
  (phi41Table.map fun t => if t.2.1 = t.2.2 then (t.1 : R) * U ^ t.2.1 * V ^ t.2.2
    else (t.1 : R) * (U ^ t.2.1 * V ^ t.2.2 + U ^ t.2.2 * V ^ t.2.1)).sum

/- Guillera's polynomial `P` as rows `(j, [(c, i), …])`: `P = ∑ c uⁱ vʲ`. -/
def Prows : PolyCert.Rows := [
  (0, [(1, 42)]),
  (1, [(-1099511627776, 1), (22011707392, 13), (-94044160, 25), (30176, 37)]),
  (2, [(30112015712256, 8), (593456267264, 20), (236443392, 32)]),
  (3, [(78889959292928, 3), (-114391403986944, 15), (385873600512, 27), (-183598, 39)]),
  (4, [(1413855989202944, 10), (28331520622592, 22), (5081696128, 34)]),
  (5, [(-1302740890288128, 5), (-664200347123712, 17), (-4287296648704, 29), (1886, 41)]),
  (6, [(4555892397703168, 12), (69164844646400, 24), (4530702171, 36)]),
  (7, [(881480834220032, 7), (-640120425938944, 19), (5061231801280, 31)]),
  (8, [(30112015712256, 2), (1521549815316480, 14), (-70976121869568, 26), (317606008, 38)]),
  (9, [(11445602210545664, 9), (694742731751424, 21), (-2192173849260, 33)]),
  (10, [(1413855989202944, 4), (-3134037047181312, 16), (-3805276124800, 28), (923607, 40)]),
  (11, [(6647242257596416, 11), (15746189801472, 23), (316326987580, 35)]),
  (12, [(4555892397703168, 6), (939456707756032, 18), (9415812596201, 30)]),
  (13, [(22011707392, 1), (-6455042751463424, 13), (-40283300549600, 25), (-16747252534, 37)]),
  (14, [(1521549815316480, 8), (731812474469888, 20), (-237829757800, 32)]),
  (15, [(-114391403986944, 3), (-113863775272960, 15), (5426641338702, 27), (94207422, 39)]),
  (16, [(-3134037047181312, 10), (-70908194738432, 22), (-277250476053, 34)]),
  (17, [(-664200347123712, 5), (1775761848728576, 17), (-2517706284350, 29), (-1435, 41)]),
  (18, [(939456707756032, 12), (-67290943424837, 24), (16885948400, 36)]),
  (19, [(-640120425938944, 7), (-19566616324992, 19), (61508553912, 31)]),
  (20, [(593456267264, 2), (731812474469888, 14), (-4431762171152, 26), (432304697, 38)]),
  (21, [(694742731751424, 9), (-181701438092008, 21), (169614924744, 33)]),
  (22, [(28331520622592, 4), (-70908194738432, 16), (2858642478398, 28), (565964, 40)]),
  (23, [(15746189801472, 11), (-1222913520312, 23), (-9767462554, 35)]),
  (24, [(69164844646400, 6), (-67290943424837, 18), (229359547792, 30)]),
  (25, [(-94044160, 1), (-40283300549600, 13), (6936569721596, 25), (-633430812, 37)]),
  (26, [(-70976121869568, 8), (-4431762171152, 20), (-47821610217, 32)]),
  (27, [(385873600512, 3), (5426641338702, 15), (-27798773260, 27), (-6818259, 39)]),
  (28, [(-3805276124800, 10), (2858642478398, 22), (1451062980, 34)]),
  (29, [(-4287296648704, 5), (-2517706284350, 17), (-98496135734, 29), (82, 41)]),
  (30, [(9415812596201, 12), (229359547792, 24), (271552348, 36)]),
  (31, [(5061231801280, 7), (61508553912, 19), (6339304216, 31)]),
  (32, [(236443392, 2), (-237829757800, 14), (-47821610217, 26), (5267024, 38)]),
  (33, [(-2192173849260, 9), (169614924744, 21), (682211054, 33)]),
  (34, [(5081696128, 4), (-277250476053, 16), (1451062980, 28), (7011, 40)]),
  (35, [(316326987580, 11), (-9767462554, 23), (3283772, 35)]),
  (36, [(4530702171, 6), (16885948400, 18), (271552348, 30)]),
  (37, [(30176, 1), (-16747252534, 13), (-633430812, 25), (-303318, 37)]),
  (38, [(317606008, 8), (432304697, 20), (5267024, 32)]),
  (39, [(-183598, 3), (94207422, 15), (-6818259, 27), (1148, 39)]),
  (40, [(923607, 10), (565964, 22), (7011, 34)]),
  (41, [(1886, 5), (-1435, 17), (82, 29), (-1, 41)]),
  (42, [(1, 0)])]

/- The monomials of `P`. -/
def Pmonos : List PolyCert.Mono := PolyCert.flat Prows

/-- **Guillera's degree-41 polynomial.** The polynomial $P(u, v)$ with
$P(U^2, V^2) = \Phi_{41}(U, V)\,\Phi_{41}(U, -V)$ (`P41_sq`); it has degree $42$ in each
variable. -/
def P41 {R : Type*} [CommRing R] (u v : R) : R := PolyCert.evalM Pmonos u v

/- `P_u`. -/
def P41u {R : Type*} [CommRing R] (u v : R) : R := PolyCert.evalM (PolyCert.dU Pmonos) u v

/- `P_v`. -/
def P41v {R : Type*} [CommRing R] (u v : R) : R := PolyCert.evalM (PolyCert.dV Pmonos) u v

/-! ### Monomial-list identities, certified by `PolyCert.kronecker_zero` -/

open PolyCert

-- Two monomial lists with `L = A · C` at the Kronecker point agree in every commutative ring.
private theorem kron_mul (L A C : List Mono) (B N : ℕ)
    (hU : maxU L < N ∧ maxU A + maxU C < N) (hB : l1 L + l1 A * l1 C < B)
    (h0 : evalM L (B : ℤ) ((B ^ N : ℕ) : ℤ) =
      evalM A (B : ℤ) ((B ^ N : ℕ) : ℤ) * evalM C (B : ℤ) ((B ^ N : ℕ) : ℤ)) :
    ∀ {R : Type*} [CommRing R] (u v : R), evalM L u v = evalM A u v * evalM C u v := by
  intro R _ u v
  have key := kronecker_zero (L ++ lneg (lmul A C)) B N ?_ ?_ ?_ u v
  · rw [evalM_append, evalM_lneg, evalM_lmul] at key
    linear_combination key
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact lt_of_le_of_lt (le_maxU h) hU.1
    · simp only [lneg, List.mem_map] at h
      obtain ⟨m', hm', rfl⟩ := h
      exact lt_of_le_of_lt
        (mem_lmul_le (fun m hm => le_maxU hm) (fun m hm => le_maxU hm) m' hm') hU.2
  · rw [l1_append, l1_lneg, l1_lmul]; exact hB
  · rw [evalM_append, evalM_lneg, evalM_lmul, h0]; ring

-- Two monomial lists that agree at the Kronecker point agree in every commutative ring.
private theorem kron_eq (L A : List Mono) (B N : ℕ) (hU : maxU L < N ∧ maxU A < N)
    (hB : l1 L + l1 A < B)
    (h0 : evalM L (B : ℤ) ((B ^ N : ℕ) : ℤ) = evalM A (B : ℤ) ((B ^ N : ℕ) : ℤ)) :
    ∀ {R : Type*} [CommRing R] (u v : R), evalM L u v = evalM A u v := by
  intro R _ u v
  have key := kronecker_zero (L ++ lneg A) B N ?_ ?_ ?_ u v
  · rw [evalM_append, evalM_lneg] at key
    linear_combination key
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact lt_of_le_of_lt (le_maxU h) hU.1
    · simp only [lneg, List.mem_map] at h
      obtain ⟨m', hm', rfl⟩ := h
      exact lt_of_le_of_lt (le_maxU (m := m') hm') hU.2
  · rw [l1_append, l1_lneg]; exact hB
  · rw [evalM_append, evalM_lneg, h0]; ring

-- The monomials of `Φ₄₁`, each symmetric pair written out.
private def phiMonos : List Mono :=
  phi41Table.flatMap fun t =>
    if t.2.1 = t.2.2 then [(t.1, t.2.1, t.2.2)] else [(t.1, t.2.1, t.2.2), (t.1, t.2.2, t.2.1)]

private theorem sum_table {R : Type*} [CommRing R] (T : List (ℤ × ℕ × ℕ)) (U V : R) :
    (T.map fun t => if t.2.1 = t.2.2 then (t.1 : R) * U ^ t.2.1 * V ^ t.2.2
      else (t.1 : R) * (U ^ t.2.1 * V ^ t.2.2 + U ^ t.2.2 * V ^ t.2.1)).sum =
      evalM (T.flatMap fun t => if t.2.1 = t.2.2 then [(t.1, t.2.1, t.2.2)]
        else [(t.1, t.2.1, t.2.2), (t.1, t.2.2, t.2.1)]) U V := by
  induction T with
  | nil => simp [evalM]
  | cons t T ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, evalM_append, ih]
    split_ifs
    · simp [evalM]
    · simp [evalM]; ring

private theorem phi41_eq {R : Type*} [CommRing R] (U V : R) : phi41 U V = evalM phiMonos U V :=
  sum_table phi41Table U V

-- Substitution `(u, v) ↦ (u², v²)`.
private def msq (L : List Mono) : List Mono := L.map fun m => (m.1, 2 * m.2.1, 2 * m.2.2)

private theorem evalM_msq {R : Type*} [CommRing R] (L : List Mono) (u v : R) :
    evalM L (u ^ 2) (v ^ 2) = evalM (msq L) u v := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    simp only [msq, List.map_cons] at ih ⊢
    rw [evalM_cons, evalM_cons, ih, ← pow_mul, ← pow_mul]

-- Substitution `v ↦ -v`.
private def mnegV (L : List Mono) : List Mono := L.map fun m => ((-1) ^ m.2.2 * m.1, m.2.1, m.2.2)

private theorem evalM_mnegV {R : Type*} [CommRing R] (L : List Mono) (u v : R) :
    evalM L u (-v) = evalM (mnegV L) u v := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    simp only [mnegV, List.map_cons] at ih ⊢
    rw [evalM_cons, evalM_cons, ih, neg_pow]
    push_cast; ring

-- Substitution `(u, v) ↦ (-u, -v)`.
private def mneg (L : List Mono) : List Mono :=
  L.map fun m => ((-1) ^ (m.2.1 + m.2.2) * m.1, m.2.1, m.2.2)

private theorem evalM_mneg {R : Type*} [CommRing R] (L : List Mono) (u v : R) :
    evalM L (-u) (-v) = evalM (mneg L) u v := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    simp only [mneg, List.map_cons] at ih ⊢
    rw [evalM_cons, evalM_cons, ih, neg_pow, neg_pow v]
    push_cast; ring

-- The swap `(u, v) ↦ (v, u)`.
private def mswap (L : List Mono) : List Mono := L.map fun m => (m.1, m.2.2, m.2.1)

private theorem evalM_mswap {R : Type*} [CommRing R] (L : List Mono) (u v : R) :
    evalM L v u = evalM (mswap L) u v := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    simp only [mswap, List.map_cons] at ih ⊢
    rw [evalM_cons, evalM_cons, ih]
    ring

-- Formal partials are complex derivatives.
private theorem hasDerivAt_evalM_fst (L : List Mono) (u v : ℂ) :
    HasDerivAt (fun x => evalM L x v) (evalM (dU L) u v) u := by
  induction L with
  | nil => simpa [evalM, dU] using hasDerivAt_const u (0 : ℂ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun x => (c : ℂ) * x ^ i * v ^ j)
        ((c : ℂ) * (i * u ^ (i - 1)) * v ^ j) u :=
      ((hasDerivAt_pow i u).const_mul (c : ℂ)).mul_const _
    have hf : (fun x => evalM ((c, i, j) :: L) x v) =
        (fun x => (c : ℂ) * x ^ i * v ^ j) + fun x => evalM L x v := by
      funext x; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hU : dU ((c, i, j) :: L) = (c * i, i - 1, j) :: dU L := rfl
    rw [hU, evalM_cons]
    push_cast; ring

private theorem hasDerivAt_evalM_snd (L : List Mono) (u v : ℂ) :
    HasDerivAt (fun y => evalM L u y) (evalM (dV L) u v) v := by
  induction L with
  | nil => simpa [evalM, dV] using hasDerivAt_const v (0 : ℂ)
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    have h1 : HasDerivAt (fun y => (c : ℂ) * u ^ i * y ^ j)
        ((c : ℂ) * u ^ i * (j * v ^ (j - 1))) v :=
      (hasDerivAt_pow j v).const_mul _
    have hf : (fun y => evalM ((c, i, j) :: L) u y) =
        (fun y => (c : ℂ) * u ^ i * y ^ j) + fun y => evalM L u y := by
      funext y; simp [evalM_cons]
    rw [hf]
    convert h1.add ih using 1
    have hV : dV ((c, i, j) :: L) = (c * j, i, j - 1) :: dV L := rfl
    rw [hV, evalM_cons]
    push_cast; ring

/-! ### Main statements -/

/-- **The rows of `P` are canonical**: each monomial $u^i v^j$ occurs at most once. -/
theorem Prows_canonical : PolyCert.RowsCanonical Prows := by
  decide +kernel

/-- **Guillera's squaring.** $P(U^2, V^2) = \Phi_{41}(U, V)\,\Phi_{41}(U, -V)$. -/
theorem P41_sq {R : Type*} [CommRing R] (U V : R) :
    P41 (U ^ 2) (V ^ 2) = phi41 U V * phi41 U (-V) := by
  rw [phi41_eq, phi41_eq, evalM_mnegV, P41, evalM_msq]
  exact kron_mul (msq Pmonos) phiMonos (mnegV phiMonos) (10 ^ 19) 85 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) U V

/-- **Symmetry of `P`.** $P(u, v) = P(v, u)$. -/
theorem P41_symm {R : Type*} [CommRing R] (u v : R) : P41 u v = P41 v u := by
  rw [P41, P41, evalM_mswap Pmonos u v]
  exact kron_eq Pmonos (mswap Pmonos) (10 ^ 19) 43 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) u v

/-- **`P` is even.** $P(-u, -v) = P(u, v)$. -/
theorem P41_neg {R : Type*} [CommRing R] (u v : R) : P41 (-u) (-v) = P41 u v := by
  rw [P41, P41, evalM_mneg]
  exact kron_eq (mneg Pmonos) Pmonos (10 ^ 19) 43 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) u v

/-- **The partial derivative of `P` in $u$.** `P41u` is the complex partial derivative
$\partial P/\partial u$. -/
theorem hasDerivAt_P41_fst (u v : ℂ) : HasDerivAt (fun x => P41 x v) (P41u u v) u :=
  hasDerivAt_evalM_fst Pmonos u v

/-- **The partial derivative of `P` in $v$.** `P41v` is the complex partial derivative
$\partial P/\partial v$. -/
theorem hasDerivAt_P41_snd (u v : ℂ) : HasDerivAt (fun y => P41 u y) (P41v u v) v :=
  hasDerivAt_evalM_snd Pmonos u v

end MathlibExt.Analysis.Ramanujan.Chudnovsky
