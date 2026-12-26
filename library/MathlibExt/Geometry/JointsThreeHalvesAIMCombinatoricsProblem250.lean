/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop

/-
# N lines in R³ have at most O(N^{3/2}) joints (AIM additive combinatorics, Problem 3.13)

AIM workshop Recent trends in additive combinatorics, Problem 3.13 (T. Tao): take `n` lines in `ℝ³`.
Define a joint to be a point with three lines passing through it that are not coplanar. How many
joints can there be? Remark: it is known that there are at least `n^{3/2}`, and a trivial upper
bound is `n²`.

## Proof

The upper bound is the polynomial-method argument of Guth and Katz in the form given by Kaplan,
Sharir and Shustin and by Quilodrán.

* `exists_vanishing`: fewer than `(d + 1)³` points lie on a nonzero polynomial of total degree at
  most `3 d` (a dimension count on the polynomials with exponents at most `d` in each variable).
* `exists_line_few_joints`: take a nonzero polynomial `P` of least total degree that vanishes on all
  joints. Some partial derivative of `P` is nonzero and has smaller degree, so it does not vanish at
  some joint `x`; hence `∇P (x) ≠ 0`. The three lines through `x` have directions spanning `ℝ³`, so
  `∇P (x)` is nonzero on one of them, say on the direction `w` of the line `l`. Restricting `P` to
  `l` gives a polynomial in one variable with derivative `∇P (x) · w ≠ 0` at `x`, hence nonzero, and
  of degree at most `3 d`. Every joint on `l` is a root, so `l` carries at most `3 d` joints.
* `joints_card_le`: delete that line. Joints of the smaller family that lie off the line stay
  joints, so by induction on the subfamily, `|J| ≤ 3 d · N` for `d` with `|J| < (d + 1)³`.
* `joints_upper`: with `d ^ 3 ≤ |J|` this gives `|J|² ≤ 27 N³`, so `|J| ≤ 6 N^{3/2}`.

The lower bound is the grid of `3 k²` coordinate lines through `{0, …, k - 1}³` (`Grid`).
-/

@[expose] public section

namespace MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250Wanted

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

/-!
Source: AIM workshop Recent trends in additive combinatorics (2004), problem list collected by E.
Croot and V. F. Lev, https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem 3.13 (T. Tao) and
its remark. UnsolvedMath record UM-20001125 (`AIM-COMBINATORICS-0250`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

Lines are affine subspaces of `ℝ³` with direction of dimension `1`, and the family is a finite set
of distinct lines. A joint is a point on three lines of the family whose directions span `ℝ³` (three
concurrent lines are non-coplanar exactly then). The joints of finitely many lines form a finite set
(each is the intersection point of two non-parallel lines), so `Set.ncard` counts them. The answer
'order `N^{3/2}`' is stated as the Guth-Katz upper bound together with the grid construction quoted
in the remark and by Guth and Katz (`3k²` axis-parallel lines, `k³` joints).
-/

/-- `x` is a joint of the family `L` of lines (`IsLine` and `E3 = ℝ³` come from the shared module
`LinesInEuclideanThreeSpaceShared`): three lines of `L` pass through `x` and their directions span
`ℝ³` (the lines are not coplanar). -/
def IsJoint (L : Finset (AffineSubspace ℝ E3)) (x : E3) : Prop :=
  ∃ l₁ ∈ L, ∃ l₂ ∈ L, ∃ l₃ ∈ L, x ∈ l₁ ∧ x ∈ l₂ ∧ x ∈ l₃ ∧
    l₁.direction ⊔ l₂.direction ⊔ l₃.direction = ⊤

/-- Tao's joints question (AIM, Recent trends in additive combinatorics, Problem 3.13) answered:
`N` lines in `ℝ³` determine `O(N^{3/2})` joints, and the order `N^{3/2}` is attained (the
`3k²` axis-parallel lines through the points of `{1, …, k}³` have `k³` joints). -/
def jointsOrderThreeHalves : Prop :=
  (∃ C : ℝ, ∀ L : Finset (AffineSubspace ℝ E3), (∀ l ∈ L, IsLine l) →
      ({x | IsJoint L x} : Set E3).ncard ≤ C * (L.card : ℝ) ^ ((3 : ℝ) / 2)) ∧
  ∀ k : ℕ, ∃ L : Finset (AffineSubspace ℝ E3), (∀ l ∈ L, IsLine l) ∧ L.card = 3 * k ^ 2 ∧
    k ^ 3 ≤ ({x | IsJoint L x} : Set E3).ncard

/-- Evaluate a trivariate polynomial at a point of `ℝ³`. -/
noncomputable def ev (x : E3) (P : MvPolynomial (Fin 3) ℝ) : ℝ :=
  MvPolynomial.eval (fun i => x i) P

section Vanish
open MvPolynomial
theorem exists_vanishing (S : Finset E3) (d : ℕ) (h : S.card < (d + 1) ^ 3) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 * d ∧ ∀ x ∈ S, ev x P = 0 := by
  classical
  let e : (Fin 3 → Fin (d + 1)) → Fin 3 →₀ ℕ :=
    fun m => Finsupp.equivFunOnFinite.symm (fun i => (m i : ℕ))
  have he : Function.Injective e := by
    intro a b hab
    funext i
    have := congrArg (fun f => f i) hab
    simpa [e, Fin.ext_iff] using this
  let T : ((Fin 3 → Fin (d + 1)) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun c x => ∑ m, c m * ∏ i, (x.1 i) ^ (m i : ℕ)
      map_add' := by intro a b; funext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r a; funext x; simp [Finset.mul_sum, mul_assoc] }
  have hlt : Module.finrank ℝ (S → ℝ) < Module.finrank ℝ ((Fin 3 → Fin (d + 1)) → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    exact h
  obtain ⟨c, hc, hc0⟩ :=
    (Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hlt))
  refine ⟨∑ m, monomial (e m) (c m), ?_, ?_, ?_⟩
  · intro hP
    apply hc0
    funext m
    have := congrArg (fun P : MvPolynomial (Fin 3) ℝ => P.coeff (e m)) hP
    simp only [coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [Finset.sum_eq_single m] at this
    · simpa using this
    · intro b _ hb
      simp [he.eq_iff, Ne.symm hb]
    · simp
  · refine totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    calc ∑ i, (e m) i = ∑ i, (m i : ℕ) := by simp [e]
      _ ≤ ∑ _i : Fin 3, d := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (m i).2
      _ = 3 * d := by simp
  · intro x hx
    have := congrFun (LinearMap.mem_ker.mp hc) ⟨x, hx⟩
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    simp only [ev, map_sum, eval_monomial]
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp [e]

end Vanish

section Core1
open MvPolynomial
/-- degree drops under a nonzero partial derivative -/
theorem totalDegree_pderiv_lt {P : MvPolynomial (Fin 3) ℝ} (i : Fin 3) (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i P).support, (m.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro m hm
    have hc : (pderiv i P).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    have hP : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hc
    have := le_totalDegree (mem_support_iff.mpr hP)
    have e : ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (by simp) (by intros; rfl)]
      simp
    omega
  obtain ⟨m, hm⟩ : (pderiv i P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    exact h (MvPolynomial.support_eq_empty.mp h0)
  have h1 := key m hm
  have h2 : (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    refine Finset.sup_le ?_
    intro m' hm'
    have := key m' hm'
    change (m'.sum fun _ e => e) ≤ P.totalDegree - 1
    omega
  have h3 := key m hm
  omega

/-- if every partial derivative vanishes, the polynomial is constant -/
theorem eq_C_of_pderiv_eq_zero {P : MvPolynomial (Fin 3) ℝ} (h : ∀ i, pderiv i P = 0) :
    P.totalDegree = 0 := by
  classical
  by_contra hne
  have hne' : 0 < P.totalDegree := Nat.pos_of_ne_zero hne
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup P.support
    (by
      rw [Finset.nonempty_iff_ne_empty]; intro h0
      rw [MvPolynomial.support_eq_empty.mp h0] at hne'
      simp at hne') (fun s => s.sum fun _ e => e)
  have hdeg : (m.sum fun _ e => e) = P.totalDegree := hmeq.symm
  have hm0 : m ≠ 0 := by
    rintro rfl; simp at hdeg; omega
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hall; push Not at hall; apply hm0; ext j; simpa using hall j
  have hi' : 0 < m i := Nat.pos_of_ne_zero hi
  -- m = m' + single i 1
  set m' : Fin 3 →₀ ℕ := m - Finsupp.single i 1 with hm'
  have hmm : m = m' + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hm']; omega
    · simp [hm', Ne.symm hj]
  have := congrArg (fun Q => Q.coeff m') (h i)
  have h0 : (0 : MvPolynomial (Fin 3) ℝ).coeff m' = 0 := rfl
  simp only [coeff_pderiv, h0] at this
  rw [← hmm] at this
  have hcm : P.coeff m ≠ 0 := mem_support_iff.mp hm
  have hpos : ((m' i : ℝ) + 1) ≠ 0 := by positivity
  exact hcm ((mul_eq_zero.mp this).resolve_right hpos)

/-- restriction of a trivariate polynomial to the line `t ↦ a + t v` -/
noncomputable def lineRestrict (P : MvPolynomial (Fin 3) ℝ) (a v : Fin 3 → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P

theorem eval_lineRestrict (P : MvPolynomial (Fin 3) ℝ) (a v : Fin 3 → ℝ) (t : ℝ) :
    (lineRestrict P a v).eval t = MvPolynomial.eval (fun i => a i + t * v i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [lineRestrict]
  | add p q hp hq => simp_all [lineRestrict]
  | mul_X p j hp =>
    have e1 : lineRestrict (p * X j) a v =
        lineRestrict p a v * (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X) := by
      simp [lineRestrict]
    rw [e1, Polynomial.eval_mul, hp]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      map_mul, MvPolynomial.eval_X]
    ring

theorem natDegree_lineRestrict_le (P : MvPolynomial (Fin 3) ℝ) (a v : Fin 3 → ℝ) :
    (lineRestrict P a v).natDegree ≤ P.totalDegree := by
  classical
  unfold lineRestrict
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [aeval_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hlin : ∀ i, (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    intro i; rw [add_comm]; exact Polynomial.natDegree_linear_le
  have hprod : (m.prod fun i k =>
      (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) ^ k).natDegree
      ≤ m.sum fun _ k => k := by
    unfold Finsupp.prod Finsupp.sum
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hlin i)).trans_eq (mul_one _))
  exact hprod.trans (le_totalDegree hm)

theorem deriv_lineRestrict (P : MvPolynomial (Fin 3) ℝ) (a v : Fin 3 → ℝ) :
    (Polynomial.derivative (lineRestrict P a v)).eval 0 =
      ∑ i, v i * MvPolynomial.eval a (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [lineRestrict]
  | add p q hp hq => simp_all [lineRestrict, Finset.sum_add_distrib, mul_add]
  | mul_X p j hp =>
    have e1 : lineRestrict (p * X j) a v =
        lineRestrict p a v * (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X) := by
      simp [lineRestrict]
    have e0 : (lineRestrict p a v).eval 0 = MvPolynomial.eval a p := by
      rw [eval_lineRestrict]; simp
    have hD : Polynomial.derivative (Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X) =
        Polynomial.C (v j) := by simp
    have e2 : ∀ i, MvPolynomial.eval a (pderiv i (p * X j)) =
        MvPolynomial.eval a (pderiv i p) * a j +
          MvPolynomial.eval a p * (if i = j then 1 else 0) := by
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [Derivation.leibniz, pderiv_X]; ring
      · simp [Derivation.leibniz, pderiv_X, hij, hij.symm]
        ring
    have h1 : ∑ i, v i * (MvPolynomial.eval a (pderiv i p) * a j) =
        (∑ i, v i * MvPolynomial.eval a (pderiv i p)) * a j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have h2 : ∑ i, v i * (MvPolynomial.eval a p * (if i = j then 1 else 0)) =
        MvPolynomial.eval a p * v j := by
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro b _ hb; simp [hb]
      · simp
    rw [e1, Polynomial.derivative_mul, hD, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, e0]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero]
    simp only [e2, mul_add, Finset.sum_add_distrib]
    rw [h1, h2]

end Core1

section Core2
open MvPolynomial
theorem isJoint_mono {L L' : Finset (AffineSubspace ℝ E3)} (h : L' ⊆ L) {x : E3}
    (hx : IsJoint L' x) : IsJoint L x := by
  obtain ⟨l₁, h1, l₂, h2, l₃, h3, a, b, c, e⟩ := hx
  exact ⟨l₁, h h1, l₂, h h2, l₃, h h3, a, b, c, e⟩

theorem isJoint_erase [DecidableEq (AffineSubspace ℝ E3)]
    {L : Finset (AffineSubspace ℝ E3)} {l : AffineSubspace ℝ E3} {x : E3}
    (hx : IsJoint L x) (hxl : x ∉ l) : IsJoint (L.erase l) x := by
  classical
  obtain ⟨l₁, h1, l₂, h2, l₃, h3, a, b, c, e⟩ := hx
  have n1 : l₁ ≠ l := fun h => hxl (h ▸ a)
  have n2 : l₂ ≠ l := fun h => hxl (h ▸ b)
  have n3 : l₃ ≠ l := fun h => hxl (h ▸ c)
  exact ⟨l₁, Finset.mem_erase.mpr ⟨n1, h1⟩, l₂, Finset.mem_erase.mpr ⟨n2, h2⟩,
    l₃, Finset.mem_erase.mpr ⟨n3, h3⟩, a, b, c, e⟩

theorem not_isJoint_empty (x : E3) : ¬ IsJoint (∅ : Finset (AffineSubspace ℝ E3)) x := by
  rintro ⟨l, h, _⟩; simp at h

/-- The key step. If the nonempty set `Jf` of all joints of the finite family `L` has fewer than
`(d + 1) ^ 3` elements, then some line of `L` contains at most `3 * d` of them. (With `d = 0` the
hypothesis `Jf.card < 1` contradicts `Jf.Nonempty`, so `d` is at least `1` here.) -/
theorem exists_line_few_joints (L : Finset (AffineSubspace ℝ E3)) (hL : ∀ l ∈ L, IsLine l)
    (Jf : Finset E3) [∀ l : AffineSubspace ℝ E3, DecidablePred (· ∈ l)]
    (hJ : ∀ x, x ∈ Jf ↔ IsJoint L x) (hne : Jf.Nonempty) (d : ℕ)
    (hd : Jf.card < (d + 1) ^ 3) :
    ∃ l ∈ L, (Jf.filter (· ∈ l)).card ≤ 3 * d := by
  classical
  have hS : ∃ n, ∃ P : MvPolynomial (Fin 3) ℝ,
      P ≠ 0 ∧ (∀ x ∈ Jf, ev x P = 0) ∧ P.totalDegree = n := by
    obtain ⟨P, h0, _, hv⟩ := exists_vanishing Jf d hd
    exact ⟨_, P, h0, hv, rfl⟩
  obtain ⟨P, hP0, hPv, hPdeg⟩ := Nat.find_spec hS
  have hmin : ∀ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 → (∀ x ∈ Jf, ev x Q = 0) →
      Nat.find hS ≤ Q.totalDegree := fun Q h0 hv => Nat.find_min' hS ⟨Q, h0, hv, rfl⟩
  have hdeg3 : P.totalDegree ≤ 3 * d := by
    obtain ⟨Q, h0, hdeg, hv⟩ := exists_vanishing Jf d hd
    have := hmin Q h0 hv
    omega
  obtain ⟨i, hi⟩ : ∃ i, pderiv i P ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := eq_C_of_pderiv_eq_zero hall
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    obtain ⟨x, hx⟩ := hne
    have h1 := hPv x hx
    rw [ev, h0] at h1
    simp only [eval_C] at h1
    apply hP0
    rw [h0, h1]; simp
  have hlt := totalDegree_pderiv_lt i hi
  obtain ⟨x, hxJ, hx⟩ : ∃ x ∈ Jf, ev x (pderiv i P) ≠ 0 := by
    by_contra hall
    push Not at hall
    have := hmin (pderiv i P) hi hall
    omega
  obtain ⟨l₁, h1, l₂, h2, l₃, h3, a1, a2, a3, hsup⟩ := (hJ x).mp hxJ
  -- gradient functional
  set g : Fin 3 → ℝ := fun j => ev x (pderiv j P) with hg
  let D : E3 →ₗ[ℝ] ℝ := ∑ j : Fin 3, (g j) • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).toLinearMap
  have hD : ∀ w : E3, D w = ∑ j, g j * w j := by
    intro w; simp [D, LinearMap.sum_apply]
  have hex : ∃ l ∈ L, x ∈ l ∧ ∃ w ∈ l.direction, D w ≠ 0 := by
    by_contra hall
    push Not at hall
    have k1 : ∀ w ∈ l₁.direction, D w = 0 := fun w hw => by
      exact hall l₁ h1 a1 w hw
    have k2 : ∀ w ∈ l₂.direction, D w = 0 := fun w hw => by
      exact hall l₂ h2 a2 w hw
    have k3 : ∀ w ∈ l₃.direction, D w = 0 := fun w hw => by
      exact hall l₃ h3 a3 w hw
    have hle : l₁.direction ⊔ l₂.direction ⊔ l₃.direction ≤ LinearMap.ker D :=
      sup_le (sup_le (fun w hw => LinearMap.mem_ker.mpr (k1 w hw))
        (fun w hw => LinearMap.mem_ker.mpr (k2 w hw))) (fun w hw => LinearMap.mem_ker.mpr (k3 w hw))
    rw [hsup] at hle
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker D := hle Submodule.mem_top
    rw [LinearMap.mem_ker, hD] at hmem
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hmem
    exact hx hmem
  obtain ⟨l, hl, hxl, w, hw, hDw⟩ := hex
  refine ⟨l, hl, ?_⟩
  have hw0 : w ≠ 0 := by rintro rfl; simp at hDw
  set Q := lineRestrict P (fun j => x j) (fun j => w j) with hQ
  have hQd : (Polynomial.derivative Q).eval 0 = D w := by
    rw [hQ, deriv_lineRestrict, hD]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hg, ev]; ring
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0] at hQd
    simp at hQd
    exact hDw hQd.symm
  have hsub : Jf.filter (· ∈ l) ⊆ Q.roots.toFinset.image (fun t : ℝ => x + t • w) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyJ, hyl⟩ := hy
    have hyx : y -ᵥ x ∈ l.direction := AffineSubspace.vsub_mem_direction hyl hxl
    have hfr := hL l hl
    have hone := (finrank_eq_one_iff_of_ne_zero' (⟨w, hw⟩ : l.direction)
      (by intro h; apply hw0; exact congrArg Subtype.val h)).mp hfr ⟨y -ᵥ x, hyx⟩
    obtain ⟨c, hc⟩ := hone
    have hc' : c • w = y - x := by
      have := congrArg Subtype.val hc
      simpa using this
    rw [Finset.mem_image]
    refine ⟨c, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot, hQ,
        eval_lineRestrict]
      have := hPv y hyJ
      rw [ev] at this
      have hfun : (fun i => x i + c * w i) = fun i => y i := by
        funext j
        have := congrArg (fun z : E3 => z j) hc'
        simp at this
        linarith
      rw [hfun]; exact this
    · rw [hc']; abel
  calc (Jf.filter (· ∈ l)).card
      ≤ (Q.roots.toFinset.image (fun t : ℝ => x + t • w)).card := Finset.card_le_card hsub
    _ ≤ Q.roots.toFinset.card := Finset.card_image_le
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ P.totalDegree := natDegree_lineRestrict_le P _ _
    _ ≤ 3 * d := hdeg3

/-- Let `L` be a finite family of lines in `ℝ³` whose joints are finitely many and fewer than
`(d + 1)³`. Then every subfamily `L' ⊆ L` of `n` lines has at most `3 d n` joints. -/
theorem joints_card_le (L : Finset (AffineSubspace ℝ E3)) (hL : ∀ l ∈ L, IsLine l) (d : ℕ)
    (hfin : ({x | IsJoint L x} : Set E3).Finite)
    (hd : ({x | IsJoint L x} : Set E3).ncard < (d + 1) ^ 3) :
    ∀ n : ℕ, ∀ L' ⊆ L, L'.card = n → ({x | IsJoint L' x} : Set E3).ncard ≤ 3 * d * n := by
  classical
  intro n
  induction n with
  | zero =>
    intro L' _ h0
    rw [Finset.card_eq_zero] at h0
    subst h0
    have : ({x | IsJoint (∅ : Finset (AffineSubspace ℝ E3)) x} : Set E3) = ∅ := by
      ext x; simp [not_isJoint_empty]
    simp [this]
  | succ n ih =>
    intro L' hsub hcard
    have hfin' : ({x | IsJoint L' x} : Set E3).Finite :=
      hfin.subset (fun x hx => isJoint_mono hsub hx)
    have hle : ({x | IsJoint L' x} : Set E3).ncard ≤ ({x | IsJoint L x} : Set E3).ncard :=
      Set.ncard_le_ncard (fun x hx => isJoint_mono hsub hx) hfin
    by_cases hemp : ({x | IsJoint L' x} : Set E3) = ∅
    · simp [hemp]
    · have hne : (hfin'.toFinset).Nonempty := by
        rw [hfin'.toFinset_nonempty]; exact Set.nonempty_iff_ne_empty.mpr hemp
      have hcd : hfin'.toFinset.card < (d + 1) ^ 3 := by
        rw [← Set.ncard_eq_toFinset_card _ hfin']; omega
      obtain ⟨l, hl, hfew⟩ := exists_line_few_joints L' (fun l hl => hL l (hsub hl)) hfin'.toFinset
        (fun x => by simp) hne d hcd
      have hsub2 : L'.erase l ⊆ L := fun a ha => hsub (Finset.mem_of_mem_erase ha)
      have hc2 : (L'.erase l).card = n := by
        rw [Finset.card_erase_of_mem hl, hcard]; rfl
      have ih' := ih (L'.erase l) hsub2 hc2
      have hfin2 : ({x | IsJoint (L'.erase l) x} : Set E3).Finite :=
        hfin.subset (fun x hx => isJoint_mono hsub2 hx)
      have hcov : ({x | IsJoint L' x} : Set E3) ⊆
          {x | IsJoint (L'.erase l) x} ∪
            ((hfin'.toFinset.filter (· ∈ l) : Finset E3) : Set E3) := by
        intro x hx
        by_cases hxl : x ∈ l
        · right
          have hx' : IsJoint L' x := hx
          simp [hx', hxl]
        · left; exact isJoint_erase hx hxl
      calc ({x | IsJoint L' x} : Set E3).ncard
          ≤ ({x | IsJoint (L'.erase l) x} ∪
              ((hfin'.toFinset.filter (· ∈ l) : Finset E3) : Set E3)).ncard :=
            Set.ncard_le_ncard hcov (hfin2.union (Finset.finite_toSet _))
        _ ≤ ({x | IsJoint (L'.erase l) x} : Set E3).ncard +
              ((hfin'.toFinset.filter (· ∈ l) : Finset E3) : Set E3).ncard := Set.ncard_union_le _ _
        _ ≤ 3 * d * n + 3 * d := by
            rw [Set.ncard_coe_finset]; exact Nat.add_le_add ih' hfew
        _ = 3 * d * (n + 1) := by ring

/-- A line is determined by two distinct points on it. -/
theorem eq_line_of_mem {m : AffineSubspace ℝ E3} (hm : IsLine m) {x y : E3} (hxy : x ≠ y)
    (hx : x ∈ m) (hy : y ∈ m) : m = line[ℝ, x, y] := by
  have hle : line[ℝ, x, y] ≤ m := affineSpan_pair_le_of_mem_of_mem hx hy
  have hv : x -ᵥ y ≠ 0 := by simpa [sub_eq_zero] using hxy
  have hdir : (line[ℝ, x, y]).direction = m.direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton hv]
    exact hm.symm
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨x, left_mem_affineSpan_pair ℝ x y⟩ hle).symm

/-- Two distinct lines meet in at most one point. -/
theorem line_inter_subsingleton {l l' : AffineSubspace ℝ E3} (hl : IsLine l) (hl' : IsLine l')
    (hne : l ≠ l') : ((l : Set E3) ∩ (l' : Set E3)).Subsingleton := by
  rintro x ⟨hxl, hxl'⟩ y ⟨hyl, hyl'⟩
  by_contra hxy
  exact hne ((eq_line_of_mem hl hxy hxl hyl).trans (eq_line_of_mem hl' hxy hxl' hyl').symm)

/-- The joints of a finite family of lines form a finite set: each joint is the intersection
point of two distinct lines of the family, and two distinct lines meet in at most one point. -/
theorem joints_finite (L : Finset (AffineSubspace ℝ E3)) (hL : ∀ l ∈ L, IsLine l) :
    {x | IsJoint L x}.Finite := by
  classical
  have hsub : {x | IsJoint L x} ⊆
      ⋃ p ∈ (L ×ˢ L).filter (fun p => p.1 ≠ p.2), ((p.1 : Set E3) ∩ (p.2 : Set E3)) := by
    rintro x ⟨l₁, h1, l₂, h2, l₃, h3, a, b, c, e⟩
    have pair : ∀ {m m' : AffineSubspace ℝ E3}, m ∈ L → m' ∈ L → m ≠ m' → x ∈ m → x ∈ m' →
        x ∈ ⋃ p ∈ (L ×ˢ L).filter (fun p => p.1 ≠ p.2), ((p.1 : Set E3) ∩ (p.2 : Set E3)) := by
      intro m m' hm hm' hne hxm hxm'
      simp only [Set.mem_iUnion]
      exact ⟨(m, m'), by simp [hm, hm', hne], hxm, hxm'⟩
    by_cases h12 : l₁ = l₂
    · by_cases h23 : l₂ = l₃
      · subst h12; subst h23
        simp only [sup_idem] at e
        have := hL _ h1
        unfold IsLine at this
        rw [e, finrank_top, finrank_euclideanSpace_fin] at this
        omega
      · exact pair h2 h3 h23 b c
    · exact pair h1 h2 h12 a b
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_) hsub
  have hp' := Finset.mem_filter.mp hp
  have hpp := Finset.mem_product.mp hp'.1
  exact (line_inter_subsingleton (hL _ hpp.1) (hL _ hpp.2) hp'.2).finite

theorem joints_upper :
    ∃ C : ℝ, ∀ L : Finset (AffineSubspace ℝ E3), (∀ l ∈ L, IsLine l) →
      ({x | IsJoint L x} : Set E3).ncard ≤ C * (L.card : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  refine ⟨6, fun L hL => ?_⟩
  have hfin := joints_finite L hL
  set N := ({x | IsJoint L x} : Set E3).ncard with hN
  have hex : ∃ d : ℕ, N < (d + 1) ^ 3 := ⟨N, by
    have : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega⟩
  have hd : N < (Nat.find hex + 1) ^ 3 := Nat.find_spec hex
  have hd3 : (Nat.find hex) ^ 3 ≤ N := by
    by_cases h0 : Nat.find hex = 0
    · simp [h0]
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rwa [e] at this
  set d := Nat.find hex
  set m := L.card
  have hb := joints_card_le L hL d hfin hd m L subset_rfl rfl
  have hsq : N ^ 2 ≤ 27 * m ^ 3 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have h1 : N ^ 3 ≤ 27 * m ^ 3 * N := by
        calc N ^ 3 ≤ (3 * d * m) ^ 3 := Nat.pow_le_pow_left hb 3
          _ = 27 * m ^ 3 * d ^ 3 := by ring
          _ ≤ 27 * m ^ 3 * N := Nat.mul_le_mul_left _ hd3
      have h2 : N ^ 2 * N ≤ 27 * m ^ 3 * N := by simpa [pow_succ] using h1
      exact Nat.le_of_mul_le_mul_right h2 h
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsqR : (N : ℝ) ^ 2 ≤ 27 * (m : ℝ) ^ 3 := by exact_mod_cast hsq
  have hpow : ((m : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (m : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    norm_num
  have hnn : (0 : ℝ) ≤ 6 * (m : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hcmp : (N : ℝ) ^ 2 ≤ (6 * (m : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, hpow]; nlinarith [pow_nonneg hm0 3]
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg N) hnn two_ne_zero).mp hcmp

end Core2

section GridSec
namespace Grid

/-- unit vector -/
noncomputable def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- base point of the coordinate line in direction `i` with the other two coordinates `a b`. -/
def pt : Fin 3 → ℕ → ℕ → (Fin 3 → ℝ)
  | 0, a, b => ![0, a, b]
  | 1, a, b => ![a, 0, b]
  | 2, a, b => ![a, b, 0]

noncomputable def lineOf (i : Fin 3) (a b : ℕ) : AffineSubspace ℝ E3 :=
  AffineSubspace.mk' (WithLp.toLp 2 (pt i a b)) (Submodule.span ℝ {e i})

theorem e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply]

theorem e_ne_zero (i : Fin 3) : e i ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v i) h
  simp [e_apply] at this

theorem direction_lineOf (i : Fin 3) (a b : ℕ) :
    (lineOf i a b).direction = Submodule.span ℝ {e i} := by
  simp [lineOf]

theorem isLine_lineOf (i : Fin 3) (a b : ℕ) : IsLine (lineOf i a b) := by
  unfold IsLine
  rw [direction_lineOf]
  exact finrank_span_singleton (e_ne_zero i)

theorem mem_lineOf (i : Fin 3) (a b : ℕ) (x : E3) :
    x ∈ lineOf i a b ↔ ∀ j, j ≠ i → x j = pt i a b j := by
  unfold lineOf
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩ j hj
    have := congrArg (fun v : E3 => v j) ht
    simp [e_apply, hj] at this
    linarith
  · intro h
    refine ⟨x i - pt i a b i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp [e_apply]
    · simp [e_apply, hj, h j hj]

theorem pt_cases (i j : Fin 3) (a b : ℕ) (h : j ≠ i) :
    ∃ n : ℕ, (n = 0 ∨ n = a ∨ n = b) ∧ pt i a b j = n := by
  fin_cases i <;> fin_cases j <;> simp at h <;> simp [pt]

theorem lineOf_injective {i i' : Fin 3} {a b a' b' : ℕ}
    (h : lineOf i a b = lineOf i' a' b') : i = i' ∧ a = a' ∧ b = b' := by
  have hd := congrArg AffineSubspace.direction h
  rw [direction_lineOf, direction_lineOf] at hd
  have hii : i = i' := by
    by_contra hne
    have hmem : e i ∈ Submodule.span ℝ {e i'} := by
      rw [← hd]; exact Submodule.subset_span rfl
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have := congrArg (fun v : E3 => v i) ht
    simp [e_apply, hne] at this
  subst hii
  have hp : (WithLp.toLp 2 (pt i a b) : E3) ∈ lineOf i a' b' := by
    rw [← h]
    exact AffineSubspace.self_mem_mk' _ _
  rw [mem_lineOf] at hp
  refine ⟨rfl, ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ne_eq, pt] at hp ⊢
    have h1 := hp 1 (by decide)
    have h2 := hp 2 (by decide)
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_inj,
      Matrix.cons_val] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · simp only [Fin.mk_one, Fin.isValue, ne_eq, pt] at hp ⊢
    have h1 := hp 0 (by decide)
    have h2 := hp 2 (by decide)
    simp only [Fin.isValue, Matrix.cons_val_zero, Nat.cast_inj, Matrix.cons_val] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · simp only [Fin.reduceFinMk, ne_eq, Fin.isValue, pt] at hp ⊢
    have h1 := hp 0 (by decide)
    have h2 := hp 1 (by decide)
    simp only [Fin.isValue, Matrix.cons_val_zero, Nat.cast_inj, Matrix.cons_val_one] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem sup_top :
    Submodule.span ℝ {e 0} ⊔ Submodule.span ℝ {e 1} ⊔ Submodule.span ℝ {e 2} =
      (⊤ : Submodule ℝ E3) := by
  rw [eq_top_iff]
  intro v _
  have hv : v = (v 0) • e 0 + (v 1) • e 1 + (v 2) • e 2 := by
    ext j
    fin_cases j <;> simp [e_apply]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-- If the three directions span everything, for every coordinate `j` one of the indices differs
from `j`. -/
theorem exists_ne (i₁ i₂ i₃ : Fin 3)
    (h : Submodule.span ℝ {e i₁} ⊔ Submodule.span ℝ {e i₂} ⊔ Submodule.span ℝ {e i₃} =
      (⊤ : Submodule ℝ E3))
    (j : Fin 3) : i₁ ≠ j ∨ i₂ ≠ j ∨ i₃ ≠ j := by
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  rw [h1, h2, h3] at h
  simp only [sup_idem] at h
  set j' : Fin 3 := j + 1 with hj'
  have hne : j' ≠ j := by
    fin_cases j <;> simp [hj']
  have hmem : e j' ∈ Submodule.span ℝ {e j} := by
    have : e j' ∈ (⊤ : Submodule ℝ E3) := Submodule.mem_top
    rw [← h] at this
    exact this
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have := congrArg (fun v : E3 => v j') ht
  simp [e_apply, hne] at this

/-- the grid point with integer coordinates `g`. -/
noncomputable def gpt {k : ℕ} (g : Fin 3 → Fin k) : E3 := WithLp.toLp 2 (fun j => ((g j : ℕ) : ℝ))

theorem gpt_injective (k : ℕ) : Function.Injective (gpt (k := k)) := by
  intro g g' h
  funext j
  have := congrArg (fun v : E3 => v j) h
  simp only [gpt, Nat.cast_inj] at this
  exact Fin.ext (by exact_mod_cast this)

noncomputable def Lset (k : ℕ) : Finset (AffineSubspace ℝ E3) :=
  haveI := Classical.decEq (AffineSubspace ℝ E3)
  (Finset.univ : Finset (Fin 3 × Fin k × Fin k)).image
    (fun t => lineOf t.1 (t.2.1 : ℕ) (t.2.2 : ℕ))

theorem card_Lset (k : ℕ) : (Lset k).card = 3 * k ^ 2 := by
  classical
  unfold Lset
  rw [Finset.card_image_of_injective]
  · simp [pow_two]
  · intro t t' h
    obtain ⟨h1, h2, h3⟩ := lineOf_injective h
    ext <;> simp_all [Fin.ext_iff]

theorem gpt_joint (k : ℕ) (g : Fin 3 → Fin k) : IsJoint (Lset k) (gpt g) := by
  classical
  refine ⟨lineOf 0 (g 1) (g 2), ?_, lineOf 1 (g 0) (g 2), ?_, lineOf 2 (g 0) (g 1), ?_, ?_, ?_,
    ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨(0, g 1, g 2), Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.2 ⟨(1, g 0, g 2), Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.2 ⟨(2, g 0, g 1), Finset.mem_univ _, rfl⟩
  · rw [mem_lineOf]; intro j hj; fin_cases j <;> simp_all [gpt, pt]
  · rw [mem_lineOf]; intro j hj; fin_cases j <;> simp_all [gpt, pt]
  · rw [mem_lineOf]; intro j hj; fin_cases j <;> simp_all [gpt, pt]
  · rw [direction_lineOf, direction_lineOf, direction_lineOf]
    exact sup_top

theorem joint_finite (k : ℕ) : {x | IsJoint (Lset k) x}.Finite := by
  classical
  apply Set.Finite.subset (Set.finite_range (gpt (k := k)))
  intro x hx
  obtain ⟨l₁, h₁, l₂, h₂, l₃, h₃, hx₁, hx₂, hx₃, hd⟩ := hx
  obtain ⟨⟨i₁, a₁, b₁⟩, -, rfl⟩ := Finset.mem_image.1 h₁
  obtain ⟨⟨i₂, a₂, b₂⟩, -, rfl⟩ := Finset.mem_image.1 h₂
  obtain ⟨⟨i₃, a₃, b₃⟩, -, rfl⟩ := Finset.mem_image.1 h₃
  simp only [direction_lineOf] at hd
  rw [mem_lineOf] at hx₁ hx₂ hx₃
  -- every coordinate of x is a natural number below k
  have key : ∀ j, ∃ n : Fin k, x j = (n : ℕ) := by
    intro j
    rcases exists_ne i₁ i₂ i₃ hd j with h | h | h
    · obtain ⟨n, hn, hn'⟩ := pt_cases i₁ j a₁ b₁ (Ne.symm h)
      rw [hx₁ j (Ne.symm h), hn']
      rcases hn with rfl | rfl | rfl
      · exact ⟨⟨0, Fin.pos a₁⟩, by simp⟩
      · exact ⟨a₁, rfl⟩
      · exact ⟨b₁, rfl⟩
    · obtain ⟨n, hn, hn'⟩ := pt_cases i₂ j a₂ b₂ (Ne.symm h)
      rw [hx₂ j (Ne.symm h), hn']
      rcases hn with rfl | rfl | rfl
      · exact ⟨⟨0, Fin.pos a₂⟩, by simp⟩
      · exact ⟨a₂, rfl⟩
      · exact ⟨b₂, rfl⟩
    · obtain ⟨n, hn, hn'⟩ := pt_cases i₃ j a₃ b₃ (Ne.symm h)
      rw [hx₃ j (Ne.symm h), hn']
      rcases hn with rfl | rfl | rfl
      · exact ⟨⟨0, Fin.pos a₃⟩, by simp⟩
      · exact ⟨a₃, rfl⟩
      · exact ⟨b₃, rfl⟩
  choose g hg using key
  refine ⟨g, ?_⟩
  ext j
  simp [gpt, hg j]

end Grid

theorem grid_construction (k : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ E3), (∀ l ∈ L, IsLine l) ∧ L.card = 3 * k ^ 2 ∧
      k ^ 3 ≤ ({x | IsJoint L x} : Set E3).ncard := by
  classical
  refine ⟨Grid.Lset k, ?_, Grid.card_Lset k, ?_⟩
  · intro l hl
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hl
    exact Grid.isLine_lineOf _ _ _
  · have hsub : ((Finset.univ : Finset (Fin 3 → Fin k)).image (Grid.gpt (k := k)) : Set E3) ⊆
        {x | IsJoint (Grid.Lset k) x} := by
      intro x hx
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
      exact Grid.gpt_joint k g
    have := Set.ncard_le_ncard hsub (Grid.joint_finite k)
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (Grid.gpt_injective k)] at this
    simpa using this

end GridSec

/--
Resolved: the maximum number of joints of `N` lines in `ℝ³` has order `N^{3/2}`. Guth and Katz
proved the joints conjecture (their Theorem 1.1): `N` lines form at most `O(N^{3/2})` joints. The
matching lower bound is the construction recorded in the remark and in their introduction: the `3k²`
lines in the coordinate directions through the points of `{1, …, k}³` have the `k³` grid points as
joints. Source: AIM workshop Recent trends in additive combinatorics (2004), problem list collected
by E. Croot and V. F. Lev, https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem 3.13 (T.
Tao) and its remark; resolution: L. Guth and N. H. Katz, Algebraic methods in discrete analogs of
the Kakeya problem, Adv. Math. 225 (2010), 2828-2839, arXiv:0812.1043, Theorem 1.1: any set of N
lines in ℝ³ forms at most O(N^{3/2}) joints (points where three lines with linearly independent
directions intersect); the introduction notes that the lines in coordinate directions through a
lattice cube give N lines with about N^{3/2} / (3√3) joints,
https://doi.org/10.1016/j.aim.2010.05.015.
-/
public theorem jointsOrderThreeHalves_holds : jointsOrderThreeHalves :=
  ⟨joints_upper, grid_construction⟩

end MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250Wanted
