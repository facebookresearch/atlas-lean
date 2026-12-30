/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.Ideal.Operations
public import MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientCentralRefuted
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic

/-!
# Dimension subgroups and the exponent question

We refute the dimension-quotient exponent-2 bound at depth 83. The group is generated
by a shift and sequences in a group of nilpotency class three. Finite differences bound its
nilpotency class, while a calculation in the integral group ring places a power of a triple
commutator in the 83rd dimension subgroup. Its square has a nonzero central coordinate.

Source: L. Bartholdi and R. Mikhailov, J. Topology 16, no. 2 (2023), 822-853; problem attributed to
N. D. Gupta and Yu. V. Kuz'min (listed in the Kourovka Notebook as Problem 12.22(b) (not read;
unverified)); UnsolvedMath record UM-00700841 (`KOU-12.22`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22Wanted

/-- **Gupta–Kuz'min exponent question.** The statement that for every group
$G$, every $n \ge 1$ and every element $x$ of the $n$-th dimension subgroup $D_n(G)$, the square
$x^2$ lies in $\gamma_n(G)$, the $n$-th term of the lower central series of $G$, indexed so that
$\gamma_1(G) = G$ and $\gamma_{k+1}(G) = [\gamma_k(G), G]$. Equivalently, the image of $D_n(G)$ in
$G/\gamma_n(G)$ has exponent dividing $2$. -/
def dimensionQuotientExponentTwo : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ), 1 ≤ n → ∀ x : G, MemDimensionSubgroup n x →
    x ^ 2 ∈ (⊤ : Subgroup G).lowerCentralSeries (n - 1)

open scoped commutatorElement

private abbrev R := ZMod (3 ^ 18)

-- Two overlapping chains of matrix entries, with a common central coordinate.
private structure H where
  x : R
  y : R
  z : R
  u : R
  v : R
  w : R
  c : R

private def prod (a b : H) : H :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z, a.u + b.u + a.x * b.y,
    a.v + b.v + a.y * b.z, a.w + b.w + a.z * b.x,
    a.c + b.c + a.u * b.z + a.x * b.v - a.v * b.x - a.y * b.w⟩

private def rev (a : H) : H :=
  ⟨-a.x, -a.y, -a.z, -a.u + a.x * a.y, -a.v + a.y * a.z, -a.w + a.z * a.x,
    -a.c + a.u * a.z + a.x * a.v - a.v * a.x - a.y * a.w⟩

private instance instGroupH : Group H where
  one := ⟨0, 0, 0, 0, 0, 0, 0⟩
  mul := prod
  inv := rev
  mul_assoc a b c := by
    change prod (prod a b) c = prod a (prod b c)
    simp only [prod, H.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  mul_one a := by
    change prod a ⟨0, 0, 0, 0, 0, 0, 0⟩ = a
    simp [prod]
  one_mul a := by
    change prod ⟨0, 0, 0, 0, 0, 0, 0⟩ a = a
    simp [prod]
  inv_mul_cancel a := by
    change prod (rev a) a = ⟨0, 0, 0, 0, 0, 0, 0⟩
    simp only [prod, rev, H.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private structure V where
  x : R
  y : R
  z : R

-- For each direction used below, the parameter on this curve is additive.
-- At parameter 1 the two mixed directions represent the products xz and yz.
private def ray (a : V) (p : R) : H :=
  ⟨2 * p * a.x, 2 * p * a.y, 2 * p * a.z, (2 * p ^ 2 + 2 * p) * a.x * a.y,
    (2 * p ^ 2 + 2 * p) * a.y * a.z, (2 * p ^ 2 - 2 * p) * a.z * a.x, 0⟩

private theorem ray_zero (a : V) : ray a 0 = 1 := by
  change ray a 0 = H.mk 0 0 0 0 0 0 0
  simp [ray]

private theorem ray_add (a : V) (ha : a.x * a.y = 0) (p q : R) :
    ray a (p + q) = ray a p * ray a q := by
  change _ = prod (ray a p) (ray a q)
  simp only [ray, prod, H.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
  linear_combination (-8 * p * q * a.z) * ha

private def mid (a b : V) (r t : R) : H :=
  ⟨0, 0, 0, 4 * r * (a.x * b.y - b.x * a.y), 4 * r * (a.y * b.z - b.y * a.z),
    4 * r * (a.z * b.x - b.z * a.x), t⟩

private def last (t : R) : H := ⟨0, 0, 0, 0, 0, 0, t⟩

private def triple (a b c : V) : R :=
  8 * ((a.x * b.y - b.x * a.y) * c.z - 2 * (a.y * b.z - b.y * a.z) * c.x +
    (a.z * b.x - b.z * a.x) * c.y)

private theorem comm_mid (a b c : V) (p q t : R) :
    ⁅ray c p, mid a b q t⁆ = last (-triple a b c * p * q) := by
  change prod (prod (prod (ray c p) (mid a b q t)) (rev (ray c p))) (rev (mid a b q t)) = _
  simp only [prod, rev, mid, ray, last, triple, H.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private def quad (a b : V) : R :=
  4 * (a.x * a.y * b.z + 2 * a.x * b.y * b.z - 2 * a.y * a.z * b.x + a.y * b.z * b.x -
    b.x * b.y * a.z - b.y * a.z * a.x)

private def cubic (a b : V) : R := 12 * (a.x * a.y * b.z - b.y * a.z * a.x)

private theorem comm_ray (a b : V) (p q : R) :
    ⁅ray a p, ray b q⁆ =
      mid a b (p * q) (p * q * quad a b + p * q * p * cubic a b - p * q * q * cubic b a) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
  change prod (ray a p) (ray b q) = prod (mid a b _ _) (prod (ray b q) (ray a p))
  simp only [prod, ray, mid, quad, cubic, H.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private abbrev SeqR := ℤ → R

private def diff (f : SeqR) : SeqR := fun t => f (t + 1) - f t

-- Deg n f means that the nth forward difference of f vanishes.
private def Deg : ℕ → SeqR → Prop
  | 0, f => f = 0
  | n + 1, f => Deg n (diff f)

private theorem deg_zero (n : ℕ) : Deg n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Deg, show diff 0 = 0 by ext; simp [diff]]; exact ih

private theorem Deg.mono {n m : ℕ} {f : SeqR} (h : Deg n f) (le : n ≤ m) : Deg m f := by
  induction n generalizing m f with
  | zero => rw [show f = 0 from h]; exact deg_zero _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact ih (f := diff f) h (by omega)

private theorem Deg.sub {n : ℕ} {f g : SeqR} (h : Deg n f) (k : Deg n g) : Deg n (f - g) := by
  induction n generalizing f g with
  | zero => simp [Deg] at *; simp [*]
  | succ n ih =>
    rw [Deg, show diff (f - g) = diff f - diff g by ext t; simp [diff]; ring]
    exact ih h k

private theorem Deg.shift {n : ℕ} {f : SeqR} (h : Deg n f) : Deg n (fun t => f (t + 1)) := by
  induction n generalizing f with
  | zero => rw [show f = 0 from h]; rfl
  | succ n ih => exact ih (f := diff f) h

private theorem Deg.add {n : ℕ} {f g : SeqR} (h : Deg n f) (k : Deg n g) : Deg n (f + g) := by
  simpa using h.sub ((deg_zero n).sub k)

private theorem Deg.mul {n m : ℕ} {f g : SeqR} (h : Deg n f) (k : Deg m g) :
    Deg (n + m - 1) (f * g) := by
  induction n generalizing m f g with
  | zero => rw [show f = 0 from h, zero_mul]; exact deg_zero _
  | succ n ih =>
    induction m generalizing g with
    | zero => rw [show g = 0 from k, mul_zero]; exact deg_zero _
    | succ m jh =>
      rw [show n + 1 + (m + 1) - 1 = n + m + 1 by omega, Deg,
        show diff (f * g) = diff f * (fun t => g (t + 1)) + f * diff g by
          ext t; simp [diff]; ring]
      apply Deg.add
      · simpa only [Nat.add_succ, Nat.succ_sub_one] using ih (f := diff f) h k.shift
      · simpa only [Nat.succ_add, Nat.succ_sub_one] using jh (g := diff g) k

private theorem Deg.scale {n : ℕ} {f : SeqR} (h : Deg n f) (c : R) :
    Deg n (fun t => f t * c) := by
  have k : Deg 1 (fun _ => c) := by simp [Deg, diff, funext_iff]
  exact h.mul k

private def prim (f : SeqR) : SeqR
  | .ofNat n => ∑ i ∈ Finset.range n, f ↑i
  | .negSucc n => -∑ i ∈ Finset.range (n + 1), f (Int.negSucc i)

private theorem diff_prim (f : SeqR) : diff (prim f) = f := by
  funext t
  cases t with
  | ofNat n =>
    change prim f (.ofNat (n + 1)) - prim f (.ofNat n) = _
    simp [prim, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change prim f (.ofNat 0) - prim f (.negSucc 0) = _
      simp [prim]
    | succ n =>
      change prim f (.negSucc n) - prim f (.negSucc (n + 1)) = _
      rw [prim, prim, Finset.sum_range_succ _ (n + 1)]
      abel

private def bin : ℕ → SeqR
  | 0 => fun _ => 1
  | n + 1 => prim (bin n)

private theorem deg_bin (n : ℕ) : Deg (n + 1) (bin n) := by
  induction n with
  | zero => simp [Deg, bin, diff, funext_iff]
  | succ n ih => rwa [Deg, bin, diff_prim]

-- A row (c, d, a) places the constant ray in direction a at parameter 3^c in D_{d+1}.
-- Rows 0 to 2 give x, y, z. Rows 3 to 5 give powers of z, xz, yz. The other rows
-- supply powers of x and y for the two polarizations in the group ring.
private abbrev I := Fin 12

private def row (i : I) : ℕ × ℕ × V :=
  match i.val with
  | 0 => (0, 21, ⟨1, 0, 0⟩)
  | 1 => (0, 21, ⟨0, 1, 0⟩)
  | 2 => (0, 20, ⟨0, 0, 1⟩)
  | 3 => (1, 22, ⟨0, 0, 1⟩)
  | 4 => (3, 24, ⟨1, 0, 1⟩)
  | 5 => (4, 25, ⟨0, 1, 1⟩)
  | 6 => (17, 38, ⟨1, 0, 0⟩)
  | 7 => (17, 38, ⟨0, 1, 0⟩)
  | 8 => (15, 36, ⟨1, 0, 0⟩)
  | 9 => (15, 36, ⟨0, 1, 0⟩)
  | 10 => (11, 32, ⟨0, 1, 0⟩)
  | _ => (9, 30, ⟨1, 0, 0⟩)

private abbrev cost (i : I) := (row i).1
private abbrev deg (i : I) := (row i).2.1
private abbrev dir (i : I) := (row i).2.2

private theorem valid : ∀ i : I, (dir i).x * (dir i).y = 0 ∧
    deg i ≤ 21 + cost i ∧ deg i ≤ 38 := by decide

-- A commutator of length 83 involving three rows needs 80 shifts. A combined
-- degree of 80 requires cost at least 17. At cost 17 the triple coefficient
-- contributes the remaining factor of three, as checked on the twelve rows.
private theorem table : ∀ i j k : I, deg i + deg j + deg k ≥ 80 →
    cost i + cost j + cost k = 17 → triple (dir i) (dir j) (dir k) * 3 ^ 17 = 0 := by
  decide +kernel

private def shift : Multiplicative ℤ →* MulAut (ℤ → H) where
  toFun n :=
    { toFun := fun f t => f (t + n.toAdd)
      invFun := fun f t => f (t - n.toAdd)
      left_inv := by intro f; funext t; simp
      right_inv := by intro f; funext t; simp
      map_mul' := by intros; rfl }
  map_one' := by ext f t; change f (t + 0) = f t; rw [add_zero]
  map_mul' := by
    intro a b
    ext f t
    change f (t + (a.toAdd + b.toAdd)) = f (t + a.toAdd + b.toAdd)
    rw [add_assoc]

private abbrev A := SemidirectProduct (ℤ → H) (Multiplicative ℤ) shift
private abbrev base : (ℤ → H) →* A := SemidirectProduct.inl
private def T : A := SemidirectProduct.inr (Multiplicative.ofAdd 1)

private theorem shift_comm (f : ℤ → H) :
    ⁅T, base f⁆ = base (fun t => f (t + 1) * (f t)⁻¹) := by
  rw [commutatorElement_def, T, ← map_inv, ← SemidirectProduct.inl_aut]
  rw [← map_inv, ← map_mul]
  rfl

private def line (i : I) (p : SeqR) : A :=
  base fun t => ray (dir i) (p t * 3 ^ cost i)

private theorem line_shift (i : I) (p : SeqR) : ⁅T, line i p⁆ = line i (diff p) := by
  rw [line, shift_comm, line]
  congr 1
  funext t
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [← ray_add _ (valid i).1, diff, sub_mul, sub_add_cancel]

private abbrev gen (i : I) : A := line i (bin (deg i))
private def S : Set A := insert T (Set.range gen)
private abbrev G := Subgroup.closure S

-- All iterated commutators with n generators on the left vanish.
private def CommTrivial : ℕ → A → Prop
  | 0, g => g = 1
  | n + 1, g => ∀ s ∈ S, CommTrivial n ⁅s, g⁆

private theorem trivial_one (n : ℕ) : CommTrivial n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => intro s _; simpa using ih

-- Testing commutators against the generators suffices at each stage of the upper series.
private theorem upper_step {n : ℕ} (x : G)
    (h : ∀ y : G, y.val ∈ S → ⁅y, x⁆ ∈ Subgroup.upperCentralSeries G n) :
    x ∈ Subgroup.upperCentralSeries G (n + 1) := by
  let U := Subgroup.upperCentralSeries G n
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  rw [← commutatorElement_inv]
  apply U.inv_mem
  have hy : y ∈ Subgroup.closure (G.subtype ⁻¹' S) := by
    rw [Subgroup.closure_preimage_eq_top]
    exact Subgroup.mem_top _
  induction hy using Subgroup.closure_induction with
  | mem y hy => exact h y hy
  | one => simp
  | mul a b _ _ ha hb =>
    rw [show ⁅a * b, x⁆ = a * ⁅b, x⁆ * a⁻¹ * ⁅a, x⁆ by
      simp only [commutatorElement_def]; group]
    exact U.mul_mem (Subgroup.Normal.conj_mem _ hb a) ha
  | inv a _ ha =>
    rw [show ⁅a⁻¹, x⁆ = a⁻¹ * ⁅a, x⁆⁻¹ * (a⁻¹)⁻¹ by
      simp only [commutatorElement_def]; group]
    exact Subgroup.Normal.conj_mem _ (U.inv_mem ha) _

private theorem upper_of_trivial {n : ℕ} {x : G} (h : CommTrivial n x.val) :
    x ∈ Subgroup.upperCentralSeries G n := by
  induction n generalizing x with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot]
    exact Subtype.ext h
  | succ n ih =>
    apply upper_step
    intro y hy
    exact ih (h y.val hy)

private def centerSeq (p : SeqR) : A := base fun t => last (p t)

private theorem trivial_center {n : ℕ} {p : SeqR} (hp : Deg n p) : CommTrivial n (centerSeq p) := by
  induction n generalizing p with
  | zero =>
    rw [show p = 0 from hp]
    exact map_one base
  | succ n ih =>
    intro s hs
    rcases hs with rfl | ⟨i, rfl⟩
    · rw [centerSeq, shift_comm, show (fun t => last (p (t + 1)) * (last (p t))⁻¹) =
          (fun t => last (diff p t)) by
        funext t
        change prod (last _) (rev (last _)) = last _
        simp [last, prod, rev, diff, sub_eq_add_neg]]
      exact ih (p := diff p) hp
    · have he : ⁅gen i, centerSeq p⁆ = 1 := by
        apply commutatorElement_eq_one_iff_mul_comm.mpr
        unfold gen line centerSeq
        rw [← map_mul, ← map_mul]
        apply congrArg base
        funext t
        change prod (ray _ _) (last _) = prod (last _) (ray _ _)
        simp [prod, last, add_comm]
      rw [he]
      exact trivial_one _

private theorem pow_vanish {n : ℕ} (h : 18 ≤ n) : (3 : R) ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have he : (3 : R) ^ 18 = 0 := by decide +kernel
  rw [pow_add, he, zero_mul]

private theorem triple_vanish (i j k : I) (h : 80 ≤ deg i + deg j + deg k) :
    triple (dir i) (dir j) (dir k) * 3 ^ (cost i + cost j + cost k) = 0 := by
  by_cases hc : 18 ≤ cost i + cost j + cost k
  · rw [pow_vanish hc, mul_zero]
  have hi := (valid i).2.1
  have hj := (valid j).2.1
  have hk := (valid k).2.1
  have eq : cost i + cost j + cost k = 17 := by omega
  rw [eq]
  exact table i j k h eq

private def middleSeq (i j : I) (r u : SeqR) : A :=
  base fun t => mid (dir i) (dir j) (r t * 3 ^ (cost i + cost j)) (u t)

private theorem shift_middle (i j : I) (r u : SeqR) :
    ⁅T, middleSeq i j r u⁆ = middleSeq i j (diff r) (diff u) := by
  rw [middleSeq, shift_comm, middleSeq]
  apply congrArg base
  funext t
  apply mul_inv_eq_iff_eq_mul.mpr
  change mid _ _ _ _ = prod (mid _ _ _ _) (mid _ _ _ _)
  simp only [prod, mid, diff, H.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem gen_middle (i j k : I) (r u : SeqR) :
    ⁅gen k, middleSeq i j r u⁆ = centerSeq (fun t => (r * bin (deg k)) t *
      (-(triple (dir i) (dir j) (dir k) * 3 ^ (cost i + cost j + cost k)))) := by
  unfold gen line middleSeq centerSeq
  rw [← map_commutatorElement]
  apply congrArg base
  funext t
  change ⁅ray _ _, mid _ _ _ _⁆ = last _
  simp only [comm_mid, Pi.mul_apply, pow_add]
  congr 1
  ring

-- After the first two rows, either only shifts act or a third row contributes
-- a central sequence. The inequality tracks the shifts still available.
private theorem trivial_middle (i j : I) {d n : ℕ} {r u : SeqR} (hr : Deg d r) (hu : Deg n u)
    (hd : d + 80 ≤ n + deg i + deg j) : CommTrivial n (middleSeq i j r u) := by
  induction d generalizing n r u with
  | zero =>
    rw [show r = 0 from hr, show middleSeq i j 0 u = centerSeq u by
      unfold middleSeq centerSeq
      simp [mid, last]]
    exact trivial_center hu
  | succ d ih =>
    have hi := (valid i).2.2
    have hj := (valid j).2.2
    cases n with
    | zero => omega
    | succ n =>
      intro s hs
      rcases hs with rfl | ⟨k, rfl⟩
      · rw [shift_middle]
        exact ih hr hu (by omega)
      · rw [gen_middle]
        apply trivial_center
        by_cases h : 80 ≤ deg i + deg j + deg k
        · rw [triple_vanish i j k h]
          simp only [neg_zero, mul_zero]
          exact deg_zero n
        · exact ((hr.mul (deg_bin (deg k))).mono (by omega : _ ≤ n)).scale _

private theorem cubic_degree {p q : SeqR} {d e n l : ℕ} (hp : Deg (d + 1) p)
    (hq : Deg (e + 1) q) (a : R) (h : 2 * d + e < n ∨ 18 ≤ l) :
    Deg n (fun t => ((p * q) * p) t * (a * 3 ^ l)) := by
  rcases h with h | h
  · exact (((hp.mul hq).mul hp).mono (by omega : _ ≤ n)).scale _
  · rw [pow_vanish h]
    simp only [mul_zero]
    exact deg_zero n

-- Every commutator of two lines has a bilinear middle coordinate. Its last coordinate
-- also has two cubic terms, which disappear when their total cost is at least 18.
private theorem trivial_pair (i j : I) {p q : SeqR} {d e n : ℕ}
    (hp : Deg (d + 1) p) (hq : Deg (e + 1) q) (hd : d ≤ deg i) (he : e ≤ deg j)
    (hn : 81 + d + e ≤ n + deg i + deg j) : CommTrivial n ⁅line i p, line j q⁆ := by
  have hi := (valid i).2.1
  have hj := (valid j).2.1
  have hi' := (valid i).2.2
  have hj' := (valid j).2.2
  have h₁ := ((hp.mul hq).mono (by omega : _ ≤ n)).scale
    (quad (dir i) (dir j) * 3 ^ (cost i + cost j))
  have h₂ := cubic_degree (n := n) (l := 2 * cost i + cost j) hp hq
    (cubic (dir i) (dir j)) (by omega)
  have h₃ := cubic_degree (n := n) (l := 2 * cost j + cost i) hq hp
    (cubic (dir j) (dir i)) (by omega)
  have hm := trivial_middle i j (hp.mul hq) ((h₁.add h₂).sub h₃) (by omega)
  convert hm using 1
  unfold line middleSeq
  rw [← map_commutatorElement]
  apply congrArg base
  funext t
  change ⁅ray _ _, ray _ _⁆ = mid _ _ _ _
  rw [comm_ray]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, pow_add, two_mul]
  congr 1 <;> ring

private theorem trivial_line (i : I) {n d : ℕ} {p : SeqR} (hp : Deg d p)
    (hd : d ≤ deg i + 1) (hn : d + 81 ≤ n + deg i) : CommTrivial n (line i p) := by
  induction d generalizing n p with
  | zero =>
    rw [show p = 0 from hp, show line i 0 = 1 by
      unfold line
      simp only [Pi.zero_apply, zero_mul, ray_zero]
      exact map_one base]
    exact trivial_one _
  | succ d ih =>
    have hi := (valid i).2.2
    cases n with
    | zero => omega
    | succ n =>
      intro s hs
      rcases hs with rfl | ⟨j, rfl⟩
      · rw [line_shift]
        exact ih hp (by omega) (by omega)
      · exact trivial_pair j i (deg_bin _) hp le_rfl (by omega) (by omega)

private theorem class_bound : (⊤ : Subgroup G).lowerCentralSeries 82 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]
  have hg (i : I) : CommTrivial 82 (gen i) := trivial_line i (deg_bin _) le_rfl (by omega)
  apply top_unique
  rw [← Subgroup.closure_preimage_eq_top S]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  change x.val ∈ S at hx
  rcases hx with hx | ⟨i, hi⟩
  · apply upper_step (n := 81)
    intro y hy
    rcases hy with hy | ⟨j, hj⟩
    · have : y = x := Subtype.ext (hy.trans hx.symm)
      simp [this]
    · rw [← commutatorElement_inv]
      apply Subgroup.inv_mem
      apply upper_of_trivial
      change CommTrivial 81 ⁅x.val, y.val⁆
      rw [hx, ← hj]
      exact hg j T (Set.mem_insert _ _)
  · apply upper_of_trivial
    rw [← hi]
    exact hg i

section Augmentation

variable {B : Type} [Group B]

private noncomputable abbrev δ (x : B) := MonoidAlgebra.of ℤ B x - 1

private def Deep (n : ℕ) (u : MonoidAlgebra ℤ B) : Prop :=
  u ∈ augmentationIdeal B ^ n

variable {u v : MonoidAlgebra ℤ B} {m n : ℕ}

private theorem Deep.add (hu : Deep n u) (hv : Deep n v) : Deep n (u + v) :=
  Submodule.add_mem _ hu hv

private theorem Deep.sub (hu : Deep n u) (hv : Deep n v) : Deep n (u - v) :=
  Submodule.sub_mem _ hu hv

private theorem Deep.scale (hu : Deep n u) (k : ℕ) : Deep n (k • u) :=
  Submodule.smul_of_tower_mem _ k hu

private theorem Deep.mul (hu : Deep m u) (hv : Deep n v) : Deep (m + n) (u * v) := by
  unfold Deep
  rw [pow_add]
  exact Submodule.mul_mem_mul hu hv

private theorem first (x : B) : Deep 1 (δ x) := by
  rw [Deep, pow_one]
  exact Submodule.subset_span ⟨x, rfl⟩

private theorem delta_mul (a b : B) : δ (a * b) = δ a + δ b + δ a * δ b := by
  unfold δ
  rw [map_mul]
  noncomm_ring

private theorem aug_square (B : Type) [Group B] :
    augmentationIdeal B * augmentationIdeal B ≤ augmentationIdeal B := by
  have mem (g : B) : δ g ∈ augmentationIdeal B := by
    exact Submodule.subset_span ⟨g, rfl⟩
  intro x hx
  refine Submodule.mul_induction_on hx ?_ (fun _ _ => Submodule.add_mem _)
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, rfl⟩ := hb
      have hs := (augmentationIdeal B).sub_mem (mem (g * h))
        ((augmentationIdeal B).add_mem (mem g) (mem h))
      rw [delta_mul, add_sub_cancel_left] at hs
      exact hs
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private theorem Deep.weaken (hu : Deep n u) (hm : 1 ≤ m) (h : m ≤ n) : Deep m u := by
  induction n, h using Nat.le_induction with
  | base => exact hu
  | succ n hn ih =>
    apply ih
    obtain _ | n := n
    · omega
    unfold Deep at *
    rw [pow_succ', pow_succ', ← mul_assoc] at hu
    rw [pow_succ']
    exact mul_le_mul_left (aug_square B) _ hu

private theorem Deep.right (hu : Deep n u) (hn : 1 ≤ n) (x : B) :
    Deep n (u * MonoidAlgebra.of ℤ B x) := by
  have h := ((hu.mul (first x)).weaken hn (by omega)).add hu
  simpa [δ, mul_sub] using h

private theorem delta_comm (x y : B) :
    δ ⁅x, y⁆ = (δ x * δ y - δ y * δ x) * MonoidAlgebra.of ℤ B (y * x)⁻¹ := by
  let f := MonoidAlgebra.of ℤ B
  have eq : δ x * δ y - δ y * δ x = f (x * y) - f (y * x) := by
    unfold δ f
    rw [map_mul, map_mul]
    noncomm_ring
  rw [eq, sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, mul_inv_rev, ← mul_assoc]
  rfl

private theorem deep_comm {x y : B} (hx : Deep m (δ x)) (hy : Deep n (δ y))
    (h : 1 ≤ m + n) : Deep (m + n) (δ ⁅x, y⁆) := by
  rw [delta_comm]
  have hyx := hy.mul hx
  rw [Nat.add_comm] at hyx
  exact ((hx.mul hy).sub hyx).right h _

-- Linearize a power modulo twice the depth of its base.
private theorem power_error {x : B} (hx : Deep n (δ x)) (hn : 1 ≤ n) (k : ℕ) :
    Deep (n + n) (δ (x ^ k) - k • δ x) := by
  induction k with
  | zero =>
    rw [pow_zero, δ, map_one, sub_self, zero_smul, sub_zero]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hp := (ih.weaken hn (by omega)).add (hx.scale k)
    rw [sub_add_cancel] at hp
    rw [pow_succ, delta_mul, succ_nsmul, add_right_comm, add_sub_add_right_eq_sub,
      add_sub_right_comm]
    exact ih.add (hp.mul hx)

private theorem scaled {x : B} {k : ℕ} (hx : Deep 21 (δ x))
    (hk : Deep n (δ (x ^ k))) (hn : 1 ≤ n) (hle : n ≤ 42) :
    Deep n (k • δ x) := by
  have h := hk.sub ((power_error hx (by decide) k).weaken hn hle)
  rwa [sub_sub_cancel] at h

private theorem scaled_sum {x z : B} {k : ℕ} (hx : Deep 21 (δ x)) (hz : Deep 21 (δ z))
    (hk : Deep n (δ ((x * z) ^ k))) (hn : 1 ≤ n) (hle : n ≤ 42) :
    Deep n (k • (δ x + δ z)) := by
  have h : Deep 21 (δ (x * z)) := by
    rw [delta_mul]
    exact (hx.add hz).add ((hx.mul hz).weaken (by decide) (by decide))
  have hs := (scaled h hk hn hle).sub (((hx.mul hz).weaken hn hle).scale k)
  rwa [delta_mul, smul_add, add_sub_cancel_right] at hs

-- The two orientations of each product have the same total depth and scalar.
private theorem sym_product {a b : ℕ} (hu : Deep m ((3 ^ a : ℕ) • u))
    (hv : Deep n ((3 ^ b : ℕ) • v)) (hab : a + (b + b) = 17) (hmn : m + (n + n) = 83) :
    Deep 83 ((3 ^ 17 : ℕ) • (u * (v * v) + v * v * u)) := by
  have h₁ := hu.mul (hv.mul hv)
  have h₂ := (hv.mul hv).mul hu
  rw [hmn] at h₁
  rw [Nat.add_comm, hmn] at h₂
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hab] at h₁ h₂
  rw [show b + b + a = 17 by omega] at h₁
  rw [smul_add]
  exact h₁.add h₂

private noncomputable def sym (a b c : MonoidAlgebra ℤ B) :=
  a * (b * c + c * b) + (b * c + c * b) * a

-- Polarize v ↦ yv² + v²y at x and z. Each of the three squares can use
-- a different distribution of the seventeen factors of three.
private theorem cross_terms {x y z : MonoidAlgebra ℤ B} {a b m n : ℕ}
    (hx : Deep 22 x) (hz : Deep 23 ((3 : ℕ) • z))
    (h₁ : Deep 39 ((3 ^ 17 : ℕ) • y)) (h₂ : Deep 37 ((3 ^ 15 : ℕ) • y))
    (h₃ : Deep m ((3 ^ a : ℕ) • y)) (h₄ : Deep n ((3 ^ b : ℕ) • (x + z)))
    (hab : a + (b + b) = 17) (hmn : m + (n + n) = 83) :
    Deep 83 ((3 ^ 17 : ℕ) • sym y x z) := by
  have h₀ : Deep 22 ((3 ^ 0 : ℕ) • x) := by rw [pow_zero, one_smul]; exact hx
  have hz' : Deep 23 ((3 ^ 1 : ℕ) • z) := by rw [pow_one]; exact hz
  have h := ((sym_product h₃ h₄ hab hmn).sub (sym_product h₁ h₀ rfl rfl)).sub
    (sym_product h₂ hz' rfl rfl)
  rw [← smul_sub, ← smul_sub] at h
  convert h using 2
  unfold sym
  noncomm_ring

private theorem comm_error {x y : B} (hx : Deep 21 (δ x)) (hy : Deep 21 (δ y)) :
    Deep 63 ((δ x * δ y - δ y * δ x) - δ ⁅x, y⁆) := by
  have hyx : Deep 21 (δ (y * x)) := by
    rw [delta_mul]
    exact (hy.add hx).add ((hy.mul hx).weaken (by decide) (by decide))
  have h := (deep_comm hx hy (by decide)).mul hyx
  have eq : δ ⁅x, y⁆ * δ (y * x) = (δ x * δ y - δ y * δ x) - δ ⁅x, y⁆ := by
    change δ ⁅x, y⁆ * (MonoidAlgebra.of ℤ B (y * x) - 1) = _
    rw [mul_sub, mul_one, delta_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rwa [eq] at h

-- The difference sym X Y Z - sym Y X Z equals [[X,Y],Z] in the ring.
-- Each term of degree four has depth at least 4 * 21 = 84, so it can be discarded.
private theorem triple_deep {x y z : B}
    (hx : Deep 21 (δ x)) (hy : Deep 21 (δ y)) (hz : Deep 21 (δ z))
    (h₁ : Deep 83 ((3 ^ 17 : ℕ) • sym (δ x) (δ y) (δ z)))
    (h₂ : Deep 83 ((3 ^ 17 : ℕ) • sym (δ y) (δ x) (δ z))) :
    Deep 83 (δ (⁅⁅x, y⁆, z⁆ ^ (3 ^ 17 : ℕ))) := by
  have he := comm_error hx hy
  have hd := ((he.mul hz).sub (hz.mul he)).weaken (by decide : 1 ≤ 83) (by decide)
  have h : Deep 83 ((3 ^ 17 : ℕ) • (δ ⁅x, y⁆ * δ z - δ z * δ ⁅x, y⁆)) := by
    have hs := (h₁.sub h₂).sub (hd.scale (3 ^ 17))
    rw [← smul_sub, ← smul_sub] at hs
    convert hs using 2
    unfold sym
    noncomm_ring
  have hc : Deep 83 ((3 ^ 17 : ℕ) • δ ⁅⁅x, y⁆, z⁆) := by
    rw [delta_comm, ← smul_mul_assoc]
    exact h.right (by decide) _
  have ht := deep_comm (deep_comm hx hy (by decide)) hz (by decide)
  have hp := (power_error ht (by decide) (3 ^ 17)).weaken (by decide : 1 ≤ 83) (by decide)
  have hf := hp.add hc
  rwa [sub_add_cancel] at hf

private theorem as_mem {x : B} (h : Deep n (δ x)) : MemDimensionSubgroup n x := h

end Augmentation

-- Commuting repeatedly with the shift reduces the binomial sequence to a constant.
private theorem descend (i : I) (n d : ℕ) (h : n + d = deg i) :
    ∃ g : G, g.val = line i (bin d) ∧ Deep (n + 1) (δ g) := by
  induction n generalizing d with
  | zero =>
    rw [zero_add] at h
    subst d
    have hs : gen i ∈ S := Set.mem_insert_of_mem _ ⟨i, rfl⟩
    exact ⟨⟨gen i, Subgroup.subset_closure hs⟩, rfl, first _⟩
  | succ n ih =>
    obtain ⟨g, hg, hd⟩ := ih (d + 1) (by omega)
    let s : G := ⟨T, Subgroup.subset_closure (Set.mem_insert _ _)⟩
    refine ⟨⁅s, g⁆, ?_, ?_⟩
    · change ⁅T, g.val⁆ = _
      rw [hg, line_shift, bin, diff_prim]
    · rw [Nat.add_comm (n + 1) 1]
      exact deep_comm (first s) hd (by omega)

private def point (a : V) (p : R) := base (fun _ => ray a p)

private theorem row_depth (i : I) :
    ∃ g : G, g.val = point (dir i) (3 ^ cost i) ∧ Deep (deg i + 1) (δ g) := by
  obtain ⟨g, hg, hd⟩ := descend i (deg i) 0 rfl
  exact ⟨g, by simpa only [line, bin, one_mul, point] using hg, hd⟩

private theorem ray_pow (a : V) (ha : a.x * a.y = 0) (n : ℕ) :
    (ray a 1) ^ n = ray a n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, ray_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, ray_add _ ha]

private theorem power_depth (i : I) {g : G} (hg : g.val = point (dir i) 1) :
    Deep (deg i + 1) (δ (g ^ (3 ^ cost i : ℕ))) := by
  obtain ⟨u, hu, hd⟩ := row_depth i
  suffices g ^ (3 ^ cost i : ℕ) = u by rwa [this]
  apply Subtype.ext
  change g.val ^ (3 ^ cost i : ℕ) = u.val
  rw [hg, hu, point, point, ← map_pow]
  apply congrArg base
  funext t
  rw [Pi.pow_apply, ray_pow _ (valid i).1, Nat.cast_pow, Nat.cast_ofNat]

private theorem product_point (a b c : V) (h : ray a 1 * ray b 1 = ray c 1)
    {x y : G} (hx : x.val = point a 1) (hy : y.val = point b 1) :
    (x * y).val = point c 1 := by
  change x.val * y.val = _
  rw [hx, hy, point, point, point, ← map_mul]
  apply congrArg base
  funext t
  exact h

private theorem witness_depth {x y z : G} (hx : x.val = point (dir 0) 1)
    (hy : y.val = point (dir 1) 1) (hz : z.val = point (dir 2) 1)
    (dx : Deep 22 (δ x)) (dy : Deep 22 (δ y)) (dz : Deep 21 (δ z)) :
    Deep 83 (δ (⁅⁅x, y⁆, z⁆ ^ (3 ^ 17 : ℕ))) := by
  have dx' := dx.weaken (by decide : 1 ≤ 21) (by decide)
  have dy' := dy.weaken (by decide : 1 ≤ 21) (by decide)
  have d₃ : Deep 23 ((3 : ℕ) • δ z) :=
    scaled dz (power_depth 3 hz) (by decide) (by decide)
  have hxz : (x * z).val = point (dir 4) 1 := product_point _ _ _ (by rfl) hx hz
  have hyz : (y * z).val = point (dir 5) 1 := product_point _ _ _ (by rfl) hy hz
  apply triple_deep dx' dy' dz
  · apply cross_terms (a := 9) (b := 4) (m := 31) (n := 26) dy d₃
    · exact scaled dx' (power_depth 6 hx) (by decide) (by decide)
    · exact scaled dx' (power_depth 8 hx) (by decide) (by decide)
    · exact scaled dx' (power_depth 11 hx) (by decide) (by decide)
    · exact scaled_sum dy' dz (power_depth 5 hyz) (by decide) (by decide)
    · rfl
    · rfl
  · apply cross_terms (a := 11) (b := 3) (m := 33) (n := 25) dx d₃
    · exact scaled dy' (power_depth 7 hy) (by decide) (by decide)
    · exact scaled dy' (power_depth 9 hy) (by decide) (by decide)
    · exact scaled dy' (power_depth 10 hy) (by decide) (by decide)
    · exact scaled_sum dx' dz (power_depth 4 hxz) (by decide) (by decide)
    · rfl
    · rfl

private theorem last_pow (p : R) (n : ℕ) : (last p) ^ n = last (n * p) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih]
    change prod (last _) (last _) = _
    simp [prod, last, add_mul]

private theorem square_ne {x y z : G} (hx : x.val = point (dir 0) 1)
    (hy : y.val = point (dir 1) 1) (hz : z.val = point (dir 2) 1) :
    (⁅⁅x, y⁆, z⁆ ^ (3 ^ 17 : ℕ)) ^ 2 ≠ 1 := by
  intro h
  have hc : ⁅⁅x.val, y.val⁆, z.val⁆ = base (fun _ => last 8) := by
    rw [hx, hy, hz]
    unfold point
    rw [← map_commutatorElement, ← map_commutatorElement]
    apply congrArg base
    funext t
    change ⁅⁅ray (dir 0) 1, ray (dir 1) 1⁆, ray (dir 2) 1⁆ = last 8
    rw [comm_ray, ← commutatorElement_inv, comm_mid]
    change rev (last _) = last 8
    norm_num [rev, last, triple, dir, row]
  have he := congrArg G.subtype h
  rw [map_pow, map_pow, map_commutatorElement, map_commutatorElement, map_one] at he
  change (⁅⁅x.val, y.val⁆, z.val⁆ ^ (3 ^ 17 : ℕ)) ^ 2 = 1 at he
  rw [hc, ← map_pow, ← map_pow] at he
  have ht := congrArg (fun g : A => g.left 0) he
  change (((fun _ : ℤ => last 8) ^ (3 ^ 17 : ℕ)) ^ 2) 0 = 1 at ht
  rw [Pi.pow_apply, Pi.pow_apply, last_pow, last_pow] at ht
  exact (by decide +kernel : (↑(2 : ℕ) : R) * (↑(3 ^ 17 : ℕ) * 8) ≠ 0) (congrArg H.c ht)

/--
**Dimension quotients need not have exponent dividing 2.** There exist a group $G$, an integer
$n \ge 1$ and an element $x$ of the $n$-th dimension subgroup $D_n(G)$ such that $x^2$ does not lie
in $\gamma_n(G)$, the $n$-th term of the lower central series of $G$ (indexed so that
$\gamma_1(G) = G$). That is, the image of
$D_n(G)$ in $G/\gamma_n(G)$ need not have exponent dividing $2$.

This proof constructs a concrete counterexample at depth $n = 83$.
Reference: L. Bartholdi and R. Mikhailov, J. Topology 16, no. 2 (2023), 822-853;
problem listed in the Kourovka Notebook as Problem 12.22(b) (not read; unverified).
-/
public theorem dimensionQuotientExponentTwo_refuted : ¬ dimensionQuotientExponentTwo
    := by
  intro h
  obtain ⟨x, hx, dx⟩ := row_depth 0
  obtain ⟨y, hy, dy⟩ := row_depth 1
  obtain ⟨z, hz, dz⟩ := row_depth 2
  have hd := witness_depth hx hy hz dx dy dz
  have hm := h G 83 (by decide) _ (as_mem hd)
  rw [show 83 - 1 = 82 from rfl, class_bound, Subgroup.mem_bot] at hm
  exact square_ne hx hy hz hm

end MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22Wanted
