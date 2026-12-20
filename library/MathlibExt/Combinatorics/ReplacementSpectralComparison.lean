/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ZigZagProduct
public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

/-!
# An absolute spectral gap for the ordinary replacement product

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(1)–(2), p. 125. Vadhan asks for existence of a positive spectral expansion
function and a conversion to degree three, suggesting comparison with zigzag. The mixture
coefficients $D^2/(D+1)^3$ and $1-D^2/(D+1)^3$ of the cube are those of O. Reingold, S. Vadhan
and A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree
expanders*, Ann. of Math. 155 (2002), §6.2, Theorem 6.4 and its proof, p. 183 (not read;
unverified). The sufficient constants of the gap bound and of the degree-three
specialization, and the reflection cloud, are not credited to the exercise.
-/

public section

namespace MathlibExt.Combinatorics.ReplacementSpectral

open Matrix Finset RotationMap SpectralExpander

variable {V K L : Type*} (G : RotationMap V K) (H : RotationMap K L)

/-- **Ordinary replacement with a single crossing port.**
On $V×K$ a label from $L$ takes a step inside its copy of the $K$-vertex cloud; one extra label
follows the outer rotation on $V×K$. Returns use the corresponding reverse cloud label or the
same crossing label. For $D$ inner labels the product has degree $D+1$, not the balanced $2D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9, p. 125, defines this product by neighbors. The involution here keeps all loop
and parallel incidences separate. The same rotation map, with the extra label as the crossing
port, is defined in O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag
graph product, and new constant-degree expanders*, Ann. of Math. 155 (2002), §6.2,
Definition 6.3, p. 183 (not read; unverified). -/
@[expose] def replacement : RotationMap (V × K) (Option L) where
  rot
    | (p, none) => (G.rot p, none)
    | ((v, k), some a) => let t := H.rot (k, a); ((v, t.1), some t.2)
  rot_rot := by rintro ⟨⟨v, k⟩, _ | a⟩ <;> simp [G.rot_rot, H.rot_rot]

private def cloud : RotationMap (V × K) L where
  rot p := let q := H.rot (p.1.2, p.2); ((p.1.1, q.1), q.2)
  rot_rot := by rintro ⟨⟨v, k⟩, a⟩; simp [H.rot_rot]

private def cross : RotationMap (V × K) Unit where
  rot p := (G.rot p.1, ())
  rot_rot := by rintro ⟨p, ⟨⟩⟩; simp [G.rot_rot]

variable [Fintype V] [Fintype K] [Fintype L] [DecidableEq V] [DecidableEq K]

private lemma factors : let C := (cloud (V := V) H).adjMatrix; let B := (cross G).adjMatrix
    (replacement G H).adjMatrix = B + C ∧ (G.zigzag H).adjMatrix = C * B * C := by
  intro C B; constructor <;> apply Matrix.ext_iff_mulVec.mpr <;> intro f <;> funext p
  · simp [B, C, add_mulVec, adjMatrix_mulVec_apply, Fintype.sum_option, cloud, cross, replacement]
  · simp only [B, C, ← mulVec_mulVec, adjMatrix_mulVec_apply, Fintype.sum_prod_type,
      Fintype.sum_unique, cloud, cross, zigzag]

private lemma mm_mono {X : Type*} [Fintype X] {A B C E : Matrix X X ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j)
    (hAB : ∀ i j, A i j ≤ B i j) (hCE : ∀ i j, C i j ≤ E i j) :
    ∀ i j, (A * C) i j ≤ (B * E) i j := by
  intro i j; apply sum_le_sum; intro k _
  exact mul_le_mul (hAB i k) (hCE k j) (hC k j) ((hA i k).trans (hAB i k))

/-- **The three-step remainder has nonnegative multiplicities and exact row sum.**
For finite vertex and label types with decidable equality on $V,K$, put $R$ equal to the
ordinary replacement adjacency and $Z$ equal to the zig-zag adjacency. Then $R^3-Z$ is
entrywise nonnegative and symmetric, with each row summing to $(D+1)^3-D^2$, where $D=|L|$.
This uses counts rather than probabilities and permits zero inner degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(1), p. 125, hints that the cube contains the zig-zag graph. The decomposition
of the cube into the zig-zag part and a regular remainder is from the proof of Theorem 6.4 in
O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
constant-degree expanders*, Ann. of Math. 155 (2002), §6.2, p. 183 (not read; unverified).
It is stated here in counts, that is, multiplied through by $(D+1)^3$. -/
theorem cube_remainder : let d : ℝ := Fintype.card L; let R := (replacement G H).adjMatrix
    let Z := (G.zigzag H).adjMatrix; let Q := R ^ 3 - Z
    (∀ i j, 0 ≤ Q i j) ∧ Qᵀ = Q ∧
      Q *ᵥ (1 : V × K → ℝ) = ((d + 1) ^ 3 - d ^ 2) • (1 : V × K → ℝ) := by
  intro d R Z Q
  obtain ⟨hr, hz⟩ := factors G H
  let B := (cross G).adjMatrix
  let C := (cloud (V := V) H).adjMatrix
  have hB : ∀ i j, 0 ≤ B i j := fun _ _ ↦ Nat.cast_nonneg _
  have hC : ∀ i j, 0 ≤ C i j := fun _ _ ↦ Nat.cast_nonneg _
  have cb (i j) : C i j ≤ R i j := by
    rw [show R = B + C from hr]; exact le_add_of_nonneg_left (hB i j)
  have bb (i j) : B i j ≤ R i j := by
    rw [show R = B + C from hr]; exact le_add_of_nonneg_right (hC i j)
  refine ⟨?_, ?_, ?_⟩
  · intro i j; apply sub_nonneg.mpr
    change (G.zigzag H).adjMatrix i j ≤ (R ^ 3) i j
    rw [hz, pow_succ, sq]
    exact mm_mono (fun i j ↦ sum_nonneg fun k _ ↦ mul_nonneg (hC i k) (hB k j))
      hC (mm_mono hC hB cb bb) cb i j
  · simp only [Q, R, Z, transpose_sub, transpose_pow, adjMatrix_transpose]
  · have r1 : R *ᵥ (1 : V × K → ℝ) = (d + 1) • (1 : V × K → ℝ) := by
      simpa [R, d] using (replacement G H).adjMatrix_mulVec_one
    have z1 : Z *ᵥ (1 : V × K → ℝ) = d ^ 2 • (1 : V × K → ℝ) := by
      simpa [Z, d, sq] using (G.zigzag H).adjMatrix_mulVec_one
    dsimp only [Q]; rw [sub_mulVec, pow_succ, sq, ← mulVec_mulVec, ← mulVec_mulVec, r1,
      mulVec_smul, r1, mulVec_smul, mulVec_smul, r1, z1]; ext i; simp; ring

private abbrev energy {X : Type*} [Fintype X] (x : X → ℝ) := x ⬝ᵥ x
private lemma en_nn {X : Type*} [Fintype X] (x : X → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma cs {X : Type*} [Fintype X] (x y : X → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ energy x * energy y := by
  simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

private lemma remainder_form {X : Type*} [Fintype X] {Q : Matrix X X ℝ} {r : ℝ}
    (hn : ∀ i j, 0 ≤ Q i j) (hs : Qᵀ = Q) (hr : Q *ᵥ (1 : X → ℝ) = r • 1) (x : X → ℝ) :
    |x ⬝ᵥ (Q *ᵥ x)| ≤ r * energy x := by
  have rows i : ∑ j, Q i j = r := by simpa [mulVec, dotProduct] using congrFun hr i
  have cols i : ∑ j, Q j i = r := by simp_rw [Matrix.IsSymm.apply hs i]; exact rows i
  have side : (∑ i, ∑ j, Q i j * (x i) ^ 2) = r * energy x := by
    simp only [← sum_mul, rows, ← mul_sum, energy, dotProduct, sq]
  have other : (∑ i, ∑ j, Q i j * (x j) ^ 2) = r * energy x := by
    rw [sum_comm]; simp only [← sum_mul, cols, ← mul_sum, energy, dotProduct, sq]
  have pt i j : |x i * (Q i j * x j)| ≤ (Q i j * (x i) ^ 2 + Q i j * (x j) ^ 2) / 2 := by
    rw [mul_left_comm, abs_mul, abs_of_nonneg (hn i j), abs_mul]
    nlinarith only [mul_nonneg (hn i j) (sq_nonneg (|x i| - |x j|)), sq_abs (x i), sq_abs (x j),
      congrArg (Q i j * ·) (sq_abs (x i)), congrArg (Q i j * ·) (sq_abs (x j))]
  have e : x ⬝ᵥ (Q *ᵥ x) = ∑ i, ∑ j, x i * (Q i j * x j) := by
    simp only [dotProduct, mulVec, mul_sum]
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i, ∑ j, (Q i j * (x i) ^ 2 + Q i j * (x j) ^ 2) / 2 :=
          sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ pt i j)
       _ = _ := by simp only [← sum_div, sum_add_distrib, side, other]; ring

private lemma cube_root_bound {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (hs : Aᵀ = A) {c : ℝ} (h : IsSpectralBound (A ^ 3) (c ^ 3)) : IsSpectralBound A c := by
  intro x hx
  let y := A *ᵥ x; let z := A *ᵥ y; let w := A *ᵥ z
  have first : energy y = x ⬝ᵥ z := by rw [dotProduct_mulVec x A, ← mulVec_transpose, hs]
  have second : energy z = y ⬝ᵥ w := by rw [dotProduct_mulVec y A, ← mulVec_transpose, hs]
  have p := cs x z; have q := cs y w; rw [← first] at p; rw [← second] at q
  have bound := h x hx
  have hw : A ^ 3 *ᵥ x = w := by rw [pow_succ', sq, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hw] at bound
  change energy y ≤ c ^ 2 * energy x
  by_cases hz : energy y = 0
  · rw [hz]; exact mul_nonneg (sq_nonneg _) (en_nn _)
  have hpos := lt_of_le_of_ne (en_nn y) (Ne.symm hz)
  have p2 := pow_le_pow_left₀ (sq_nonneg _) p 2
  have q2 := mul_le_mul_of_nonneg_left q (sq_nonneg (energy x))
  have b2 := mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg (energy x)) (en_nn y))
  apply (pow_le_pow_iff_left₀ (en_nn y) (mul_nonneg (sq_nonneg _) (en_nn x)) (by decide : 3 ≠ 0)).mp
  apply (mul_le_mul_iff_right₀ hpos).mp; nlinarith only [p2, q2, b2]

/-- **Cubed centered norm comparison.**
For two finite undirected rotations with nonempty inner labels and decidable equality on outer
vertices and cloud positions, write $D$ for the inner degree. If the zig-zag has absolute
centered norm at most $z\ge0$, the ordinary replacement has absolute centered norm $r$ satisfying
$r^3\le1-D^2(1-z)/(D+1)^3$. In particular this controls negative as well as positive modes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(1), p. 125, asks for positive expansion and suggests the three-step comparison.
The inequality, in the equivalent cube root form, is stated in O. Reingold, S. Vadhan and
A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree expanders*,
Ann. of Math. 155 (2002), §6.2, Theorem 6.4, p. 183 (not read; unverified). -/
theorem cube_comparison [Nonempty L] {z : ℝ} (hz : (G.zigzag H).IsNDLambdaGraph z) :
    let d : ℝ := Fintype.card L
    (replacement G H).walkLambda ^ 3 ≤ 1 - d ^ 2 * (1 - z) / (d + 1) ^ 3 := by
  intro d
  let R := (replacement G H).adjMatrix; let Z := (G.zigzag H).adjMatrix
  let a := d + 1; let r := a ^ 3 - d ^ 2; let b := r + d ^ 2 * z
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 ≤ r := by dsimp [r, a]; nlinarith only [hd.le, sq_nonneg d, pow_nonneg hd.le 3]
  have hb : 0 ≤ b := add_nonneg hr (mul_nonneg (sq_nonneg _) hz.1)
  obtain ⟨non, sym, rows⟩ := cube_remainder G H
  change ∀ i j, 0 ≤ (R ^ 3 - Z) i j at non; change (R ^ 3 - Z)ᵀ = R ^ 3 - Z at sym
  change (R ^ 3 - Z) *ᵥ (1 : V × K → ℝ) = r • 1 at rows
  have hrow (x : V × K → ℝ) (hx : ∑ i, x i = 0) : ∑ i, (R ^ 3 *ᵥ x) i = 0 := by
    have keep (y : V × K → ℝ) (hy : ∑ i, y i = 0) : ∑ i, (R *ᵥ y) i = 0 := by
      rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose,
        (replacement G H).adjMatrix_transpose, (replacement G H).adjMatrix_mulVec_one,
        smul_dotProduct, one_dotProduct, hy, smul_zero]
    rw [pow_succ', sq, ← mulVec_mulVec, ← mulVec_mulVec]; exact keep _ (keep _ (keep _ hx))
  have cubic : IsSpectralBound (R ^ 3) b := by
    apply isSpectralBound_of_abs_dotProduct_le
      (by rw [transpose_pow, (replacement G H).adjMatrix_transpose]) hrow hb
    intro x hx
    have zz := hz.2 x hx
    change energy (Z *ᵥ x) ≤ ((Fintype.card (L × L) : ℝ) * z) ^ 2 * energy x at zz
    rw [Fintype.card_prod, Nat.cast_mul, ← sq] at zz
    change energy (Z *ᵥ x) ≤ (d ^ 2 * z) ^ 2 * energy x at zz
    have zq : |x ⬝ᵥ (Z *ᵥ x)| ≤ (d ^ 2 * z) * energy x := by
      apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (sq_nonneg _) hz.1) (en_nn _))
      nlinarith only [cs x (Z *ᵥ x), mul_le_mul_of_nonneg_left zz (en_nn x)]
    have re := remainder_form non sym rows x
    have eq : x ⬝ᵥ (R ^ 3 *ᵥ x) = x ⬝ᵥ ((R ^ 3 - Z) *ᵥ x) + x ⬝ᵥ (Z *ᵥ x) := by
      rw [sub_mulVec, dotProduct_sub]; ring
    rw [eq]; exact (abs_add_le ..).trans (by dsimp [b]; linarith only [re, zq])
  let c := b ^ (3 : ℝ)⁻¹
  have hc : 0 ≤ c := Real.rpow_nonneg hb _
  have powc : c ^ 3 = b := Real.rpow_inv_natCast_pow hb (by decide : 3 ≠ 0)
  have base : (replacement G H).IsNDLambdaGraph (c / a) := by
    refine ⟨div_nonneg hc ha.le, ?_⟩
    have card : (Fintype.card (Option L) : ℝ) = a := by simp [a, d]
    rw [card, show a * (c / a) = c by field_simp]
    apply cube_root_bound (replacement G H).adjMatrix_transpose
    rwa [powc]
  have least := (replacement G H).walkLambda_le_of_bound
    (((replacement G H).isWalkBound_iff_isNDLambdaGraph _).mpr base)
  have up := pow_le_pow_left₀ (replacement G H).walkLambda_mem_unitInterval.1 least 3
  rw [div_pow, powc] at up; apply up.trans_eq; dsimp [b, r, a]; field_simp; ring

/-- **A positive absolute gap from the two factor gaps.**
Suppose the outer and inner finite undirected rotations have normalized absolute centered
contraction bounds $a,b<1$. Assume positive inner label degree $D$ and decidable equality of
outer vertices and cloud positions. The ordinary product has absolute gap at least
$D^2(1-a)(1-b)^2/(3(D+1)^3)>0$. No loop is added to the walk to make the estimate work.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(1), p. 125, asks for a positive gap function; §4.3.2.3, Theorem 4.35, p. 111,
supplies the zig-zag gap. The numerical ordinary-product bound is derived here, not stated in the
problem. -/
theorem replacement_gap [Nonempty L] {a b : ℝ} (hG : G.IsNDLambdaGraph a) (hH : H.IsNDLambdaGraph b)
    (ha : a < 1) (hb : b < 1) : let d : ℝ := Fintype.card L
    let g := d ^ 2 * (1 - a) * (1 - b) ^ 2 / (3 * (d + 1) ^ 3)
    0 < g ∧ g ≤ 1 - (replacement G H).walkLambda := by
  intro d g
  have hd : 0 < d := by dsimp [d]; positivity
  let r := (replacement G H).walkLambda
  have h := cube_comparison G H (hG.zigzag_gap hH hb.le)
  have nn : 0 ≤ r := (replacement G H).walkLambda_mem_unitInterval.1
  have hh : d ^ 2 * ((1 - a) * (1 - b) ^ 2) / (d + 1) ^ 3 ≤ 3 * (1 - r) := by
    change r ^ 3 ≤ 1 - d ^ 2 * (1 - (1 - (1 - a) * (1 - b) ^ 2)) / (d + 1) ^ 3 at h
    rw [sub_sub_cancel] at h
    nlinarith only [h, mul_nonneg (sq_nonneg (1 - r)) (show 0 ≤ r + 2 by linarith)]
  refine ⟨by dsimp [g]; positivity, ?_⟩
  change d ^ 2 * (1 - a) * (1 - b) ^ 2 / (3 * (d + 1) ^ 3) ≤ 1 - r
  apply (div_le_iff₀ (by positivity)).mpr
  have hh' := (div_le_iff₀ (by positivity)).mp hh; linarith only [hh']

/-- **Two explicitly reversible cloud moves for any positive cloud size.**
On residues modulo $n$, the two Boolean ports send $i$ to $-i$ and $1-i$, each returning with
the same label. Fixed points are holding moves. This gives degree two for both even and odd
$n$, without relying on an even cycle to have an absolute spectral gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(2), p. 125, asks for degree three. These reflection ports are chosen here for
the inner graph; the exercise does not prescribe them. -/
@[expose] def reflections (n : ℕ) : RotationMap (ZMod n) Bool where
  rot p := (if p.2 then -p.1 else 1 - p.1, p.2)
  rot_rot := by rintro ⟨i, b⟩; cases b <;> simp

/-- **Absolute norm bound for the reflection cloud.**
For every positive modulus $n$, the normalized two-port reflection walk on residues contracts
real centered vectors by at most $1-1/(4n^3)$. The modulus may be even or odd.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(2), p. 125, asks for degree three. This nonoptimal inner bound is derived here
for the chosen reflection construction. -/
theorem reflection_bound (n : ℕ) [NeZero n] :
    (reflections n).IsNDLambdaGraph (1 - 1 / (4 * (n : ℝ) ^ 3)) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n : 1 ≤ n)
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn
  have hpos : (0 : ℝ) < n := by linarith
  refine ⟨by rw [sub_nonneg, div_le_one (by positivity)]; linarith, fun x hx ↦ ?_⟩
  -- The squared norm deficit is a quarter of `E`, the sum of squared differences at consecutive
  -- residues (from `ident` and `diffeq`), so no odd modulus is needed.
  let E := ∑ i, (x i - x (i + 1)) ^ 2
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ sq_nonneg _
  have diff (u v : ZMod n) : (x u - x v) ^ 2 ≤ (n : ℝ) ^ 2 * E := by
    let k := (v - u).val
    let f (i : ℕ) := x (u + i) - x (u + (i + 1))
    have tel : ∑ i ∈ range k, f i = x u - x v := by
      simpa [f, k, ZMod.natCast_zmod_val] using sum_range_sub' (fun i : ℕ ↦ x (u + i)) k
    have le (i : ℕ) : f i ^ 2 ≤ E := by
      simpa [f, add_assoc] using single_le_sum (s := univ) (f := fun j ↦ (x j - x (j + 1)) ^ 2)
        (fun j _ ↦ sq_nonneg _) (mem_univ (u + i))
    have h := sq_sum_le_card_mul_sum_sq (s := range k) (f := f)
    rw [tel, card_range] at h
    have bound := sum_le_sum (s := range k) fun i _ ↦ le i
    simp only [sum_const, card_range, nsmul_eq_mul] at bound
    have hk : (k : ℝ) ≤ n := Nat.cast_le.mpr (ZMod.val_lt _).le
    exact h.trans ((mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans (by
      rw [← mul_assoc, ← sq]; gcongr))
  have hd := sum_le_sum (s := univ) fun u _ ↦ sum_le_sum (s := univ) fun v _ ↦ diff u v
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, mul_zero, sub_zero,
    sum_const, card_univ, nsmul_eq_mul, ZMod.card] at hd
  have lower : 2 * energy x ≤ (n : ℝ) ^ 3 * E := by
    apply (mul_le_mul_iff_right₀ hpos).mp; simp only [energy, dotProduct, ← sq]; linarith only [hd]
  have sumsq (e : Equiv.Perm (ZMod n)) := Equiv.sum_comp e (fun j ↦ (x j) ^ 2)
  have ident i : ((reflections n).adjMatrix *ᵥ x) i ^ 2 =
      2 * (x (-i)) ^ 2 + 2 * (x (1 - i)) ^ 2 - (x (-i) - x (1 - i)) ^ 2 := by
    rw [adjMatrix_mulVec_apply, Fintype.sum_bool]; change (x (-i) + x (1 - i)) ^ 2 = _; ring
  have diffeq : (∑ i, (x (-i) - x (1 - i)) ^ 2) = E := by
    simpa [E, sub_eq_add_neg, add_comm] using Equiv.sum_comp (Equiv.neg (ZMod n))
      (fun j ↦ (x j - x (j + 1)) ^ 2)
  have s1 : (∑ i, x (-i) ^ 2) = ∑ i, (x i) ^ 2 := sumsq (Equiv.neg _)
  have s2 : (∑ i, x (1 - i) ^ 2) = ∑ i, (x i) ^ 2 := sumsq (Equiv.subLeft 1)
  simp only [dotProduct, ← sq, ident, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    s1, s2, diffeq, Fintype.card_bool, Nat.cast_ofNat]
  rw [show (∑ i, x i ^ 2) = energy x by simp only [energy, dotProduct, sq]]
  have pos := en_nn x
  field_simp; nlinarith only [mul_le_mul_of_nonneg_left lower (pow_nonneg hpos.le 3), pos]

/-- **A uniform degree-three conversion for cyclically numbered outer ports.**
Let $n>0$ be the fixed outer degree, with ports numbered by residues mod $n$. For every finite
outer vertex set with decidable equality and every outer rotation of centered norm at most
$a<1$, ordinary replacement by the two reflections has degree three, $n|V|$ vertices, and
absolute gap at least $(1-a)/(324n^6)>0$. Thus a fixed-degree, fixed-gap family retains a
uniform positive gap. The local rule evaluates one outer port or one modular reflection;
no time bound on the supplied outer evaluator is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(2), p. 125, asks for a degree-three construction. The concrete cloud and
non-optimal constant are proved here, not in the exercise. -/
theorem degree_three (n : ℕ) [NeZero n] (G : RotationMap V (ZMod n)) {a : ℝ}
    (hG : G.IsNDLambdaGraph a) (ha : a < 1) :
    Fintype.card (Option Bool) = 3 ∧ Fintype.card (V × ZMod n) = Fintype.card V * n ∧
    0 < (1 - a) / (324 * (n : ℝ) ^ 6) ∧
      (1 - a) / (324 * (n : ℝ) ^ 6) ≤ 1 - (replacement G (reflections n)).walkLambda := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hb : 1 - 1 / (4 * (n : ℝ) ^ 3) < 1 := by
    have : 0 < 1 / (4 * (n : ℝ) ^ 3) := by positivity
    linarith
  have h := replacement_gap G (reflections n) hG (reflection_bound n) ha hb
  have eq : (2 : ℝ) ^ 2 * (1 - a) * (1 - (1 - 1 / (4 * (n : ℝ) ^ 3))) ^ 2 / (3 * (2 + 1) ^ 3) =
      (1 - a) / (324 * (n : ℝ) ^ 6) := by
    field_simp; ring
  simp only [Fintype.card_bool, Nat.cast_ofNat, eq] at h
  exact ⟨by decide, by simp [Fintype.card_prod], h⟩

end MathlibExt.Combinatorics.ReplacementSpectral
