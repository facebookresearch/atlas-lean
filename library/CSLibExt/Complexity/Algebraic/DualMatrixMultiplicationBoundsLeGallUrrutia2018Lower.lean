/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CoppersmithWinograd
import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsCoppersmith1982Exponent
public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import CSLibExt.Complexity.Algebraic.MatrixMultiplicationTensorBatches
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Fintype.Perm

/-!
# The Le Gall–Urrutia lower bound on the dual exponent

We apply two partitions of the square of the Coppersmith–Winograd tensor at once. The
constituents with no zero index in the coarse partition are the inputs to the fine
partition. Including a fixed stock of these constituents lets us use a single matching
for both partitions, then repeat the restriction without replenishing the stock.

The integer table `row` specifies the frequencies of all the blocks. `masses` checks
the multiplicative inequalities that make the third margin the limiting one.
`table_matching` counts independent blocks by hashing. `deck_restriction` gives the
wiring, and `repeat_size` absorbs the fixed stock and interpolation cost. Finally
`iterate_batch` converts a decomposition of the direct sum to a decomposition for
one larger multiplication; the rectangular rank bridge gives the circuit bound.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

open MatrixMultiplicationExponent MatrixMultiplicationTensor Finset Filter Polynomial

universe u

noncomputable section

namespace LeGallUrrutia

/-! ### Decompositions and batches -/

-- A decomposition of the `m × p` by `p × n` multiplication tensor into `R` terms.
private def Decomp (F : Type u) [Field F] (m p n R : ℕ) : Prop :=
  ∃ terms : Fin R → RankOneTrilinearTerm F (Fin m × Fin p) (Fin p × Fin n) (Fin n × Fin m),
    ∀ a b c, matrixMultiplicationTensor F m p n a b c = ∑ s, (terms s).eval a b c

-- Group the outer terms into batches: each level multiplies the count by `s` only.
private theorem iterate_batch {F : Type u} [Field F] {m p n t s : ℕ} (ht : 0 < t)
    (h : Batch F m p n t s) (d : ℕ) : Decomp F (m ^ d) (p ^ d) (n ^ d) (s ^ d * t) := by
  obtain ⟨w, hw⟩ := h.iterate ht d
  refine ⟨fun i => w (finProdFinEquiv.symm i), fun a b c => ?_⟩
  rw [hw]
  exact (finProdFinEquiv.symm.sum_comp (fun r => (w r).eval a b c)).symm

/-! ### The Coppersmith–Winograd tensor and its powers -/

-- The coefficients of the `N`-th tensor power of the Coppersmith–Winograd tensor.
/-- For a field and `q > 0`, multiply the Coppersmith–Winograd coefficients at the `N` positions. -/
@[expose] public def cwPow (F : Type u) [Field F] (q : ℕ) (hq : 0 < q) (N : ℕ)
    (x y z : Fin N → Fin (q + 2)) : F :=
  ∏ l, trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) (x l) (y l) (z l)

-- `t` independent copies of the `m × p` by `p × n` multiplication tensor.
private def copies (F : Type u) [Field F] (t m p n : ℕ) (a : Fin t × (Fin m × Fin p))
    (b : Fin t × (Fin p × Fin n)) (c : Fin t × (Fin n × Fin m)) : F :=
  if a.1 = b.1 ∧ b.1 = c.1 then matrixMultiplicationTensor F m p n a.2 b.2 c.2 else 0

-- Read each coordinate of `S` at a specified coordinate of `T`.
private def Restricts {F : Type u} {A B C A' B' C' : Type}
    (T : A → B → C → F) (S : A' → B' → C' → F) : Prop :=
  ∃ (L : A' → A) (M : B' → B) (D : C' → C), ∀ a b c, S a b c = T (L a) (M b) (D c)

/-! ### An exact decomposition of the powers -/

-- A local degeneration whose error polynomials have degree at most `e` gives, after
-- interpolation, an exact decomposition of every tensor power.
private theorem power_of_cells {F : Type u} [Field F] [Infinite F] {I A B C : Type} [Fintype I]
    (e : ℕ) (T : A → B → C → F) (L : F → I → A → F) (M : F → I → B → F) (D : F → I → C → F)
    (hcell : ∀ a b c, ∃ p : F[X], p.natDegree ≤ e ∧ p.eval 0 = T a b c ∧
      ∀ t : F, t ≠ 0 → p.eval t = ∑ s, L t s a * M t s b * D t s c) (N : ℕ) :
    ∃ terms : Fin (e * N + 1) × (Fin N → I) → RankOneTrilinearTerm F (Fin N → A) (Fin N → B)
      (Fin N → C), ∀ x y z, ∏ l, T (x l) (y l) (z l) = ∑ r, (terms r).eval x y z := by
  classical
  obtain ⟨t, w, ht, hw⟩ := PartialProduct.interpolate (F := F) (e * N)
  refine ⟨fun r => ⟨fun x => ∏ l, L (t r.1) (r.2 l) (x l), fun y => ∏ l, M (t r.1) (r.2 l) (y l),
    fun z => (∏ l, D (t r.1) (r.2 l) (z l)) * w r.1⟩, fun x y z => ?_⟩
  choose p hp hz he using fun l => hcell (x l) (y l) (z l)
  have hd : (∏ l, p l).natDegree ≤ e * N := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    simpa [mul_comm] using sum_le_sum (s := univ) (fun l _ => hp l)
  have h0 : (∏ l, p l).eval 0 = ∏ l, T (x l) (y l) (z l) := by
    simp only [Polynomial.eval_prod, hz]
  rw [← h0, hw _ hd, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp only [Polynomial.eval_prod, fun l => he l _ (ht r), Fintype.prod_sum, prod_mul_distrib,
    sum_mul, RankOneTrilinearTerm.eval, mul_assoc]

section CW

variable {F : Type u} [Field F] {q : ℕ}

private def i0 (a : Fin (q + 2)) : F := if a = 0 then 1 else 0

private def im (a : Fin (q + 2)) : F := if 0 < a.val ∧ a.val ≤ q then 1 else 0

private def il (a : Fin (q + 2)) : F := if a = Fin.last (q + 1) then 1 else 0

private def ie (a b : Fin (q + 2)) : F := if a = b then 1 else 0

-- Term `inl i` is `t (x₀ + t xᵢ)(y₀ + t yᵢ)(z₀ + t zᵢ)`, term `inr false` is
-- `-(x₀ + t² ∑ xᵢ)(y₀ + t² ∑ yᵢ)(z₀ + t² ∑ zᵢ)` and term `inr true` is
-- `(1 - q t)(x₀ + t³ x_{q+1})(y₀ + t³ y_{q+1})(z₀ + t³ z_{q+1})`; the third factor carries `t⁻³`.
private def cwL (q : ℕ) (t : F) : Fin q ⊕ Bool → Fin (q + 2) → F
  | .inl i, a => t * (i0 a + t * ie a i.castSucc.succ)
  | .inr false, a => -(i0 a + t ^ 2 * im a)
  | .inr true, a => (1 - q * t) * (i0 a + t ^ 3 * il a)

private def cwM (q : ℕ) (t : F) : Fin q ⊕ Bool → Fin (q + 2) → F
  | .inl i, b => i0 b + t * ie b i.castSucc.succ
  | .inr false, b => i0 b + t ^ 2 * im b
  | .inr true, b => i0 b + t ^ 3 * il b

private def cwD (q : ℕ) (t : F) : Fin q ⊕ Bool → Fin (q + 2) → F
  | .inl i, c => (i0 c + t * ie c i.castSucc.succ) / t ^ 3
  | .inr false, c => (i0 c + t ^ 2 * im c) / t ^ 3
  | .inr true, c => (i0 c + t ^ 3 * il c) / t ^ 3

private theorem sum_mid (x : Fin (q + 2)) (g : Fin (q + 2) → F) :
    ∑ i : Fin q, ie x i.castSucc.succ * g i.castSucc.succ = im x * g x := by
  classical
  by_cases hx : 0 < x.val ∧ x.val ≤ q
  · let j : Fin q := ⟨x.val - 1, by omega⟩
    have hj : j.castSucc.succ = x := Fin.ext (by simp [j]; omega)
    rw [Finset.sum_eq_single j]
    · simp [ie, im, hj, hx]
    · intro i _ hij
      have hi : x ≠ i.castSucc.succ := by
        rw [← hj]
        intro h
        exact hij (Fin.castSucc_injective _ (Fin.succ_injective _ h)).symm
      simp [ie, hi]
    · simp
  · rw [show im x = (0 : F) from ite_eq_right_iff.mpr fun h => absurd h hx, zero_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hi : x ≠ i.castSucc.succ := by
      intro he
      apply hx
      rw [he]
      have := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp [ie, hi]

private theorem sum_mid1 (x : Fin (q + 2)) :
    ∑ i : Fin q, (ie x i.castSucc.succ : F) = im x := by
  simpa using sum_mid (F := F) x (fun _ => 1)

private theorem sum_mid2 (x y : Fin (q + 2)) :
    ∑ i : Fin q, (ie x i.castSucc.succ : F) * ie y i.castSucc.succ = im x * ie x y := by
  rw [sum_mid x (fun s => ie y s)]
  simp only [ie, eq_comm]

private theorem sum_mid3 (x y z : Fin (q + 2)) :
    ∑ i : Fin q, (ie x i.castSucc.succ : F) * (ie y i.castSucc.succ * ie z i.castSucc.succ) =
      im x * (ie x y * ie x z) := by
  rw [sum_mid x (fun s => ie y s * ie z s)]
  simp only [ie, eq_comm]

private theorem cw_coeff (hq : 0 < q) (a b c : Fin (q + 2)) :
    trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) a b c =
      i0 a * (ie b c * im b) + i0 b * (ie a c * im a) + i0 c * (ie a b * im a) +
        i0 a * (i0 b * il c) + i0 a * (il b * i0 c) + il a * (i0 b * i0 c) := by
  rw [coppersmithWinogradTensor_coefficients]
  simp only [i0, ie, im, il, ite_zero_mul_ite_zero, mul_one]

-- The error polynomial of the degeneration at one coordinate triple.
private theorem cw_cell (hq : 0 < q) (a b c : Fin (q + 2)) :
    ∃ p : F[X], p.natDegree ≤ 7 ∧
      p.eval 0 = trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F q hq) a b c ∧
      ∀ t : F, t ≠ 0 → p.eval t = ∑ s, cwL q t s a * cwM q t s b * cwD q t s c := by
  -- Coefficients of `t⁰, t¹, t³, t⁴, t⁶, t⁷` after dividing by `t³`.
  let S1 : F := i0 a * (i0 b * il c) + i0 a * (il b * i0 c) + il a * (i0 b * i0 c)
  let S2 : F := il a * il b * i0 c + il a * i0 b * il c + i0 a * il b * il c
  let S3 : F := il a * il b * il c
  let U : F := im a * im b * i0 c + im a * i0 b * im c + i0 a * im b * im c
  refine ⟨C (i0 a * (ie b c * im b) + i0 b * (ie a c * im a) + i0 c * (ie a b * im a) + S1) +
    X * C (im a * (ie a b * ie a c) - U - q * S1) + X ^ 3 * C (S2 - im a * im b * im c) +
    X ^ 4 * C (-(q * S2)) + X ^ 6 * C S3 + X ^ 7 * C (-(q * S3)), ?_, ?_, ?_⟩
  · compute_degree!
  · simp [cw_coeff, S1, add_assoc]
  · intro t ht
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have e (i : Fin q) : cwL q t (.inl i) a * cwM q t (.inl i) b * cwD q t (.inl i) c =
        i0 a * i0 b * i0 c / t ^ 2 + i0 b * i0 c / t * ie a i.castSucc.succ +
        i0 a * i0 c / t * ie b i.castSucc.succ + i0 a * i0 b / t * ie c i.castSucc.succ +
        i0 c * (ie a i.castSucc.succ * ie b i.castSucc.succ) +
        i0 b * (ie a i.castSucc.succ * ie c i.castSucc.succ) +
        i0 a * (ie b i.castSucc.succ * ie c i.castSucc.succ) +
        t * (ie a i.castSucc.succ * (ie b i.castSucc.succ * ie c i.castSucc.succ)) := by
      simp only [cwL, cwM, cwD]
      field_simp
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_mid1, sum_mid2, sum_mid3]
    simp only [cwL, cwM, cwD, eval_add, eval_mul, eval_C, eval_X, eval_pow, S1, S2, S3, U]
    field_simp
    ring

end CW

-- Border rank `q + 2` with error degree `7`: interpolation gives an exact decomposition of
-- the `N`-th power with `7 N + 1` times as many terms.
/-- Over an infinite field with `q > 0`, the `N`th tensor power has a decomposition into
`(7 * N + 1) * (q + 2)^N` rank-one terms. -/
public theorem cw_power_decomposition {F : Type u} [Field F] [Infinite F] (q : ℕ) (hq : 0 < q)
    (N : ℕ) : ∃ terms : Fin ((7 * N + 1) * (q + 2) ^ N) → RankOneTrilinearTerm F
      (Fin N → Fin (q + 2)) (Fin N → Fin (q + 2)) (Fin N → Fin (q + 2)),
      ∀ x y z, cwPow F q hq N x y z = ∑ s, (terms s).eval x y z := by
  classical
  obtain ⟨terms, hterms⟩ := power_of_cells 7 _ (cwL (F := F) q) (cwM q) (cwD q)
    (cw_cell hq) N
  let g : Fin ((7 * N + 1) * (q + 2) ^ N) ≃ Fin (7 * N + 1) × (Fin N → Fin q ⊕ Bool) :=
    Fintype.equivFinOfCardEq (by simp) |>.symm
  refine ⟨fun r => terms (g r), fun x y z => ?_⟩
  rw [cwPow, hterms]
  exact (g.sum_comp (fun r => (terms r).eval x y z)).symm

/-! ### Hashing block triples

Block sequences are hashed linearly into `ZMod M`; a triple survives when its first two hashes
agree and lie in a set `B` without three-term progressions, and no other support triple through
one of its blocks has the same hashes. The survivors form an induced matching, and averaging over
the hash gives many of them. -/

section Hash

/-- A sequence assigns a natural number to each of `N` positions. -/
public abbrev Seq (N : ℕ) := Fin N → ℕ

/-- A triple consists of three sequences of length `N`. -/
public abbrev Tri (N : ℕ) := Seq N × Seq N × Seq N

-- In a support triple the three labels at every position add up to `d`.
/-- A triple is valid for `d` when its three entries sum to `d` at each position. -/
@[expose] public def Valid {N : ℕ} (d : ℕ) (x : Tri N) : Prop := ∀ l, x.1 l + x.2.1 l + x.2.2 l = d

private def Shares {N : ℕ} (x y : Tri N) : Prop := x.1 = y.1 ∨ x.2.1 = y.2.1 ∨ x.2.2 = y.2.2

variable {N M : ℕ}

private def dot (w : Fin N → ZMod M) (I : Seq N) : ZMod M := ∑ l, w l * (I l : ZMod M)

/-- A seed consists of `N` weights and two offsets modulo `M`. -/
public abbrev Seed (N M : ℕ) := (Fin N → ZMod M) × ZMod M × ZMod M

/-- Add the first offset to the dot product of the seed weights and the sequence modulo `M`. -/
public def hX (ω : Seed N M) (I : Seq N) : ZMod M := ω.2.1 + dot ω.1 I

/-- Add the second offset to the dot product of the seed weights and the sequence modulo `M`. -/
public def hY (ω : Seed N M) (J : Seq N) : ZMod M := ω.2.2 + dot ω.1 J

private def Kept (B : Finset (ZMod M)) (Φ : Finset (Tri N)) (ω : Seed N M) (x : Tri N) : Prop :=
  hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
    ∀ y ∈ Φ, y ≠ x → Shares x y → ¬(hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1)

-- For a support triple the sum of the first two hashes only depends on the third block.
/-- Two triples valid for the same `d` with identical third sequences have equal sums of the
first two hashes for any common seed. -/
public theorem valid_sum {d : ℕ} (ω : Seed N M) {x y : Tri N} (hx : Valid d x)
    (hy : Valid d y) (h : x.2.2 = y.2.2) :
    hX ω x.1 + hY ω x.2.1 = hX ω y.1 + hY ω y.2.1 := by
  have key (z : Tri N) (hz : Valid d z) : hX ω z.1 + hY ω z.2.1 =
      ω.2.1 + ω.2.2 + ∑ l, ω.1 l * ((d : ZMod M) - z.2.2 l) := by
    have e (l : Fin N) : (d : ZMod M) - z.2.2 l = (z.1 l : ZMod M) + z.2.1 l := by
      have h := congrArg (Nat.cast : ℕ → ZMod M) (hz l)
      push_cast at h
      rw [sub_eq_iff_eq_add]
      exact h.symm
    simp only [hX, hY, dot, e, mul_add, Finset.sum_add_distrib]
    ring
  rw [key x hx, key y hy, h]

private theorem kept_matching {d : ℕ} (B : Finset (ZMod M))
    (hB : ThreeAPFree (B : Set (ZMod M))) (Φ : Finset (Tri N)) (hΦ : ∀ x ∈ Φ, Valid d x)
    (hclosed : ∀ x ∈ Φ, ∀ y ∈ Φ, ∀ z ∈ Φ, Valid d (x.1, y.2.1, z.2.2) →
      (x.1, y.2.1, z.2.2) ∈ Φ)
    (ω : Seed N M) {x y z : Tri N} (hx : x ∈ Φ) (hy : y ∈ Φ) (hz : z ∈ Φ)
    (kx : Kept B Φ ω x) (ky : Kept B Φ ω y) (kz : Kept B Φ ω z)
    (hv : Valid d (x.1, y.2.1, z.2.2)) : x = y ∧ y = z := by
  obtain ⟨bx, ex, cx⟩ := kx
  obtain ⟨by', ey, cy⟩ := ky
  obtain ⟨bz, ez, cz⟩ := kz
  have hsum := valid_sum ω hv (hΦ z hz) rfl
  dsimp only at hsum
  rw [ey, ez] at hsum
  have h1 : hX ω x.1 = hX ω z.1 :=
    hB (Finset.mem_coe.mpr bx) (Finset.mem_coe.mpr bz) (Finset.mem_coe.mpr by') hsum
  have h2 : hX ω y.1 = hX ω z.1 := by
    rw [h1] at hsum
    exact add_left_cancel hsum
  have hvΦ := hclosed x hx y hy z hz hv
  have vx : ((x.1, y.2.1, z.2.2) : Tri N) = x := by
    by_contra hne
    exact cx _ hvΦ hne (Or.inl rfl) ⟨rfl, by rw [ey, h2, ← h1]⟩
  have vy : ((x.1, y.2.1, z.2.2) : Tri N) = y := by
    by_contra hne
    exact cy _ hvΦ hne (Or.inr (Or.inl rfl)) ⟨by rw [h1, h2], ey⟩
  have vz : ((x.1, y.2.1, z.2.2) : Tri N) = z := by
    by_contra hne
    exact cz _ hvΦ hne (Or.inr (Or.inr rfl)) ⟨h1, by rw [ey, h2]⟩
  exact ⟨vx.symm.trans vy, vy.symm.trans vz⟩

variable [Fact M.Prime]

-- Fixing all weights but one nonzero coordinate fixes the last weight.
private theorem tie_count (δ : Fin N → ZMod M) (l₀ : Fin N) (hδ : δ l₀ ≠ 0) (c : ZMod M) :
    #{w : Fin N → ZMod M | ∑ l, w l * δ l = c} * M ≤ M ^ N := by
  classical
  let S : Finset (Fin N → ZMod M) := {w | ∑ l, w l * δ l = c}
  let f (p : (Fin N → ZMod M) × ZMod M) := Function.update p.1 l₀ p.2
  have hinj : Set.InjOn f (↑(S ×ˢ (univ : Finset (ZMod M))) : Set _) := by
    rintro ⟨w, g⟩ hw ⟨v, h⟩ hv he
    have hg : g = h := by simpa [f] using congrFun he l₀
    have hne (l : Fin N) (hl : l ≠ l₀) : w l = v l := by
      simpa [f, hl] using congrFun he l
    have hw' : ∑ l, w l * δ l = c := (mem_filter.mp (mem_product.mp hw).1).2
    have hv' : ∑ l, v l * δ l = c := (mem_filter.mp (mem_product.mp hv).1).2
    have hsplit (u : Fin N → ZMod M) :
        ∑ l, u l * δ l = u l₀ * δ l₀ + ∑ l ∈ univ.erase l₀, u l * δ l :=
      (Finset.add_sum_erase _ _ (mem_univ l₀)).symm
    have hrest : ∑ l ∈ univ.erase l₀, w l * δ l = ∑ l ∈ univ.erase l₀, v l * δ l :=
      Finset.sum_congr rfl fun l hl => by rw [hne l (mem_erase.mp hl).1]
    have h0 : w l₀ * δ l₀ = v l₀ * δ l₀ := by
      have := hw'.trans hv'.symm
      rw [hsplit w, hsplit v, hrest] at this
      exact add_right_cancel this
    refine Prod.ext (funext fun l => ?_) hg
    by_cases hl : l = l₀
    · subst hl
      exact mul_right_cancel₀ hδ h0
    · exact hne l hl
  have h := Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  simpa [S, ZMod.card] using h

/-- For prime `M` and any two sequences, at least `|B| * M^N` seeds give equal first and second
hashes in `B`. -/
public theorem count_kept_hash (B : Finset (ZMod M)) (I J : Seq N) :
    B.card * M ^ N ≤ #{ω : Seed N M | hX ω I ∈ B ∧ hY ω J = hX ω I} := by
  classical
  let f (p : ZMod M × (Fin N → ZMod M)) : Seed N M := (p.2, p.1 - dot p.2 I, p.1 - dot p.2 J)
  have hmaps : ∀ p ∈ B ×ˢ (univ : Finset (Fin N → ZMod M)),
      f p ∈ ({ω : Seed N M | hX ω I ∈ B ∧ hY ω J = hX ω I} : Finset _) := by
    rintro ⟨b, w⟩ hp
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa [f, hX] using (mem_product.mp hp).1
    · simp [f, hX, hY]
  have hinj : Set.InjOn f (↑(B ×ˢ (univ : Finset (Fin N → ZMod M))) : Set _) := by
    rintro ⟨b, w⟩ _ ⟨b', w'⟩ _ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨rfl, h1, -⟩ := he
    simp only [sub_left_inj] at h1
    rw [h1]
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [ZMod.card] using h

-- Two distinct label sequences with labels below `M` differ at a nonzero coordinate.
private theorem exists_ne_coord {I I' : Seq N} (hI : ∀ l, I l < M) (hI' : ∀ l, I' l < M)
    (hne : I ≠ I') : ∃ l, ((I' l : ZMod M) - I l) ≠ 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  refine ⟨l, fun h => hl ?_⟩
  have h' : (I l : ZMod M) = I' l := (sub_eq_zero.mp h).symm
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt (hI l), Nat.mod_eq_of_lt (hI' l)] at h'

private theorem dot_sub (w : Fin N → ZMod M) (I I' : Seq N) :
    dot w I' - dot w I = ∑ l, w l * ((I' l : ZMod M) - I l) := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

/-- For prime `M` and two distinct pairs of sequences with all entries below `M`, the number of
seeds making all four hashes equal in `B`, multiplied by `M`, is at most `|B| * M^N`. -/
public theorem count_conflict (B : Finset (ZMod M)) {x y : Tri N}
    (hx : ∀ l, x.1 l < M ∧ x.2.1 l < M) (hy : ∀ l, y.1 l < M ∧ y.2.1 l < M)
    (hne : x.1 ≠ y.1 ∨ x.2.1 ≠ y.2.1) :
    #{ω : Seed N M | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
      hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1} * M ≤ B.card * M ^ N := by
  classical
  -- the two cases give the same count with `δ` the difference of the unequal blocks
  obtain ⟨δ, l₀, hδ, hS⟩ : ∃ (δ : Fin N → ZMod M) (l₀ : Fin N), δ l₀ ≠ 0 ∧
      ∀ ω : Seed N M, hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
        hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1 → ∑ l, ω.1 l * δ l = 0 := by
    rcases hne with h | h
    · obtain ⟨l₀, hl₀⟩ := exists_ne_coord (fun l => (hx l).1) (fun l => (hy l).1) h
      refine ⟨fun l => (y.1 l : ZMod M) - x.1 l, l₀, hl₀, fun ω hω => ?_⟩
      rw [← dot_sub, sub_eq_zero]
      have := hω.2.2.1
      simp only [hX] at this
      exact add_left_cancel this
    · obtain ⟨l₀, hl₀⟩ := exists_ne_coord (fun l => (hx l).2) (fun l => (hy l).2) h
      refine ⟨fun l => (y.2.1 l : ZMod M) - x.2.1 l, l₀, hl₀, fun ω hω => ?_⟩
      rw [← dot_sub, sub_eq_zero]
      have := hω.2.2.2.trans hω.2.1.symm
      simp only [hY] at this
      exact add_left_cancel this
  let T : Finset (Seed N M) := {ω | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
      hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1}
  let S : Finset (Fin N → ZMod M) := {w | ∑ l, w l * δ l = 0}
  let f (ω : Seed N M) : ZMod M × (Fin N → ZMod M) := (hX ω x.1, ω.1)
  have hmaps : ∀ ω ∈ T, f ω ∈ B ×ˢ S := by
    intro ω hω
    have hω' := (mem_filter.mp hω).2
    exact mem_product.mpr ⟨hω'.1, mem_filter.mpr ⟨mem_univ _, hS ω hω'⟩⟩
  have hinj : Set.InjOn f (T : Set (Seed N M)) := by
    rintro ⟨w, u, v⟩ hω ⟨w', u', v'⟩ hω' he
    have hω₁ := (mem_filter.mp hω).2
    have hω₂ := (mem_filter.mp hω').2
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨hb, rfl⟩ := he
    have hu : u = u' := by
      simp only [hX] at hb
      exact add_right_cancel hb
    have hv : v = v' := by
      have e1 := hω₁.2.1
      have e2 := hω₂.2.1
      simp only [hX, hY] at e1 e2 hb
      have : v + dot w x.2.1 = v' + dot w x.2.1 := by rw [e1, e2, hb]
      exact add_right_cancel this
    rw [hu, hv]
  have h1 := Finset.card_le_card_of_injOn f hmaps hinj
  rw [card_product] at h1
  have h2 := tie_count δ l₀ hδ 0
  calc T.card * M ≤ B.card * S.card * M := Nat.mul_le_mul_right _ h1
    _ = B.card * (S.card * M) := by ring
    _ ≤ B.card * M ^ N := Nat.mul_le_mul_left _ h2

-- The laser-method selection: among the support triples `Φ` (closed under recombining blocks),
-- an induced matching inside the target triples `Ψ` keeps a share `|B| / (2 M²)` of `Ψ` when every
-- target triple meets at most `K ≤ M / 2` other support triples in a block.
open scoped Classical in
private theorem laser_matching {d : ℕ} (hdM : d < M) (B : Finset (ZMod M))
    (hB : ThreeAPFree (B : Set (ZMod M))) (Φ Ψ : Finset (Tri N)) (hΨ : Ψ ⊆ Φ)
    (hΦ : ∀ x ∈ Φ, Valid d x)
    (hclosed : ∀ x ∈ Φ, ∀ y ∈ Φ, ∀ z ∈ Φ, Valid d (x.1, y.2.1, z.2.2) →
      (x.1, y.2.1, z.2.2) ∈ Φ)
    (K : ℕ) (hdeg : ∀ x ∈ Ψ, #{y ∈ Φ | y ≠ x ∧ Shares x y} ≤ K) (hKM : 2 * K ≤ M) :
    ∃ D ⊆ Ψ, (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, Valid d (x.1, y.2.1, z.2.2) → x = y ∧ y = z) ∧
      Ψ.card * B.card ≤ 2 * M ^ 2 * D.card := by
  classical
  have hM : 0 < M := (Fact.out : M.Prime).pos
  have hlt : ∀ x ∈ Φ, ∀ l, x.1 l < M ∧ x.2.1 l < M := fun x hx l => by
    have := hΦ x hx l
    constructor <;> omega
  -- each target triple is kept by at least half of the seeds that hash it into `B`
  have hone : ∀ x ∈ Ψ, B.card * M ^ N ≤ 2 * #{ω : Seed N M | Kept B Φ ω x} := by
    intro x hxΨ
    have hxΦ := hΨ hxΨ
    let Y := {y ∈ Φ | y ≠ x ∧ Shares x y}
    let A : Finset (Seed N M) := {ω | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1}
    let Cy (y : Tri N) : Finset (Seed N M) := {ω | hX ω x.1 ∈ B ∧ hY ω x.2.1 = hX ω x.1 ∧
      hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1}
    have hsub : A ⊆ ({ω | Kept B Φ ω x} : Finset (Seed N M)) ∪ Y.biUnion Cy := by
      intro ω hω
      have hω' := (mem_filter.mp hω).2
      by_cases hk : Kept B Φ ω x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hk⟩)
      · apply mem_union_right
        have hk' : ¬∀ y ∈ Φ, y ≠ x → Shares x y →
            ¬(hX ω y.1 = hX ω x.1 ∧ hY ω y.2.1 = hX ω x.1) := fun h => hk ⟨hω'.1, hω'.2, h⟩
        push Not at hk'
        obtain ⟨y, hyΦ, hyx, hsh, h1, h2⟩ := hk'
        exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hyΦ, hyx, hsh⟩,
          mem_filter.mpr ⟨mem_univ _, hω'.1, hω'.2, h1, h2⟩⟩
    have hA : B.card * M ^ N ≤ A.card := count_kept_hash B x.1 x.2.1
    have hC : ∀ y ∈ Y, (Cy y).card * M ≤ B.card * M ^ N := by
      intro y hy
      obtain ⟨hyΦ, hyx, -⟩ := mem_filter.mp hy
      apply count_conflict B (hlt x hxΦ) (hlt y hyΦ)
      by_contra hcon
      push Not at hcon
      apply hyx
      have h3 : y.2.2 = x.2.2 := funext fun l => by
        have e1 := hΦ y hyΦ l
        have e2 := hΦ x hxΦ l
        rw [← hcon.1, ← hcon.2] at e1
        omega
      exact Prod.ext hcon.1.symm (Prod.ext hcon.2.symm h3)
    have h1 : A.card ≤ #{ω : Seed N M | Kept B Φ ω x} + ∑ y ∈ Y, (Cy y).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have h2 : (∑ y ∈ Y, (Cy y).card) * M ≤ K * (B.card * M ^ N) := by
      rw [sum_mul]
      calc ∑ y ∈ Y, (Cy y).card * M ≤ ∑ _y ∈ Y, B.card * M ^ N := sum_le_sum hC
        _ = Y.card * (B.card * M ^ N) := by rw [sum_const, smul_eq_mul]
        _ ≤ K * (B.card * M ^ N) := Nat.mul_le_mul_right _ (hdeg x hxΨ)
    set b := B.card * M ^ N
    set k := #{ω : Seed N M | Kept B Φ ω x}
    set c := ∑ y ∈ Y, (Cy y).card
    have e1 : b * M ≤ k * M + K * b := by nlinarith
    have e2 : b * M ≤ (2 * k) * M := by nlinarith
    exact Nat.le_of_mul_le_mul_right e2 hM
  -- sum over the target triples and exchange the two sums
  have hsum : Ψ.card * (B.card * M ^ N) ≤
      2 * ∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card := by
    calc Ψ.card * (B.card * M ^ N) = ∑ _x ∈ Ψ, B.card * M ^ N := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Ψ, 2 * #{ω : Seed N M | Kept B Φ ω x} := sum_le_sum hone
      _ = 2 * ∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card := by
        rw [← mul_sum]
        congr 1
        simp only [card_filter]
        exact sum_comm
  have hcard : Fintype.card (Seed N M) = M ^ N * M * M := by
    simp [Seed, Fintype.card_prod, ZMod.card, mul_assoc]
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Seed N M)))
    univ_nonempty (f := fun _ => Ψ.card * B.card)
    (g := fun ω => 2 * M ^ 2 * (Ψ.filter (Kept B Φ ω)).card) (by
      rw [sum_const, card_univ, hcard, smul_eq_mul, ← mul_sum]
      have := Nat.mul_le_mul_right (M ^ 2) hsum
      calc M ^ N * M * M * (Ψ.card * B.card) = Ψ.card * (B.card * M ^ N) * M ^ 2 := by ring
        _ ≤ 2 * (∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card) * M ^ 2 := this
        _ = 2 * M ^ 2 * ∑ ω : Seed N M, (Ψ.filter (Kept B Φ ω)).card := by ring)
  refine ⟨Ψ.filter (Kept B Φ ω), filter_subset _ _, ?_, hω⟩
  intro x hx y hy z hz hv
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp hy
  have hz' := mem_filter.mp hz
  exact kept_matching B hB Φ hΦ hclosed ω (hΨ hx'.1) (hΨ hy'.1) (hΨ hz'.1) hx'.2 hy'.2 hz'.2 hv

end Hash

-- Behrend's sets in the integers below `L` stay free of three-term progressions modulo `2L + 1`.
private theorem exists_threeAPFree_zmod (L : ℕ) :
    ∃ B : Finset (ZMod (2 * L + 1)), ThreeAPFree (B : Set (ZMod (2 * L + 1))) ∧
      B.card = rothNumberNat L := by
  classical
  obtain ⟨t, ht, hcard, hap⟩ := rothNumberNat_spec L
  refine ⟨t.image (Nat.cast : ℕ → ZMod (2 * L + 1)), ?_, ?_⟩
  · intro a ha b hb c hc habc
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb hc
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c', hc', rfl⟩ := hc
    have ha'' := mem_range.mp (ht ha')
    have hb'' := mem_range.mp (ht hb')
    have hc'' := mem_range.mp (ht hc')
    have h : a' + c' = b' + b' := by
      have h := habc
      rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    rw [hap ha' hb' hc' h]
  · rw [Finset.card_image_of_injOn, hcard]
    intro a ha b hb hab
    have ha'' := mem_range.mp (ht ha)
    have hb'' := mem_range.mp (ht hb)
    have h : (a : ZMod (2 * L + 1)) = b := hab
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

-- The selection with a prime modulus from Bertrand's postulate and a Behrend set: the induced
-- matching loses a factor `K` (the degree) times a subexponential factor.
open scoped Classical in
private theorem laser_matching_bound {N d : ℕ} (Φ Ψ : Finset (Tri N)) (hΨ : Ψ ⊆ Φ)
    (hΦ : ∀ x ∈ Φ, Valid d x)
    (hclosed : ∀ x ∈ Φ, ∀ y ∈ Φ, ∀ z ∈ Φ, Valid d (x.1, y.2.1, z.2.2) →
      (x.1, y.2.1, z.2.2) ∈ Φ)
    (K : ℕ) (hdeg : ∀ x ∈ Ψ, #{y ∈ Φ | y ≠ x ∧ Shares x y} ≤ K) :
    ∃ D ⊆ Ψ, (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, Valid d (x.1, y.2.1, z.2.2) → x = y ∧ y = z) ∧
      (Ψ.card : ℝ) ≤ 36 * ((K + d + 1 : ℕ) : ℝ) *
        Real.exp (4 * √(Real.log (4 * ((K + d + 1 : ℕ) : ℝ)))) * D.card := by
  obtain ⟨M, hMp, hM1, hM2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (K + d + 1)) (by omega)
  obtain ⟨L, rfl⟩ : ∃ L, M = 2 * L + 1 := by
    rcases hMp.eq_two_or_odd' with h | h
    · omega
    · exact h
  have : Fact (2 * L + 1).Prime := ⟨hMp⟩
  obtain ⟨B, hB, hBcard⟩ := exists_threeAPFree_zmod L
  obtain ⟨D, hDΨ, hDm, hD⟩ := laser_matching (M := 2 * L + 1) (d := d) (by omega) B hB Φ Ψ hΨ
    hΦ hclosed K hdeg (by omega)
  refine ⟨D, hDΨ, hDm, ?_⟩
  set k : ℕ := K + d + 1 with hk
  have hL1 : k ≤ L := by omega
  have hL2 : L ≤ 2 * k := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hroth := Behrend.roth_lower_bound (N := L)
  rw [← hBcard] at hroth
  have hD' : (Ψ.card : ℝ) * B.card ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card := by
    exact_mod_cast hD
  set E : ℝ := Real.exp (4 * √(Real.log L))
  set E' : ℝ := Real.exp (4 * √(Real.log (4 * (k : ℝ))))
  have hE : 0 < E := Real.exp_pos _
  have hEE : E ≤ E' := by
    have hL4 : (L : ℝ) ≤ 4 * k := by exact_mod_cast (by omega : L ≤ 4 * k)
    have hlog : Real.log L ≤ Real.log (4 * k) := Real.log_le_log hLpos hL4
    have hsqrt : √(Real.log L) ≤ √(Real.log (4 * k)) := Real.sqrt_le_sqrt hlog
    exact Real.exp_le_exp.mpr (by linarith)
  have hinv : Real.exp (-4 * √(Real.log L)) * E = 1 := by
    rw [← Real.exp_add]
    simp
  -- `|Ψ| L ≤ |Ψ| |B| E ≤ 2 M² |D| E`
  have h1 : (Ψ.card : ℝ) * L ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card * E := by
    have h := mul_le_mul_of_nonneg_left hroth (Nat.cast_nonneg (α := ℝ) Ψ.card)
    calc (Ψ.card : ℝ) * L = Ψ.card * (L * (Real.exp (-4 * √(Real.log L)) * E)) := by
          rw [hinv, mul_one]
      _ = Ψ.card * (L * Real.exp (-4 * √(Real.log L))) * E := by ring
      _ ≤ Ψ.card * B.card * E := by gcongr
      _ ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card * E := by gcongr
  have h2 : 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 ≤ 36 * (k : ℝ) * L := by
    have hk' : (L : ℝ) ≤ 2 * k := by exact_mod_cast hL2
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    push_cast
    nlinarith
  have h3 : (Ψ.card : ℝ) * L ≤ (36 * (k : ℝ) * E' * D.card) * L := by
    calc (Ψ.card : ℝ) * L ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 * D.card * E := h1
      _ ≤ 36 * (k : ℝ) * L * D.card * E' := by gcongr
      _ = (36 * (k : ℝ) * E' * D.card) * L := by ring
  exact le_of_mul_le_mul_right h3 hLpos

/-! ### The simultaneous partition of pairs

Group 0 consists of full pairs of coordinates, split by the sum of their block labels.
The other groups are pairs already in blocks (1,1,2), (1,2,1), (2,1,1); they are split
by the first coordinate. We add 2 to the third label in these groups, so that all
support triples have sum 4. The first partition returns exactly as many non-trivial
blocks as the other groups consume.
-/

private abbrev GroupId := Fin 4

private def arity : GroupId → ℕ := ![13, 4, 2, 2]

private abbrev Cell (c : GroupId) := Fin (arity c)

private structure Entry where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  m : ℕ
  p : ℕ
  r : ℕ
  stock : GroupId

-- In order: three labels, frequency, three matrix dimensions, and the stock group
-- returned by the block (0 for an ordinary matrix multiplication).
private def row : (c : GroupId) → Cell c → Entry :=
  Fin.cases (motive := fun c : GroupId => Cell c → Entry)
    ![⟨0, 0, 4, 30, 1, 1, 1, 0⟩, ⟨0, 1, 3, 150, 1, 1, 10, 0⟩,
      ⟨0, 2, 2, 216, 1, 1, 27, 0⟩, ⟨0, 3, 1, 10, 1, 1, 10, 0⟩,
      ⟨1, 0, 3, 150, 10, 1, 1, 0⟩, ⟨1, 1, 2, 378, 1, 1, 1, 1⟩,
      ⟨1, 2, 1, 140, 1, 1, 1, 2⟩, ⟨1, 3, 0, 3, 1, 10, 1, 0⟩,
      ⟨2, 0, 2, 216, 27, 1, 1, 0⟩, ⟨2, 1, 1, 140, 1, 1, 1, 3⟩,
      ⟨2, 2, 0, 24, 1, 27, 1, 0⟩, ⟨3, 0, 1, 10, 10, 1, 1, 0⟩,
      ⟨3, 1, 0, 3, 1, 10, 1, 0⟩]
    (Fin.cases ![⟨0, 0, 4, 14, 1, 5, 1, 0⟩, ⟨0, 1, 3, 175, 5, 1, 5, 0⟩,
      ⟨1, 0, 3, 175, 5, 1, 5, 0⟩, ⟨1, 1, 2, 14, 1, 5, 1, 0⟩]
    (Fin.cases ![⟨0, 1, 3, 70, 1, 5, 5, 0⟩, ⟨1, 1, 2, 70, 1, 5, 5, 0⟩]
    (Fin.cases ![⟨1, 0, 3, 70, 5, 5, 1, 0⟩, ⟨1, 1, 2, 70, 5, 5, 1, 0⟩] (fun i => Fin.elim0 i))))

private def weight (c : GroupId) (e : Cell c) : ℕ := (row c e).w

private def total (c : GroupId) : ℕ := ∑ e, weight c e

private abbrev Slots (n : ℕ) (c : GroupId) := Σ e : Cell c, Fin (weight c e * n)

private abbrev Places (n : ℕ) := Σ c, Slots n c

private abbrev Deck (n : ℕ) := ∀ c, Equiv.Perm (Slots n c)

private def dealt {n : ℕ} (π : Deck n) (i : Places n) : Entry := row i.1 (π i.1 i.2).1

private def Compatible {n : ℕ} (π σ τ : Deck n) : Prop :=
  ∀ i, (dealt π i).x + (dealt σ i).y + (dealt τ i).z = 4

private def side : ℕ := 10 ^ 160 * 27 ^ 216 * 5 ^ 490

private def innerSize : ℕ := 10 ^ 6 * 27 ^ 24 * 5 ^ 308

private def inputLength (n d : ℕ) := 2 * (658 * n + 1470 * n * d)

private def Efficient (δ : ℝ) (n t : ℕ) : Prop :=
  ((7 : ℝ) ^ (2940 * n : ℕ)) ≤ t * ((side : ℝ) ^ (2 * n : ℕ)) ^ (1 + δ)

private abbrev Lab := Entry → ℕ

-- Product over one complete deck, with the prescribed multiplicities.
private def board (f : (c : GroupId) → Cell c → ℕ) : ℕ :=
  ∏ c, ∏ e, f c e ^ weight c e

private def marginal (a : Lab) (c : GroupId) (e : Cell c) : ℕ :=
  ∑ j, if a (row c j) = a (row c e) then weight c j else 0

private def maxMass := board (marginal Entry.z)

private def baseMass := board weight

private def totalMass := board (fun c _ => total c)

private def scale (c : GroupId) := if c = 0 then 98 else 1

-- A factorisation of the frequencies into functions of the three labels, up to scale.
private def fx (c : GroupId) (x : ℕ) : ℕ :=
  if c ≠ 0 then 1 else match x with
    | 0 => 1
    | 1 => 7
    | 2 => 28
    | _ => 14

private def fz (c : GroupId) (z : ℕ) : ℕ :=
  if c = 0 then match z with
    | 0 => 3
    | 1 => 70
    | 2 => 756
    | 3 => 2100
    | _ => 2940
  else if c = 1 then (if z = 3 then 175 else 14) else 70

private theorem table_facts : ∀ (c : GroupId) (e : Cell c),
    0 < weight c e ∧ 0 < total c ∧ 0 < scale c ∧
    (row c e).x + (row c e).y + (row c e).z = 4 ∧
    fx c (row c e).x * fx c (row c e).y * fz c (row c e).z = scale c * weight c e ∧
    ∀ j, (row c e).x = (row c j).x → (row c e).y = (row c j).y → e = j := by
  decide +kernel

private theorem table_closed : ∀ (c : GroupId) (i j k : Cell c),
    (row c i).x + (row c j).y + (row c k).z = 4 →
    ∃ l : Cell c, (row c l).x = (row c i).x ∧ (row c l).y = (row c j).y ∧
      (row c l).z = (row c k).z := by
  decide +kernel

-- Each side contributes the product of its marginal counts, raised to those counts.
-- The largest product gives the fewest words, here on the output side.
private theorem masses :
    0 < baseMass ∧ baseMass ≤ maxMass ∧ board (marginal Entry.x) ≤ maxMass ∧
      board (marginal Entry.y) ≤ maxMass ∧
      totalMass * side ^ 2 = maxMass * 7 ^ 2940 := by
  decide +kernel

private abbrev Word (n : ℕ) := (i : Places n) → Cell i.1

private def deal {n : ℕ} (π : Deck n) : Word n := fun i => (π i.1 i.2).1

private def score {n : ℕ} (f : Word n) : ℕ := ∏ i, weight i.1 (f i)

private theorem board_prod {n : ℕ} (π : Deck n) (f : (c : GroupId) → Cell c → ℕ) :
    ∏ i : Places n, f i.1 (deal π i) = board f ^ n := by
  rw [Fintype.prod_sigma, board, ← Finset.prod_pow]
  apply prod_congr rfl
  intro c _
  change (∏ j : Slots n c, f c (π c j).1) = _
  rw [Equiv.prod_comp (π c) (fun j : Slots n c => f c j.1), Fintype.prod_sigma,
    ← Finset.prod_pow]
  apply prod_congr rfl
  intro e _
  simp [pow_mul]

-- Every valid combination of three marginal words has the same product of weights.
private theorem score_cross {n : ℕ} (π σ τ : Deck n) (f : Word n)
    (hx : ∀ i, (row i.1 (f i)).x = (dealt π i).x)
    (hy : ∀ i, (row i.1 (f i)).y = (dealt σ i).y)
    (hz : ∀ i, (row i.1 (f i)).z = (dealt τ i).z) : score f = baseMass ^ n := by
  have hs : 0 < ∏ i : Places n, scale i.1 := prod_pos fun i _ => (table_facts i.1 i.2.1).2.2.1
  apply Nat.eq_of_mul_eq_mul_left hs
  have h (p : Word n) : (∏ i : Places n, scale i.1) * score p =
      (∏ i, fx i.1 (row i.1 (p i)).x) * (∏ i, fx i.1 (row i.1 (p i)).y) *
        (∏ i, fz i.1 (row i.1 (p i)).z) := by
    rw [score, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (table_facts i.1 (p i)).2.2.2.2.1.symm
  rw [show baseMass ^ n = score (deal π) from (board_prod π weight).symm, h f, h (deal π)]
  simp only [hx, hy, hz, show ∀ p : Deck n, ∀ i, dealt p i = row i.1 (deal p i) from
    fun _ _ => rfl]
  have hY (p : Deck n) := board_prod p (fun c e => fx c (row c e).y)
  have hZ (p : Deck n) := board_prod p (fun c e => fz c (row c e).z)
  rw [hY σ, hY π, hZ τ, hZ π]

private theorem score_sum {n : ℕ} (π : Deck n) (a : Lab) :
    (∑ f : Word n, ∏ i, if a (row i.1 (f i)) = a (dealt π i) then weight i.1 (f i) else 0) =
      board (marginal a) ^ n := by
  rw [← board_prod π (marginal a)]
  unfold marginal
  rw [Fintype.prod_sum]
  rfl

private abbrev Len (n : ℕ) := Fintype.card (Places n)

private def readAt {n : ℕ} (f : Word n) (a : Lab) : Seq (Len n) :=
  fun j => let i := (Fintype.equivFin (Places n)).symm j; a (row i.1 (f i))

private theorem read_eq {n : ℕ} (f : Word n) (a : Lab) (i : Places n) :
    readAt f a (Fintype.equivFin _ i) = a (row i.1 (f i)) := by
  exact congrArg (fun i : Places n => a (row i.1 (f i)))
    ((Fintype.equivFin (Places n)).symm_apply_apply i)

private def triple {n : ℕ} (π σ τ : Deck n) : Tri (Len n) :=
  (readAt (deal π) Entry.x, readAt (deal σ) Entry.y, readAt (deal τ) Entry.z)

private theorem compat_iff {n : ℕ} (π σ τ : Deck n) :
    Valid 4 (triple π σ τ) ↔ Compatible π σ τ := by
  constructor
  · intro h i
    simpa only [triple, read_eq, dealt, deal] using h (Fintype.equivFin _ i)
  · intro h j
    exact h ((Fintype.equivFin _).symm j)

private theorem self_valid {n : ℕ} (π : Deck n) : Valid 4 (triple π π π) :=
  (compat_iff _ _ _).mpr fun i => (table_facts i.1 (deal π i)).2.2.2.1

private def targets (n : ℕ) : Finset (Tri (Len n)) :=
  univ.image fun π : Deck n => triple π π π

open scoped Classical in
private def hull (n : ℕ) : Finset (Tri (Len n)) :=
  (univ.image fun p : Deck n × Deck n × Deck n => triple p.1 p.2.1 p.2.2).filter (Valid 4)

private theorem hull_spec {n : ℕ} {u : Tri (Len n)} :
    u ∈ hull n ↔ (∃ π σ τ : Deck n, triple π σ τ = u) ∧ Valid 4 u := by
  classical
  simp [hull]

private theorem decoded {n : ℕ} {u : Tri (Len n)} (h : u ∈ hull n) :
    ∃ f : Word n, (readAt f Entry.x, readAt f Entry.y, readAt f Entry.z) = u ∧
      score f = baseMass ^ n := by
  obtain ⟨⟨π, σ, τ, rfl⟩, hv⟩ := hull_spec.mp h
  have hc := (compat_iff _ _ _).mp hv
  choose f hx hy hz using fun i : Places n =>
    table_closed i.1 (deal π i) (deal σ i) (deal τ i) (hc i)
  refine ⟨f, Prod.ext (funext fun j => hx _) (Prod.ext (funext fun j => hy _)
    (funext fun j => hz _)), score_cross π σ τ f hx hy hz⟩

-- Count triples through one vertex by summing their conditional weights.
open scoped Classical in
private theorem star_bound {n : ℕ} (π : Deck n) (a : Lab) (g : Tri (Len n) → Seq (Len n))
    (hg : ∀ f : Word n, g (readAt f Entry.x, readAt f Entry.y, readAt f Entry.z) = readAt f a) :
    #{u ∈ hull n | g u = readAt (deal π) a} * baseMass ^ n ≤ board (marginal a) ^ n := by
  classical
  let S := {u ∈ hull n | g u = readAt (deal π) a}
  let _ : Nonempty (Word n) := ⟨deal (fun c => Equiv.refl (Slots n c))⟩
  choose! f hf hw using fun u (hu : u ∈ S) => decoded (mem_filter.mp hu).1
  have hi : Set.InjOn f (↑S : Set (Tri (Len n))) := by
    intro u hu v hv huv
    rw [← hf u hu, ← hf v hv, huv]
  rw [← score_sum π a, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum_of_injOn f hi (subset_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
  intro u hu
  have hu' := (mem_filter.mp hu).2
  rw [← hf u hu, hg] at hu'
  rw [← hw u hu]
  exact le_of_eq (prod_congr rfl fun i _ => by
    have ha := congrFun hu' (Fintype.equivFin _ i)
    rw [read_eq, read_eq] at ha
    exact (ite_eq_left (show a (row i.1 (f u i)) = a (dealt π i) from ha)).symm)

private def degree (n : ℕ) := (3 * maxMass ^ n) / (baseMass ^ n)

open scoped Classical in
private theorem degree_bound {n : ℕ} (u : Tri (Len n)) (hu : u ∈ targets n) :
    #{v ∈ hull n | v ≠ u ∧ Shares u v} ≤ degree n := by
  classical
  obtain ⟨π, -, rfl⟩ := Finset.mem_image.mp hu
  have hx := star_bound π Entry.x Prod.fst (fun _ => rfl)
  have hy := star_bound π Entry.y (fun v => v.2.1) (fun _ => rfl)
  have hz := star_bound π Entry.z (fun v => v.2.2) (fun _ => rfl)
  let A := {v ∈ hull n | v.1 = readAt (deal π) Entry.x}
  let B := {v ∈ hull n | v.2.1 = readAt (deal π) Entry.y}
  let C := {v ∈ hull n | v.2.2 = readAt (deal π) Entry.z}
  have hsub : {v ∈ hull n | v ≠ triple π π π ∧ Shares (triple π π π) v} ⊆ A ∪ B ∪ C := by
    intro v hv
    obtain ⟨h, -, h'⟩ := mem_filter.mp hv
    rcases h' with h' | h' | h'
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h, h'.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h, h'.symm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨h, h'.symm⟩)
  apply (card_le_card hsub).trans
  apply (card_union_le (A ∪ B) C).trans
  apply (Nat.add_le_add_right (card_union_le A B) _).trans
  apply (Nat.le_div_iff_mul_le (pow_pos masses.1 n)).mpr
  rw [add_mul, add_mul]
  have ha : A.card * baseMass ^ n ≤ maxMass ^ n := hx.trans (Nat.pow_le_pow_left masses.2.2.1 _)
  have hb : B.card * baseMass ^ n ≤ maxMass ^ n := hy.trans (Nat.pow_le_pow_left masses.2.2.2.1 _)
  have hc : C.card * baseMass ^ n ≤ maxMass ^ n := hz
  omega

private theorem chosen (n : ℕ) :
    ∃ (t : ℕ) (P : Fin t → Deck n),
      (∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) ∧
      ((targets n).card : ℝ) ≤ 36 * ((degree n + 5 : ℕ) : ℝ) *
        Real.exp (4 * √(Real.log (4 * ((degree n + 5 : ℕ) : ℝ)))) * t := by
  classical
  have hsub : targets n ⊆ hull n := by
    intro u hu
    obtain ⟨π, -, rfl⟩ := mem_image.mp hu
    exact hull_spec.mpr ⟨⟨π, π, π, rfl⟩, self_valid π⟩
  have hclose : ∀ x ∈ hull n, ∀ y ∈ hull n, ∀ z ∈ hull n,
      Valid 4 (x.1, y.2.1, z.2.2) → (x.1, y.2.1, z.2.2) ∈ hull n := by
    intro x hx y hy z hz hv
    obtain ⟨p, _, _, rfl⟩ := (hull_spec.mp hx).1
    obtain ⟨_, q, _, rfl⟩ := (hull_spec.mp hy).1
    obtain ⟨_, _, r, rfl⟩ := (hull_spec.mp hz).1
    exact hull_spec.mpr ⟨⟨p, q, r, rfl⟩, hv⟩
  obtain ⟨D, hD, hm, hd⟩ := laser_matching_bound (hull n) (targets n) hsub
    (fun _ h => (hull_spec.mp h).2) hclose (degree n) degree_bound
  let e := D.equivFin.symm
  choose P _ hP using fun i : Fin D.card => Finset.mem_image.mp (hD (e i).property)
  refine ⟨D.card, P, ?_, hd⟩
  intro i j k h
  have hv := (compat_iff _ _ _).mpr h
  have hv' : Valid 4 ((e i).val.1, (e j).val.2.1, (e k).val.2.2) := by
    rw [← hP i, ← hP j, ← hP k]
    exact hv
  obtain ⟨h₁, h₂⟩ := hm _ (e i).property _ (e j).property _ (e k).property hv'
  exact ⟨e.injective (Subtype.ext h₁), e.injective (Subtype.ext h₂)⟩

-- A permutation preserving the first coordinate acts by a permutation on every fibre.
private theorem acts_on_fibre {I : Type} {A : I → Type} [∀ i, Finite (A i)]
    (p : Equiv.Perm (Σ i, A i)) (hp : ∀ j, (p j).1 = j.1) (i : I) :
    ∃ q : Equiv.Perm (A i), ∀ a, p ⟨i, a⟩ = ⟨i, q a⟩ := by
  have h (a : A i) : ∃ b : A i, p ⟨i, a⟩ = ⟨i, b⟩ := by
    have := hp ⟨i, a⟩
    generalize p ⟨i, a⟩ = v at *
    rcases v with ⟨j, b⟩
    change j = i at this
    subst j
    exact ⟨b, rfl⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro a b hab
    have e : p ⟨i, a⟩ = p ⟨i, b⟩ := by rw [hf, hf, hab]
    exact eq_of_heq (Sigma.mk.inj (p.injective e)).2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

-- Permuting the cards independently in each group enumerates every target word.
-- Two permutations giving the same word differ by permutations of repeated cards.
private theorem target_card (n : ℕ) :
    (∏ c, (total c * n).factorial) ≤ (targets n).card *
      ∏ c, ∏ e, (weight c e * n).factorial := by
  classical
  choose repr _ hr using fun u : ↥(targets n) => mem_image.mp u.property
  let Tail := (c : GroupId) → (e : Cell c) → Equiv.Perm (Fin (weight c e * n))
  let reassemble (z : ↥(targets n) × Tail) : Deck n := fun c =>
    (repr z.1 c).trans (Equiv.sigmaCongrRight (z.2 c))
  have hsurj : Function.Surjective reassemble := by
    intro π
    let u : ↥(targets n) := ⟨triple π π π, mem_image.mpr ⟨π, mem_univ _, rfl⟩⟩
    have he : triple (repr u) (repr u) (repr u) = triple π π π := hr u
    have heq (c : GroupId) (j : Slots n c) : (π c j).1 = (repr u c j).1 := by
      let k := Fintype.equivFin (Places n) ⟨c, j⟩
      have hx := congrFun (congrArg Prod.fst he) k
      have hy := congrFun (congrArg (fun z => z.2.1) he) k
      simp only [k, triple, read_eq] at hx hy
      exact ((table_facts c (repr u c j).1).2.2.2.2.2 _ hx hy).symm
    let p (c : GroupId) := (repr u c).symm.trans (π c)
    have hp (c : GroupId) (j : Slots n c) : (p c j).1 = j.1 := by
      change (π c ((repr u c).symm j)).1 = _
      rw [heq, Equiv.apply_symm_apply]
    choose q hq using fun c e => acts_on_fibre (p c) (hp c) e
    refine ⟨(u, q), ?_⟩
    funext c
    apply Equiv.ext
    intro j
    have eq : (Equiv.sigmaCongrRight (q c)) (repr u c j) = p c (repr u c j) := by
      generalize repr u c j = v
      rcases v with ⟨e, a⟩
      exact (hq c e a).symm
    change (Equiv.sigmaCongrRight (q c)) (repr u c j) = π c j
    rw [eq]
    simp [p]
  have h := Fintype.card_le_of_surjective reassemble hsurj
  have hs (c : GroupId) : Fintype.card (Slots n c) = total c * n := by
    simp [Slots, total, sum_mul]
  simpa only [Deck, Tail, Fintype.card_pi, Fintype.card_prod, Fintype.card_perm, hs,
    Fintype.card_fin, Fintype.card_coe] using h

/-! ### Quantitative count

We take the scale `n` to be `k²`. Then both the errors in the factorial estimates and
the logarithm of the loss in the progression-free set are bounded by constants times `k`.
-/

private theorem total_pos : ∀ c, 0 < total c := by decide +kernel

private theorem weight_pos (c : GroupId) (e : Cell c) : 0 < weight c e := (table_facts c e).1

private theorem log_board (f : (c : GroupId) → Cell c → ℕ) (hf : ∀ c e, 0 < f c e) :
    Real.log (board f) = ∑ c, ∑ e, (weight c e : ℝ) * Real.log (f c e) := by
  simp only [board, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (by intro c _; exact (prod_pos fun e _ => pow_pos
    (Nat.cast_pos.mpr (hf c e)) _).ne')]
  refine sum_congr rfl fun c _ => ?_
  rw [Real.log_prod (by intro e _; exact (pow_pos (Nat.cast_pos.mpr (hf c e)) _).ne')]
  simp only [Real.log_pow]

private theorem log_total : Real.log totalMass = ∑ c, (total c : ℝ) * Real.log (total c) := by
  rw [totalMass, log_board _ (fun c _ => total_pos c)]
  simp only [← sum_mul, ← Nat.cast_sum, total]

private theorem lower_fact {t n : ℕ} (ht : 0 < t) (hn : 0 < n) :
    (n : ℝ) * (t * Real.log t) + (t : ℝ) * (n * (Real.log n - 1)) ≤
      Real.log (t * n).factorial := by
  have h := Real.le_sum_log_nat (t * n)
  rw [Real.sum_log_eq_log_factorial, Nat.cast_mul, Real.log_mul (by positivity)
    (by positivity)] at h
  linarith

private theorem upper_fact {w k : ℕ} (hw : 0 < w) (hw' : w ≤ 1470) (hk : 0 < k) :
    Real.log (w * k ^ 2).factorial ≤ (↑(k ^ 2 : ℕ) : ℝ) * (w * Real.log w) +
      (w : ℝ) * (↑(k ^ 2 : ℕ) * (Real.log (k ^ 2 : ℕ) - 1)) + 1474 * k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw'' : (w : ℝ) ≤ 1470 := by exact_mod_cast hw'
  have h := Real.sum_log_le (show 1 ≤ ((↑(w * k ^ 2 : ℕ)) : ℝ) by
    exact_mod_cast (show 1 ≤ w * k ^ 2 by exact Nat.one_le_iff_ne_zero.mpr (by positivity)))
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at h
  simp only [Nat.cast_pow, Real.log_pow] at h ⊢
  push_cast at h ⊢
  linarith [Real.log_le_self (show 0 ≤ (k : ℝ) by positivity),
    Real.log_le_self (show 0 ≤ (w : ℝ) by positivity)]

private theorem log_facts {k : ℕ} (hk : 0 < k) :
    (↑(k ^ 2 : ℕ) : ℝ) * Real.log totalMass ≤ Real.log (targets (k ^ 2)).card +
      ↑(k ^ 2 : ℕ) * Real.log baseMass + 30954 * k := by
  classical
  have h := target_card (k ^ 2)
  have hf : 0 < ∏ c, (total c * k ^ 2).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  have hp := Nat.pos_of_mul_pos_right (hf.trans_le h)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hf) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul, Real.log_mul (by positivity)
    (by exact_mod_cast (prod_pos fun c _ => prod_pos fun e _ => Nat.factorial_pos
      (weight c e * k ^ 2)).ne')] at hlog
  simp only [Nat.cast_prod] at hlog
  rw [Real.log_prod (by intro c _; exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'),
    Real.log_prod (by intro c _; exact (prod_pos fun e _ =>
      Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')] at hlog
  let n := k ^ 2
  let R : ℝ := n * (Real.log n - 1)
  have low : (n : ℝ) * Real.log totalMass + (∑ c, (total c : ℝ)) * R ≤
      ∑ c, Real.log (total c * k ^ 2).factorial := by
    rw [log_total, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun c _ => lower_fact (total_pos c) (pow_pos hk 2)
  have up : (∑ c, Real.log (∏ e, ((weight c e * k ^ 2).factorial : ℝ))) ≤
      (n : ℝ) * Real.log baseMass + (∑ c, (total c : ℝ)) * R + 30954 * k := by
    have hw : ∀ c e, weight c e ≤ 1470 := by decide +kernel
    have hnum : ∑ c, arity c = 21 := by decide +kernel
    have hm : 30954 * (k : ℝ) = ∑ c, ∑ _e : Cell c, 1474 * (k : ℝ) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum,
        hnum]
      ring
    rw [hm, baseMass, log_board _ weight_pos, mul_sum, sum_mul, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_le_sum
    intro c _
    rw [Real.log_prod (by intro e _; exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'),
      total, Nat.cast_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun e _ => upper_fact (weight_pos c e) (hw c e) hk
  change (n : ℝ) * Real.log totalMass ≤ _ + (n : ℝ) * Real.log baseMass + _
  linarith only [low, up, hlog]

private theorem targets_pos (n : ℕ) : 0 < (targets n).card :=
  Finset.card_pos.mpr ⟨_, mem_image.mpr ⟨fun _ => Equiv.refl _, mem_univ _, rfl⟩⟩

private theorem degree_log (n : ℕ) :
    Real.log (degree n + 5 : ℕ) + n * Real.log baseMass ≤ 8 + n * Real.log maxMass := by
  have hb := masses.1
  have hz := hb.trans_le masses.2.1
  have h : (degree n + 5) * baseMass ^ n ≤ 8 * maxMass ^ n := by
    rw [add_mul]
    have h₁ : degree n * baseMass ^ n ≤ 3 * maxMass ^ n := Nat.div_mul_le_self _ _
    have h₂ := Nat.pow_le_pow_left masses.2.1 n
    omega
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (show 0 < (degree n + 5) * baseMass ^ n by
    positivity)) (Nat.cast_le.mpr h)
  simp only [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity :
    (↑(degree n + 5 : ℕ) : ℝ) ≠ 0) (by positivity : (baseMass : ℝ) ^ n ≠ 0),
    Real.log_mul (by positivity : (↑(8 : ℕ) : ℝ) ≠ 0) (by positivity : (maxMass : ℝ) ^ n ≠ 0),
    Real.log_pow] at hlog
  refine hlog.trans (add_le_add_left ?_ _)
  exact (Real.log_le_self (by positivity)).trans (by norm_num)

private def loss : ℝ := 31000 + 4 * √(12 + Real.log maxMass)

private theorem behrend_log {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hd : ((targets (k ^ 2)).card : ℝ) ≤ 36 * ((degree (k ^ 2) + 5 : ℕ) : ℝ) *
      Real.exp (4 * √(Real.log (4 * ((degree (k ^ 2) + 5 : ℕ) : ℝ)))) * t) :
    (↑(k ^ 2 : ℕ) : ℝ) * Real.log totalMass ≤
      Real.log t + ↑(k ^ 2 : ℕ) * Real.log maxMass + loss * k := by
  let D : ℝ := ↑(degree (k ^ 2) + 5 : ℕ)
  have hD : 0 < D := by unfold D; positivity
  have hdeg := degree_log (k ^ 2)
  have hb : 0 ≤ Real.log baseMass := Real.log_nonneg (by exact_mod_cast masses.1)
  have hz : 0 ≤ Real.log maxMass := Real.log_nonneg (by exact_mod_cast masses.1.trans_le masses.2.1)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq : √(Real.log (4 * D)) ≤ √(12 + Real.log maxMass) * k := by
    rw [← Real.sqrt_sq (show 0 ≤ (k : ℝ) by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [Real.log_mul (by positivity) hD.ne']
    change Real.log D + _ ≤ _ at hdeg
    rw [Nat.cast_pow] at hdeg
    nlinarith [Real.log_le_self (show (0 : ℝ) ≤ 4 by norm_num),
      mul_nonneg (sq_nonneg (k : ℝ)) hb]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (targets_pos _)) hd
  change _ ≤ Real.log (36 * D * Real.exp (4 * √(Real.log (4 * D))) * t) at hlog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
  change Real.log D + _ ≤ _ at hdeg
  unfold loss
  linarith only [log_facts hk, hlog, hdeg, hk', hsq,
    Real.log_le_self (show (0 : ℝ) ≤ 36 by norm_num)]

private theorem table_matching (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : ℕ, 0 < t ∧ ∃ P : Fin t → Deck n,
      (∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) ∧ Efficient δ n t := by
  have hs : (1 : ℝ) < side := by exact_mod_cast (show 1 < side by decide +kernel)
  have hls := Real.log_pos hs
  have hpos : 0 < 2 * δ * Real.log side := by positivity
  obtain ⟨k, hk'⟩ := exists_nat_gt (loss / (2 * δ * Real.log side))
  have hk : 0 < k := by
    have hl : 0 < loss := by unfold loss; positivity
    exact_mod_cast (div_pos hl hpos).trans hk'
  obtain ⟨t, P, hm, hd⟩ := chosen (k ^ 2)
  have ht : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hd
    exact (Nat.cast_pos.mpr (targets_pos _)).not_ge hd
  refine ⟨k ^ 2, pow_pos hk _, t, ht, P, hm, ?_⟩
  have hlog := behrend_log hk ht hd
  have hrate : loss * (k : ℝ) ≤ (↑(k ^ 2 : ℕ) : ℝ) * (2 * δ * Real.log side) := by
    rw [Nat.cast_pow, sq, mul_assoc]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
      ((div_lt_iff₀ hpos).mp hk').le (by positivity))
  have hz := masses.1.trans_le masses.2.1
  have hm' := masses.2.2.2.2
  have ha : 0 < totalMass := Nat.pos_of_mul_pos_right (hm'.symm ▸
    (show 0 < maxMass * 7 ^ 2940 by positivity) : 0 < totalMass * side ^ 2)
  have he := congrArg (fun a : ℕ => Real.log a) hm'
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at he
  unfold Efficient
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Real.log_pow]
  have he' := congrArg (fun a : ℝ => (↑(k ^ 2 : ℕ) : ℝ) * a) he
  push_cast at he' hrate hlog ⊢
  linarith only [he', hrate, hlog]

/-! ### Wiring a pair of coordinates

Use ordinary reindexings and zeroing, so we can work with the support first. A pair of
coordinates from a block with one zero label gives an inner product: on each coordinate
the other two symbols are complementary (swap `0` and `6`, fix `1` through `5`). The
pairs with no zero label pass to the next step. There we split according to the labels
in the first coordinate, and take one matrix multiplication in each coordinate.
-/

/-- A pair consists of two digits from zero through six. -/
public abbrev Pair := Fin 7 × Fin 7

/-- Accept permutations of zero with two equal digits from one to five, or of two zeros with six. -/
public abbrev Accept (x y z : Fin 7) :=
  (x = 0 ∧ y = z ∧ 0 < y.val ∧ y.val ≤ 5) ∨ (y = 0 ∧ x = z ∧ 0 < x.val ∧ x.val ≤ 5) ∨
  (z = 0 ∧ x = y ∧ 0 < x.val ∧ x.val ≤ 5) ∨ (x = 0 ∧ y = 0 ∧ z = 6) ∨
  (x = 0 ∧ y = 6 ∧ z = 0) ∨ (x = 6 ∧ y = 0 ∧ z = 0)

private instance instDecidableAccept (x y z : Fin 7) : Decidable (Accept x y z) := by
  unfold Accept
  infer_instance

/-- Three pairs are linked if their digits are accepted in both positions. -/
public abbrev Linked (x y z : Pair) := Accept x.1 y.1 z.1 ∧ Accept x.2 y.2 z.2

private def tag (x : Fin 7) : ℕ := if x = 0 then 0 else if x = 6 then 2 else 1

private def coarse (x : Pair) := tag x.1 + tag x.2

private def label (c : GroupId) (x : Pair) := if c = 0 then coarse x else tag x.1

private def offset (c : GroupId) := if c = 0 then 0 else 2

private def sx : GroupId → ℕ := ![0, 1, 1, 2]
private def sy : GroupId → ℕ := ![0, 1, 2, 1]
private def sz : GroupId → ℕ := ![0, 2, 1, 1]

private theorem linked_sum {x y z : Pair} (h : Linked x y z) (c : GroupId) :
    label c x + label c y + (label c z + offset c) = 4 := by
  have e : ∀ a b d, Accept a b d → tag a + tag b + tag d = 2 := by decide +kernel
  have e₁ := e _ _ _ h.1
  have e₂ := e _ _ _ h.2
  by_cases hc : c = 0 <;> simp only [label, offset, hc, ite_true, ite_false, coarse] <;> omega

private def opposite (a : Fin 7) : Fin 7 := if a = 0 then 6 else if a = 6 then 0 else a

private def counterpart (v : Pair) : Pair := (opposite v.1, opposite v.2)

private def letter (i : ℕ) : Fin 7 := ⟨i % 5 + 1, by omega⟩

-- Enumerate the block of weight `b`. We only use indices in its range.
private def spell (b i : ℕ) : Pair := match b with
  | 0 => (0, 0)
  | 1 => if i < 5 then (0, letter i) else (letter i, 0)
  | 2 => if i < 25 then (letter (i / 5), letter i) else if i = 25 then (0, 6) else (6, 0)
  | 3 => if i < 5 then (6, letter i) else (letter i, 6)
  | _ => (6, 6)

-- A middle symbol carries the index shared with the other middle symbol.
private def piece (a b u v : ℕ) : Fin 7 :=
  if a = 0 then 0 else if a = 2 then 6 else if b = 1 then letter u else letter v

private def writeX (c : GroupId) (e : Entry) (m p : ℕ) : Pair :=
  if c = 0 then if e.x = 0 then (0, 0) else spell e.x (if e.y = 0 then m else p)
  else (piece e.x e.y p m, piece (sx c - e.x) (sy c - e.y) p m)

private def writeY (c : GroupId) (e : Entry) (p r : ℕ) : Pair :=
  if c = 0 then if e.x = 0 then spell e.y r else if e.y = 0 then (0, 0)
    else counterpart (spell e.x p)
  else (piece e.y (e.z - 2) r p, piece (sy c - e.y) (sz c - (e.z - 2)) r p)

private def writeZ (c : GroupId) (e : Entry) (r m : ℕ) : Pair :=
  if c = 0 then if e.x = 0 then counterpart (spell e.y r) else if e.y = 0 then
    counterpart (spell e.x m) else (0, 0)
  else (piece (e.z - 2) e.x m r, piece (sz c - (e.z - 2)) (sx c - e.x) m r)

private abbrev Located (c : GroupId) (v : Pair) (s b o : ℕ) :=
  (c ≠ 0 → coarse v = s) ∧ label c v + o = b

private theorem write_labels : ∀ c i, let e := row c i; e.stock = 0 →
    (∀ m : Fin e.m, ∀ p : Fin e.p, Located c (writeX c e m p) (sx c) e.x 0) ∧
    (∀ p : Fin e.p, ∀ r : Fin e.r, Located c (writeY c e p r) (sy c) e.y 0) ∧
    (∀ r : Fin e.r, ∀ m : Fin e.m, Located c (writeZ c e r m) (sz c) e.z (offset c)) := by
  decide +kernel

private theorem write_links : ∀ c i, let e := row c i; e.stock = 0 →
    ∀ m m' : Fin e.m, ∀ p p' : Fin e.p, ∀ r r' : Fin e.r,
      Linked (writeX c e m p) (writeY c e p' r) (writeZ c e r' m') ↔
        m = m' ∧ p = p' ∧ r = r' := by
  decide +kernel

private def inventory : GroupId → ℕ := ![0, 378, 140, 140]

private theorem stock_labels : ∀ c i, let e := row c i; e.stock ≠ 0 →
    c = 0 ∧ e.x = sx e.stock ∧ e.y = sy e.stock ∧ e.z = sz e.stock ∧
    e.m = 1 ∧ e.p = 1 ∧ e.r = 1 ∧ weight c i = inventory e.stock := by
  decide +kernel

private theorem stock_full : ∀ c : GroupId, c ≠ 0 → ∃ i : Cell 0, (row 0 i).stock = c := by
  decide +kernel

private abbrev Stock (n : ℕ) := (c : GroupId) → Fin (inventory c * n) → Pair

private def Sized {n : ℕ} (s : Stock n) (b : GroupId → ℕ) :=
  ∀ c j, coarse (s c j) = b c

private def Together {n : ℕ} (s t u : Stock n) := ∀ c j, Linked (s c j) (t c j) (u c j)

private theorem nonzero_stock {n : ℕ} {c : GroupId} (j : Fin (inventory c * n)) : c ≠ 0 := by
  intro h
  subst c
  have := j.isLt
  simp [inventory] at this

private def cardAt {n : ℕ} (i : Places n) := row i.1 i.2.1

private abbrev Index (n : ℕ) (a : Lab) := (i : Places n) → Fin (a (cardAt i))

private def readStock {n : ℕ} (s : Stock n) (i : Places n) : Pair :=
  if h : (cardAt i).stock ≠ 0 then
    s (cardAt i).stock ⟨i.2.2.val, by
      have he := (stock_labels i.1 i.2.1 h).2.2.2.2.2.2.2
      change _ < inventory (row i.1 i.2.1).stock * n
      rw [← he]
      exact i.2.2.isLt⟩
  else (0, 0)

private theorem readStock_size {n : ℕ} {s : Stock n} {b : GroupId → ℕ} (hs : Sized s b)
    (i : Places n) (h : (cardAt i).stock ≠ 0) :
    coarse (readStock s i) = b (cardAt i).stock := by
  unfold readStock
  rw [dite_eq_left h]
  apply hs

private theorem readStock_links {n : ℕ} (s t u : Stock n) :
    (∀ i : Places n, (cardAt i).stock ≠ 0 → Linked (readStock s i) (readStock t i)
      (readStock u i)) ↔ Together s t u := by
  constructor
  · intro h c j
    obtain ⟨e, he⟩ := stock_full c (nonzero_stock j)
    have hc : (row 0 e).stock ≠ 0 := he.symm ▸ nonzero_stock j
    have hw : weight 0 e = inventory c := (stock_labels 0 e hc).2.2.2.2.2.2.2.trans
      (congrArg inventory he)
    let i : Places n := ⟨0, e, ⟨j.val, by rw [hw]; exact j.isLt⟩⟩
    have hh (x : Stock n) : readStock x i = x c j := by
      unfold readStock
      rw [dite_eq_left (show (cardAt i).stock ≠ 0 from hc)]
      have eq : (cardAt i).stock = c := he
      have aux {a b : GroupId} (hab : a = b) (r : Fin (inventory a * n))
          (v : Fin (inventory b * n)) (hr : r.val = v.val) : x a r = x b v := by
        subst b
        rw [Fin.ext hr]
      exact aux eq _ _ rfl
    simpa only [hh] using h i hc
  · intro h i hi
    unfold readStock
    rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
    apply h

private def emit {n : ℕ} {a b : Lab} (f : GroupId → Entry → ℕ → ℕ → Pair)
    (s : Stock n) (v : Index n a) (w : Index n b) (i : Places n) : Pair :=
  if (cardAt i).stock = 0 then f i.1 (cardAt i) (v i) (w i) else readStock s i

private theorem emitted_labels {n : ℕ} {s t u : Stock n} (hs : Sized s sx) (ht : Sized t sy)
    (hu : Sized u sz) (m m' : Index n Entry.m) (p p' : Index n Entry.p) (r r' : Index n Entry.r)
    (i : Places n) :
    Located i.1 (emit writeX s m p i) (sx i.1) (cardAt i).x 0 ∧
    Located i.1 (emit writeY t p' r i) (sy i.1) (cardAt i).y 0 ∧
    Located i.1 (emit writeZ u r' m' i) (sz i.1) (cardAt i).z (offset i.1) := by
  unfold emit
  split_ifs with h
  · obtain ⟨hx, hy, hz⟩ := write_labels i.1 i.2.1 h
    exact ⟨hx _ _, hy _ _, hz _ _⟩
  · obtain ⟨hc, hx, hy, hz, -⟩ := stock_labels i.1 i.2.1 h
    simp only [Located, label, offset, hc, ite_true, add_zero, readStock_size hs i h,
      readStock_size ht i h, readStock_size hu i h, cardAt, hx, hy, hz, ne_eq, not_true_eq_false,
      false_implies, true_and]

private theorem emitted_links {n : ℕ} (s t u : Stock n)
    (m m' : Index n Entry.m) (p p' : Index n Entry.p) (r r' : Index n Entry.r) :
    (∀ i, Linked (emit writeX s m p i) (emit writeY t p' r i) (emit writeZ u r' m' i)) ↔
      m = m' ∧ p = p' ∧ r = r' ∧ Together s t u := by
  have hlocal (i : Places n) :
      Linked (emit writeX s m p i) (emit writeY t p' r i) (emit writeZ u r' m' i) ↔
      m i = m' i ∧ p i = p' i ∧ r i = r' i ∧
        ((cardAt i).stock ≠ 0 → Linked (readStock s i) (readStock t i) (readStock u i)) := by
    unfold emit
    split_ifs with h
    · rw [show Linked (writeX i.1 (cardAt i) (m i) (p i)) (writeY i.1 (cardAt i) (p' i) (r i))
        (writeZ i.1 (cardAt i) (r' i) (m' i)) ↔ _ from
          write_links i.1 i.2.1 h (m i) (m' i) (p i) (p' i) (r i) (r' i)]
      simp [h]
      rfl
    · obtain ⟨_, _, _, _, hm, hp, hr, _⟩ := stock_labels i.1 i.2.1 h
      have eq {a : Lab} (ha : a (cardAt i) = 1) (v w : Index n a) : v i = w i :=
        Fin.ext (by have hv := (v i).isLt; have hw := (w i).isLt; omega)
      simp only [eq (a := Entry.m) hm m m', eq (a := Entry.p) hp p p', eq (a := Entry.r) hr r r',
        true_and]
      exact ⟨fun hv _ => hv, fun hv => hv h⟩
  rw [← readStock_links]
  simp only [hlocal, forall_and, ← funext_iff]

private abbrev Free (n : ℕ) := Slots n 0 → Pair

private def slotStock {n : ℕ} (c : GroupId) (j : Fin (inventory c * n)) : Slots n c :=
  let h : ∀ b : GroupId, b ≠ 0 → total b = inventory b := by decide +kernel
  Fintype.equivFinOfCardEq (α := Slots n c) (by
    rw [← h c (nonzero_stock j)]
    simp [Slots, total, sum_mul]) |>.symm <| j

private theorem slotStock_onto {n : ℕ} (c : GroupId) (hc : c ≠ 0) (a : Slots n c) :
    ∃ j : Fin (inventory c * n), slotStock c j = a := by
  have h : ∀ b : GroupId, b ≠ 0 → total b = inventory b := by decide +kernel
  let e : Slots n c ≃ Fin (inventory c * n) := Fintype.equivFinOfCardEq (by
    rw [← h c hc]
    simp [Slots, total, sum_mul])
  exact ⟨e a, e.symm_apply_apply _⟩

private def separate {n : ℕ} (v : Places n → Pair) : Stock n × Free n :=
  (fun c j => v ⟨c, slotStock c j⟩, fun j => v ⟨0, j⟩)

private theorem split_links {n : ℕ} (v w z : Places n → Pair) :
    (Together (separate v).1 (separate w).1 (separate z).1 ∧
      ∀ j, Linked ((separate v).2 j) ((separate w).2 j) ((separate z).2 j)) ↔
    ∀ i, Linked (v i) (w i) (z i) := by
  constructor
  · rintro ⟨h₁, h₂⟩ ⟨c, a⟩
    by_cases hc : c = 0
    · subst c
      exact h₂ _
    obtain ⟨j, rfl⟩ := slotStock_onto c hc a
    exact h₁ c j
  exact fun h => ⟨fun c j => h ⟨c, slotStock c j⟩, fun j => h ⟨0, j⟩⟩

private def shuffle {n : ℕ} (π : Deck n) : Equiv.Perm (Places n) := Equiv.sigmaCongrRight π

private def wire {n : ℕ} {a b : Lab} (f : GroupId → Entry → ℕ → ℕ → Pair)
    (π : Deck n) (s : Stock n) (v : Index n a) (w : Index n b) : Stock n × Free n :=
  separate fun i => emit f s v w (shuffle π i)

private theorem one_step {n t : ℕ} (P : Fin t → Deck n)
    (hm : ∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k)
    (i j k : Fin t) {a b c : Stock n} (ha : Sized a sx) (hb : Sized b sy) (hc : Sized c sz)
    (m m' : Index n Entry.m) (p p' : Index n Entry.p) (r r' : Index n Entry.r) :
    let x := wire writeX (P i) a m p
    let y := wire writeY (P j) b p' r
    let z := wire writeZ (P k) c r' m'
    Sized x.1 sx ∧ Sized y.1 sy ∧ Sized z.1 sz ∧
    ((Together x.1 y.1 z.1 ∧ ∀ l, Linked (x.2 l) (y.2 l) (z.2 l)) ↔
      i = j ∧ j = k ∧ m = m' ∧ p = p' ∧ r = r' ∧ Together a b c) := by
  let x := fun l => emit writeX a m p (shuffle (P i) l)
  let y := fun l => emit writeY b p' r (shuffle (P j) l)
  let z := fun l => emit writeZ c r' m' (shuffle (P k) l)
  have hl := emitted_labels ha hb hc m m' p p' r r'
  refine ⟨fun g v => (hl (shuffle (P i) ⟨g, slotStock g v⟩)).1.1 (nonzero_stock v),
    fun g v => (hl (shuffle (P j) ⟨g, slotStock g v⟩)).2.1.1 (nonzero_stock v),
    fun g v => (hl (shuffle (P k) ⟨g, slotStock g v⟩)).2.2.1 (nonzero_stock v), ?_⟩
  refine (split_links x y z).trans ?_
  have same : (∀ l, Linked (x l) (y l) (z l)) → i = j ∧ j = k := by
    intro h
    apply hm
    intro l
    have ex : label l.1 (x l) = (dealt (P i) l).x := (hl (shuffle (P i) l)).1.2
    have ey : label l.1 (y l) = (dealt (P j) l).y := (hl (shuffle (P j) l)).2.1.2
    have ez : label l.1 (z l) + offset l.1 = (dealt (P k) l).z := (hl (shuffle (P k) l)).2.2.2
    rw [← ex, ← ey, ← ez]
    exact linked_sum (h l) _
  by_cases hs : i = j ∧ j = k
  · obtain ⟨rfl, rfl⟩ := hs
    simp only [x, y, z, true_and]
    exact (Equiv.forall_congr_right (shuffle (P i)) (q := fun l =>
      Linked (emit writeX a m p l) (emit writeY b p' r l) (emit writeZ c r' m' l))).trans
      (emitted_links a b c m m' p p' r r')
  · exact iff_of_false (fun h => hs (same h)) (fun h => hs ⟨h.1, h.2.1⟩)

/-! ### Iterate the wiring, reusing the stock

At step zero, put one supported triple in every stock block. Each further step takes
the wires for the previous stock as its stock outputs. It needs just one new group
of free pairs. The result has `d` independent copy indices and three `d`-tuples of
matrix indices, and still uses only the original number of stock pairs.
-/

private def seedX : GroupId → Pair := ![(0, 0), (1, 0), (1, 0), (1, 1)]
private def seedY : GroupId → Pair := ![(0, 0), (0, 1), (1, 1), (1, 0)]
private def seedZ : GroupId → Pair := ![(0, 0), (1, 1), (0, 1), (0, 1)]

private theorem seeds : ∀ c : GroupId, c ≠ 0 → coarse (seedX c) = sx c ∧
    coarse (seedY c) = sy c ∧ coarse (seedZ c) = sz c ∧ Linked (seedX c) (seedY c) (seedZ c) := by
  decide +kernel

private abbrev Input (n d : ℕ) := Stock n × (Fin d → Free n)

private def Connected {n d : ℕ} (x y z : Input n d) :=
  Together x.1 y.1 z.1 ∧ ∀ l j, Linked (x.2 l j) (y.2 l j) (z.2 l j)

private def iterateWire {n t : ℕ} {a b : Lab} (P : Fin t → Deck n)
    (f : GroupId → Entry → ℕ → ℕ → Pair) (init : GroupId → Pair) :
    (d : ℕ) → (Fin d → Fin t) → (Fin d → Index n a) → (Fin d → Index n b) → Input n d
  | 0, _, _, _ => (fun c _ => init c, fun j => Fin.elim0 j)
  | d + 1, i, v, w =>
    let tail := iterateWire P f init d (Fin.tail i) (Fin.tail v) (Fin.tail w)
    let next := wire f (P (i 0)) tail.1 (v 0) (w 0)
    (next.1, Fin.cons next.2 tail.2)

private theorem head_tail {d : ℕ} {A : Type} (v w : Fin (d + 1) → A) :
    v = w ↔ v 0 = w 0 ∧ Fin.tail v = Fin.tail w := by
  rw [funext_iff, Fin.forall_fin_succ, funext_iff (f := Fin.tail v)]
  rfl

private theorem iterated {n t : ℕ} (P : Fin t → Deck n)
    (hm : ∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) (d : ℕ)
    (i j k : Fin d → Fin t) (m m' : Fin d → Index n Entry.m) (p p' : Fin d → Index n Entry.p)
    (r r' : Fin d → Index n Entry.r) :
    let x := iterateWire P writeX seedX d i m p
    let y := iterateWire P writeY seedY d j p' r
    let z := iterateWire P writeZ seedZ d k r' m'
    Sized x.1 sx ∧ Sized y.1 sy ∧ Sized z.1 sz ∧
    (Connected x y z ↔ i = j ∧ j = k ∧ m = m' ∧ p = p' ∧ r = r') := by
  induction d with
  | zero =>
    refine ⟨fun c v => (seeds c (nonzero_stock v)).1,
      fun c v => (seeds c (nonzero_stock v)).2.1, fun c v => (seeds c (nonzero_stock v)).2.2.1,
      fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ => ⟨fun c v => (seeds c (nonzero_stock v)).2.2.2, fun l => Fin.elim0 l⟩⟩
  | succ d ih =>
    obtain ⟨ha, hb, hc, htail⟩ := ih (Fin.tail i) (Fin.tail j) (Fin.tail k) (Fin.tail m)
      (Fin.tail m') (Fin.tail p) (Fin.tail p') (Fin.tail r) (Fin.tail r')
    obtain ⟨hx, hy, hz, he⟩ := one_step P hm (i 0) (j 0) (k 0) ha hb hc (m 0) (m' 0)
      (p 0) (p' 0) (r 0) (r' 0)
    refine ⟨hx, hy, hz, ?_⟩
    simp only [Connected, iterateWire, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← and_assoc, he, head_tail i j, head_tail j k, head_tail m m', head_tail p p',
      head_tail r r']
    unfold Connected at htail
    tauto

private abbrev Component (n d : ℕ) :=
  (Σ c : GroupId, Fin (inventory c * n)) ⊕ (Fin d × Slots n 0)

private def address (n d : ℕ) : Fin (inputLength n d) ≃ Component n d × Bool :=
  (Fintype.equivFinOfCardEq (by
    have hi : ∑ c, inventory c = 658 := by decide +kernel
    have ht : total 0 = 1470 := by decide +kernel
    have hs : Fintype.card (Slots n 0) = total 0 * n := by simp [Slots, total, sum_mul]
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_sigma, Fintype.card_fin, hs]
    simp only [Fintype.card_fin, ← sum_mul, hi, ht, inputLength]
    ring)).symm

private def readPair {n d : ℕ} (x : Input n d) : Component n d → Pair
  | .inl j => x.1 j.1 j.2
  | .inr j => x.2 j.1 j.2

private def flatten {n d : ℕ} (x : Input n d) (l : Fin (inputLength n d)) : Fin 7 :=
  let j := address n d l
  if j.2 then (readPair x j.1).2 else (readPair x j.1).1

private theorem all_accept {n d : ℕ} (x y z : Input n d) :
    (∀ l, Accept (flatten x l) (flatten y l) (flatten z l)) ↔ Connected x y z := by
  let test (j : Component n d × Bool) (w : Input n d) :=
    if j.2 then (readPair w j.1).2 else (readPair w j.1).1
  refine (Equiv.forall_congr_right (address n d)
    (q := fun j => Accept (test j x) (test j y) (test j z))).trans ?_
  constructor
  · intro h
    exact ⟨fun c i => ⟨h (.inl ⟨c, i⟩, false), h (.inl ⟨c, i⟩, true)⟩,
      fun l i => ⟨h (.inr (l, i), false), h (.inr (l, i), true)⟩⟩
  · rintro ⟨h₁, h₂⟩ ⟨⟨c, i⟩ | ⟨l, i⟩, b⟩
    · cases b
      · exact (h₁ c i).1
      · exact (h₁ c i).2
    · cases b
      · exact (h₂ l i).1
      · exact (h₂ l i).2

/-- Over any field, the Coppersmith–Winograd coefficient at `q = 5` is one for accepted triples
and zero otherwise. -/
public theorem cw_digit {F : Type u} [Field F] (x y z : Fin 7) :
    trilinearTensorCoefficients F _ _ _ (coppersmithWinogradTensor F 5 (by decide)) x y z =
      if Accept x y z then 1 else 0 := by
  have h : ∀ a b c : Fin 7,
      (if a = 0 ∧ b = c ∧ 0 < b.val ∧ b.val ≤ 5 then 1 else 0 : ℕ) +
      (if b = 0 ∧ a = c ∧ 0 < a.val ∧ a.val ≤ 5 then 1 else 0) +
      (if c = 0 ∧ a = b ∧ 0 < a.val ∧ a.val ≤ 5 then 1 else 0) +
      (if a = 0 ∧ b = 0 ∧ c = 6 then 1 else 0) +
      (if a = 0 ∧ b = 6 ∧ c = 0 then 1 else 0) +
      (if a = 6 ∧ b = 0 ∧ c = 0 then 1 else 0) = if Accept a b c then 1 else 0 := by
    decide +kernel
  rw [coppersmithWinogradTensor_coefficients]
  have hh := congrArg (Nat.cast : ℕ → F) (h x y z)
  push_cast at hh
  exact hh

open scoped Classical in
private theorem cw_input {F : Type u} [Field F] {n d : ℕ} (x y z : Input n d) :
    cwPow F 5 (by decide) (inputLength n d) (flatten x) (flatten y) (flatten z) =
      if Connected x y z then 1 else 0 := by
  unfold cwPow
  simp_rw [cw_digit]
  rw [Fintype.prod_boole]
  have h := all_accept x y z
  split_ifs <;> first | rfl | tauto

private theorem dimensions :
    board (fun c e => (row c e).m) = side ∧ board (fun c e => (row c e).p) = innerSize ∧
      board (fun c e => (row c e).r) = side := by decide +kernel

private def coordinate (n d : ℕ) (a : Lab) {b : ℕ} (h : board (fun c e => a (row c e)) = b) :
    Fin (b ^ (n * d)) ≃ (Fin d → Index n a) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    congr 1
    rw [Fintype.card_pi, ← h, ← board_prod (fun c => Equiv.refl (Slots n c))]
    exact prod_congr rfl fun i _ => Fintype.card_fin (a (cardAt i)))).symm

private theorem deck_restriction {F : Type u} [Field F] {n t : ℕ} (P : Fin t → Deck n)
    (hm : ∀ i j k, Compatible (P i) (P j) (P k) → i = j ∧ j = k) (d : ℕ) :
    Restricts (cwPow F 5 (by decide) (inputLength n d))
      (copies F (t ^ d) (side ^ (n * d)) (innerSize ^ (n * d)) (side ^ (n * d))) := by
  classical
  let e : Fin (t ^ d) ≃ (Fin d → Fin t) := (Fintype.equivFinOfCardEq (by simp)).symm
  let M := coordinate n d Entry.m dimensions.1
  let B := coordinate n d Entry.p dimensions.2.1
  let R := coordinate n d Entry.r dimensions.2.2
  refine ⟨fun a => flatten (iterateWire P writeX seedX d (e a.1) (M a.2.1) (B a.2.2)),
    fun b => flatten (iterateWire P writeY seedY d (e b.1) (B b.2.1) (R b.2.2)),
    fun c => flatten (iterateWire P writeZ seedZ d (e c.1) (R c.2.1) (M c.2.2)), ?_⟩
  rintro ⟨i, m, p⟩ ⟨j, p', r⟩ ⟨k, r', m'⟩
  simp only [cw_input, copies, matrixMultiplicationTensor]
  have h := (iterated P hm d (e i) (e j) (e k) (M m) (M m') (B p) (B p') (R r) (R r')).2.2.2
  simp only [EmbeddingLike.apply_eq_iff_eq] at h
  rw [← ite_and]
  exact if_congr (by rw [h]; tauto) rfl rfl

private theorem side_gt : 1 < side := by decide +kernel

private theorem inner_power : side ^ 11 ≤ innerSize ^ 35 := by decide +kernel

private theorem aspect_le : (side : ℝ) ^ ((31389 : ℝ) / 100000) ≤ innerSize := by
  have hs : (1 : ℝ) < side := by exact_mod_cast side_gt
  have hi : (side : ℝ) ^ (11 : ℕ) ≤ (innerSize : ℝ) ^ (35 : ℕ) := by exact_mod_cast inner_power
  apply le_of_pow_le_pow_left₀ (n := 35) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine le_trans ?_ hi
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hs.le (by norm_num)

-- The initial stock and the interpolation factor are negligible after repeated use.
private theorem stock_cost {A : ℝ} (hA : 1 < A) (n : ℕ) :
    ∃ d : ℕ, 0 < d ∧ 2 ≤ A ^ d ∧
      ((7 * inputLength n d + 1 : ℕ) : ℝ) * (7 : ℝ) ^ (1316 * n : ℕ) ≤ A ^ d := by
  let C : ℝ := (7 * (1316 * n + 2940 * n) + 1) * (7 : ℝ) ^ (1316 * n : ℕ)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hA
  have ht' := tendsto_pow_atTop_atTop_of_one_lt hA
  obtain ⟨d, hd, h₂, h₃⟩ := ((eventually_gt_atTop 0).and
    ((ht'.eventually (eventually_ge_atTop 2)).and
    ((ht.const_mul C).eventually (gt_mem_nhds (show C * 0 < 1 by simp))))).exists
  refine ⟨d, hd, h₂, ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCd : C * d ≤ A ^ d := by
    rw [pow_one, ← mul_div_assoc, div_lt_one (by positivity)] at h₃
    exact h₃.le
  refine le_trans ?_ hCd
  unfold C inputLength
  push_cast
  rw [mul_right_comm _ ((7 : ℝ) ^ (1316 * n : ℕ))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith

private theorem repeat_size (ε : ℝ) (hε : 0 < ε) {n t : ℕ} (hn : 0 < n)
    (he : Efficient (ε / 2) n t) :
    ∃ d : ℕ, 0 < d ∧ (2 : ℝ) ≤ ((side ^ (n * d) * side ^ (n * d) : ℕ) : ℝ) ^ ε ∧
      ((side ^ (n * d) : ℕ) : ℝ) ^ ((31389 : ℝ) / 100000) ≤ ↑(innerSize ^ (n * d) : ℕ) ∧
      (((7 * inputLength n d + 1) * (5 + 2) ^ inputLength n d : ℕ) : ℝ) ≤
        ((t ^ d : ℕ) : ℝ) * ((side ^ (n * d) * side ^ (n * d) : ℕ) : ℝ) ^ (1 + ε) := by
  set X : ℝ := (side : ℝ) ^ (2 * n : ℕ) with hX
  have hs : (1 : ℝ) < side := by exact_mod_cast side_gt
  have hx : 1 < X := one_lt_pow₀ hs (by omega)
  have hx0 : 0 < X := by linarith
  have hA : 1 < X ^ (ε / 2) := Real.one_lt_rpow hx (by positivity)
  obtain ⟨d, hd, h₂, h₃⟩ := stock_cost hA n
  have hmul : ((side ^ (n * d) * side ^ (n * d) : ℕ) : ℝ) = X ^ d := by
    push_cast
    rw [hX, ← pow_mul, ← pow_add, show n * d + n * d = 2 * n * d by ring]
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · rw [hmul, ← Real.rpow_natCast_mul hx0.le, mul_comm, Real.rpow_mul_natCast hx0.le]
    exact h₂.trans (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) _)
  · push_cast
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (↑(n * d) : ℝ),
      Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity) aspect_le _
  · change (7 : ℝ) ^ (2940 * n : ℕ) ≤ t * X ^ (1 + ε / 2) at he
    rw [hmul, Nat.cast_mul, Nat.cast_pow, show ((↑(5 + 2 : ℕ)) : ℝ) = 7 by norm_num,
      show inputLength n d = 1316 * n + 2940 * n * d by unfold inputLength; ring,
      pow_add, pow_mul _ (2940 * n) d, ← mul_assoc]
    have hh : (7 * (1316 * n + 2940 * n * d) + 1 : ℕ) = 7 * inputLength n d + 1 := by
      unfold inputLength
      ring
    rw [hh]
    refine (mul_le_mul h₃ (pow_le_pow_left₀ (by positivity) he d) (by positivity)
      (by positivity)).trans ?_
    rw [← mul_pow, ← Real.rpow_natCast_mul hx0.le, mul_comm (↑d : ℝ),
      Real.rpow_mul_natCast hx0.le, Nat.cast_pow, ← mul_pow, mul_left_comm,
      ← Real.rpow_add hx0, show ε / 2 + (1 + ε / 2) = 1 + ε by ring]

private theorem cw_laser {F : Type u} [Field F] (ε : ℝ) (hε : 0 < ε) :
    ∃ q N m p t : ℕ, ∃ hq : 0 < q, 0 < t ∧ (2 : ℝ) ≤ ((m * m : ℕ) : ℝ) ^ ε ∧
      (m : ℝ) ^ ((31389 : ℝ) / 100000) ≤ p ∧
      (((7 * N + 1) * (q + 2) ^ N : ℕ) : ℝ) ≤ t * ((m * m : ℕ) : ℝ) ^ (1 + ε) ∧
      Restricts (cwPow F q hq N) (copies F t m p m) := by
  obtain ⟨n, hn, t, ht, P, hm, hsize⟩ := table_matching (ε / 2) (by positivity)
  obtain ⟨d, -, h₂, h₃, h₄⟩ := repeat_size ε hε hn hsize
  exact ⟨5, inputLength n d, side ^ (n * d), innerSize ^ (n * d), t ^ d,
    by decide, pow_pos ht _, h₂, h₃, h₄, deck_restriction P hm d⟩

/-! ### Assembly -/

private theorem restrict_decomp {F : Type u} [Field F] {A B C A' B' C' : Type}
    {R : ℕ} {T : A → B → C → F} {S : A' → B' → C' → F}
    (hTS : Restricts T S) (terms : Fin R → RankOneTrilinearTerm F A B C)
    (hT : ∀ x y z, T x y z = ∑ i, (terms i).eval x y z) :
    ∃ terms' : Fin R → RankOneTrilinearTerm F A' B' C',
      ∀ a b c, S a b c = ∑ i, (terms' i).eval a b c := by
  obtain ⟨L, M, D, hS⟩ := hTS
  exact ⟨fun i => ⟨(terms i).left ∘ L, (terms i).middle ∘ M, (terms i).right ∘ D⟩,
    fun a b c => (hS a b c).trans (hT _ _ _)⟩

private theorem exists_batch {F : Type u} [Field F] [Infinite F] (ε : ℝ) (hε : 0 < ε) :
    ∃ m p t s : ℕ, 2 ≤ m * m ∧ 0 < t ∧
      (m : ℝ) ^ ((31389 : ℝ) / 100000) ≤ p ∧
      (s : ℝ) ≤ ((m * m : ℕ) : ℝ) ^ (1 + ε) ∧ Batch F m p m t s := by
  classical
  obtain ⟨q, N, m, p, t, hq, ht, h2, hp, hR, hres⟩ :=
    cw_laser (F := F) (ε / 2) (by positivity)
  obtain ⟨terms, hterms⟩ := cw_power_decomposition (F := F) q hq N
  obtain ⟨terms', hterms'⟩ := restrict_decomp hres terms hterms
  set X : ℝ := ((m * m : ℕ) : ℝ) with hX
  have hmn : 2 ≤ m * m := by
    by_contra hlt
    have hle : X ≤ 1 := by rw [hX]; exact_mod_cast (by omega : m * m ≤ 1)
    have : X ^ (ε / 2) ≤ 1 := Real.rpow_le_one (by positivity) hle (by positivity)
    linarith
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast (by omega : 1 ≤ m * m)
  let s := (7 * N + 1) * (q + 2) ^ N / t + 1
  have key (R : ℕ) : R ≤ (R / t + 1) * t := by
    have := Nat.lt_div_mul_add (a := R) ht
    rw [Nat.add_mul, one_mul]
    omega
  have hst : (7 * N + 1) * (q + 2) ^ N ≤ s * t := key _
  refine ⟨m, p, t, s, hmn, ht, hp, ?_, ?_⟩
  · have hdiv : (((7 * N + 1) * (q + 2) ^ N / t : ℕ) : ℝ) ≤ X ^ (1 + ε / 2) := by
      refine (Nat.cast_div_le).trans ?_
      rw [div_le_iff₀ (by exact_mod_cast ht)]
      linarith
    have hone : 1 ≤ X ^ (1 + ε / 2) := Real.one_le_rpow hX1 (by positivity)
    calc (s : ℝ) = (((7 * N + 1) * (q + 2) ^ N / t : ℕ) : ℝ) + 1 := by push_cast [s]; rfl
      _ ≤ 2 * X ^ (1 + ε / 2) := by linarith
      _ ≤ X ^ (ε / 2) * X ^ (1 + ε / 2) := by gcongr
      _ = X ^ (1 + ε) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin ((7 * N + 1) * (q + 2) ^ N)) ≤ Fintype.card (Fin s × Fin t) by
        simpa using hst)
    let z : RankOneTrilinearTerm F (Fin t × (Fin m × Fin p)) (Fin t × (Fin p × Fin m))
      (Fin t × (Fin m × Fin m)) := ⟨0, 0, 0⟩
    refine ⟨Function.extend f terms' (fun _ => z), ?_⟩
    intro i j k a b c
    rw [show (if i = j ∧ j = k then matrixMultiplicationTensor F m p m a b c else 0) =
      copies F t m p m (i, a) (j, b) (k, c) from rfl, hterms']
    apply Fintype.sum_of_injective f f.injective
    · intro r hr
      rw [Function.extend_apply' _ _ _ hr]
      simp [z, RankOneTrilinearTerm.eval]
    · intro r
      rw [f.injective.extend_apply]

private theorem pow_rpow_swap (x : ℝ) (hx : 0 ≤ x) (d : ℕ) (z : ℝ) :
    (x ^ d) ^ z = (x ^ z) ^ d := by
  rw [← Real.rpow_natCast_mul hx, ← Real.rpow_mul_natCast hx, mul_comm]

private theorem exists_block {F : Type u} [Field F] [Infinite F] (ε : ℝ) (hε : 0 < ε) :
    ∃ b r R : ℕ, 2 ≤ b ∧ (b : ℝ) ^ ((31389 : ℝ) / 100000) ≤ r ∧
      (R : ℝ) ≤ (b : ℝ) ^ (2 + ε) ∧ Decomp F b r b R := by
  obtain ⟨m, p, t, s, hmn, ht, hp, hs, hB⟩ := exists_batch (F := F) (ε / 4) (by positivity)
  have hm : 2 ≤ m := by nlinarith
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hm0 : (0 : ℝ) < m := by linarith
  have hgrow : 1 < (m : ℝ) ^ (ε / 2) := Real.one_lt_rpow hm' (by positivity)
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (t : ℝ) hgrow
  have hdt : (t : ℝ) ≤ ((m : ℝ) ^ (ε / 2)) ^ (d + 1) :=
    hd.le.trans (pow_le_pow_right₀ hgrow.le (by omega))
  refine ⟨m ^ (d + 1), p ^ (d + 1), s ^ (d + 1) * t, hm.trans (Nat.le_self_pow (by omega) _),
    ?_, ?_, iterate_batch ht hB _⟩
  · rw [Nat.cast_pow, Nat.cast_pow, pow_rpow_swap _ hm0.le]
    exact pow_le_pow_left₀ (by positivity) hp _
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_rpow_swap _ hm0.le]
    rw [Nat.cast_mul, ← sq] at hs
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs _) hdt (by positivity)
      (by positivity)).trans ?_
    rw [← mul_pow, ← Real.rpow_natCast_mul hm0.le, ← Real.rpow_add hm0]
    push_cast
    rw [show (2 : ℝ) * (1 + ε / 4) + ε / 2 = 2 + ε by ring]

private theorem admissible {F : Type u} [Field F] [Infinite F] :
    HasRectangularCircuitExponent F ((31389 : ℝ) / 100000) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨b, r, R, hb, hr, hR, terms, ht⟩ := exists_block (F := F) (ε / 2) (by positivity)
  have hr0 : 0 < r := by
    have hpos : (0 : ℝ) < (b : ℝ) ^ ((31389 : ℝ) / 100000) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < b)) _
    exact_mod_cast hpos.trans_le hr
  have hbr : b * r ≤ R := decomposition_input_lower terms ht ⟨0, by omega⟩
  have hbb : b * b ≤ R := decomposition_output_lower terms ht ⟨0, hr0⟩
  obtain ⟨D, hD, hd⟩ := bound_from_decomposition b r R _ (2 + ε / 2) (ε / 2) (by norm_num)
    (by positivity) (by positivity) hb hbr hbb hr hR terms ht
  refine ⟨D, hD, 1, le_rfl, fun n hn => ?_⟩
  obtain ⟨c, hc, hs⟩ := hd n hn
  exact ⟨c, hc, by rwa [show 2 + ε / 2 + ε / 2 = 2 + ε by ring] at hs⟩

end LeGallUrrutia

/-- **Le Gall–Urrutia bound on the dual exponent.** For every field $F$, the dual matrix
multiplication exponent $\alpha(F)$ of the arithmetic-circuit model satisfies
$\alpha(F) \ge 0.31389$.

Source: C15b/LGU2018 Section 1.2, the fourth-power lower bound is weak. -/
public theorem leGallUrrutia2018Lower :
    ∀ (F : Type u) [Field F], ENNReal.ofReal ((31389 : ℝ) / 100000) ≤ dualCircuitExponent F := by
  intro F _
  have h : HasRectangularCircuitExponent F ((31389 : ℝ) / 100000) 2 :=
    circuit_admissible_of_common_field F (LeGallUrrutia.admissible (F := AlgebraicClosure F))
  apply le_dualCircuitExponent F (by norm_num)
  refine le_antisymm ?_ (two_le_rectangularCircuitExponent F _)
  simpa using rectangularCircuitExponent_le_of_admissible F h

end

end Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted
