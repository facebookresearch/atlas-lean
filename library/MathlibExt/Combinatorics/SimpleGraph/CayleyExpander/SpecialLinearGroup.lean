/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.CayleyExpander.SymmFamily
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathlibExt.GroupTheory.PropertyT.FinitePlaneRelative
import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.FinThreeBoundedGeneration
import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.TransvectionRelations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A uniform two-sided spectral gap for the elementary generators of `SL₃(ZMod p)`

`elementaryFamily p` is the family of the twelve elementary transvections `E_ij(±1)`, `i ≠ j`,
in `SL₃(ZMod p)`. `hasBound_elementaryFamily`: for every prime `p` its adjacency operator
satisfies `‖op f‖ ≤ (12 - elementarySpectralGap) ‖f‖` for every real `f` with `∑ g, f g = 0`,
where `elementarySpectralGap > 0` does not depend on `p`. This is the finite form of Kazhdan's
property (T) for `SL₃(ℤ)` that makes the Cayley graphs of `SL₃(ZMod p)` an expander family,
after G. A. Margulis (1973) (not read; unverified).

* Upper side: a mean-zero `f` is moved by at least `ε₀ ‖f‖`, `ε₀ = 1 / 1160000`, by some
  generator. Otherwise relative property (T) for the column subgroups `E_ik(x) E_jk(y)`
  (`MathlibExt.GroupTheory.PropertyT.sq_norm_toLp_leftTranslate_sub_le_of_almost_invariant`)
  bounds the displacement by every elementary transvection by `‖f‖ / 100`, so by bounded
  generation (`Matrix.SpecialLinearGroup.exists_list_transvectionStruct_prod_eq_fin_three`, at most
  `17` factors) every element moves `f` by at most `17 ‖f‖ / 100`; but on average over the group
  `‖leftTranslate g f - f‖² = 2 ‖f‖²`.
* Lower side: for every `f` some generator `s` has `‖leftTranslate s f + f‖ ≥ (2 / 5) ‖f‖`. If every
  generator nearly negates `f`, products of two generators nearly fix it; the commutator relation
  `E_01(1) E_12(1) E_01(-1) E_12(-1) = E_02(1)` writes the generator `E_02(1)` as a product of two
  such pairs.

## References

* G. A. Margulis, *Explicit constructions of concentrators*, Problems Inform. Transmission 9
  (1973), 325–332 (not read; unverified).
* Y. Shalom, *Bounded generation and Kazhdan's property (T)*, Publ. Math. IHÉS 90 (1999),
  145–168 (not read; unverified).
* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press
  (2008), Section 4.2 (not read; unverified).
-/

namespace MathlibExt.Combinatorics.CayleyExpander

open Finset Matrix Matrix.SpecialLinearGroup MathlibExt.GroupTheory.PropertyT

/-- **Labels of the elementary transvections.** The set of pairs $(b, (i, j))$ of a Boolean value
$b \in \{\mathrm{true}, \mathrm{false}\}$ and an ordered pair $(i, j)$ of distinct indices in
$\{0, 1, 2\}$.

Source: defined here. -/
abbrev ElementaryLabel : Type :=
  Bool × {x : Fin 3 × Fin 3 // x.1 ≠ x.2}

theorem card_elementaryLabel : Fintype.card ElementaryLabel = 12 := by
  rfl

variable (p : ℕ)

/-- **Elementary transvections of $\mathrm{SL}_3(\mathbb{Z}/p\mathbb{Z})$.** For $p \in \mathbb{N}$,
the symmetric family of elements of $\mathrm{SL}_3(\mathbb{Z}/p\mathbb{Z})$ indexed by the pairs
$(b, (i, j))$ of a Boolean value $b$ and an ordered pair of distinct indices
$i, j \in \{0, 1, 2\}$, in which $(\mathrm{true}, (i, j))$ carries $E_{ij}(1)$ and
$(\mathrm{false}, (i, j))$ carries $E_{ij}(-1)$, with involution
$(b, (i, j)) \mapsto (\lnot b, (i, j))$. Here $E_{ij}(t)$ is the identity matrix with $t$ added
in position $(i, j)$, and $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$.

Source: defined here. -/
noncomputable def elementaryFamily :
    SymmFamily (SpecialLinearGroup (Fin 3) (ZMod p)) ElementaryLabel where
  gen x := transvection x.2.2 (if x.1 then 1 else -1)
  inv x := (!x.1, x.2)
  inv_inv x := by simp
  inv_ne x h := by
    obtain ⟨b, y⟩ := x
    cases b <;> simp at h
  gen_inv x := by
    obtain ⟨b, ⟨⟨i, j⟩, hij⟩⟩ := x
    cases b <;> simp [transvection_inv]

variable {p}

theorem elementaryFamily_gen_true {i j : Fin 3} (h : i ≠ j) :
    (elementaryFamily p).gen (true, ⟨(i, j), h⟩) = transvection h 1 :=
  rfl

theorem elementaryFamily_gen_false {i j : Fin 3} (h : i ≠ j) :
    (elementaryFamily p).gen (false, ⟨(i, j), h⟩) = transvection h (-1) :=
  rfl

section Real

variable {G : Type*} [Group G] [Fintype G]

private theorem sum_leftTranslate_mul_eq_sub (s : G) (f : G → ℝ) :
    ∑ g, f (s * g) * f g =
      ‖WithLp.toLp 2 f‖ ^ 2 - ‖WithLp.toLp 2 (leftTranslate s f - f)‖ ^ 2 / 2 := by
  have h1 : ‖WithLp.toLp 2 (leftTranslate s f)‖ ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 := by
    rw [norm_toLp_leftTranslate]
  rw [sq_norm_toLp_eq_sum_sq, sq_norm_toLp_eq_sum_sq] at h1
  rw [sq_norm_toLp_eq_sum_sq, sq_norm_toLp_eq_sum_sq]
  simp only [Pi.sub_apply, leftTranslate_apply] at h1 ⊢
  have : ∑ g, (f (s * g) - f g) ^ 2 =
      ∑ g, f (s * g) ^ 2 - 2 * ∑ g, f (s * g) * f g + ∑ g, f g ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [this, h1]
  ring

private theorem sum_leftTranslate_mul_eq_add (s : G) (f : G → ℝ) :
    ∑ g, f (s * g) * f g =
      ‖WithLp.toLp 2 (leftTranslate s f + f)‖ ^ 2 / 2 - ‖WithLp.toLp 2 f‖ ^ 2 := by
  have h1 : ‖WithLp.toLp 2 (leftTranslate s f)‖ ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 := by
    rw [norm_toLp_leftTranslate]
  rw [sq_norm_toLp_eq_sum_sq, sq_norm_toLp_eq_sum_sq] at h1
  rw [sq_norm_toLp_eq_sum_sq, sq_norm_toLp_eq_sum_sq]
  simp only [Pi.add_apply, leftTranslate_apply] at h1 ⊢
  have : ∑ g, (f (s * g) + f g) ^ 2 =
      ∑ g, f (s * g) ^ 2 + 2 * ∑ g, f (s * g) * f g + ∑ g, f g ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [this, h1]
  ring

/-- On average over the group, the squared displacement of a mean-zero `f` is `2 ‖f‖ ^ 2`. -/
private theorem sum_sq_norm_toLp_leftTranslate_sub {f : G → ℝ} (hf : ∑ g, f g = 0) :
    ∑ g, ‖WithLp.toLp 2 (leftTranslate g f - f)‖ ^ 2 =
      2 * Fintype.card G * ‖WithLp.toLp 2 f‖ ^ 2 := by
  have h : ∀ g, ‖WithLp.toLp 2 (leftTranslate g f - f)‖ ^ 2 =
      2 * ‖WithLp.toLp 2 f‖ ^ 2 - 2 * ∑ h, f (g * h) * f h := by
    intro g
    rw [sum_leftTranslate_mul_eq_sub]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : ∑ g : G, 2 * ∑ h, f (g * h) * f h = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ h : G, ∑ g, f (g * h) * f h = 0 := by
      intro h
      rw [← Finset.sum_mul]
      have : ∑ g, f (g * h) = ∑ g, f g := Equiv.sum_comp (Equiv.mulRight h) f
      rw [this, hf, zero_mul]
    simp [this]
  rw [this]
  ring

private theorem norm_toLp_leftTranslate_mul_sub_le_add (a b : G) (f : G → ℝ) :
    ‖WithLp.toLp 2 (leftTranslate (a * b) f - f)‖ ≤
      ‖WithLp.toLp 2 (leftTranslate a f + f)‖ + ‖WithLp.toLp 2 (leftTranslate b f + f)‖ := by
  have : leftTranslate (a * b) f - f = leftTranslate b (leftTranslate a f + f) -
      (leftTranslate b f + f) := by
    rw [leftTranslate_mul, leftTranslate_add]
    abel
  rw [this, WithLp.toLp_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_toLp_leftTranslate]

end Real

/-! ### The two sides of the gap -/

variable [Fact p.Prime]

/-- The constant of the upper side, chosen so that `116 ε₀ = 1 / 100²`. -/
private noncomputable def ε₀ : ℝ :=
  1 / 1160000

private theorem exists_third : ∀ a b : Fin 3, ∃ m, m ≠ a ∧ m ≠ b := by
  decide

/-- Elementary transvections move a function that every generator moves by at most `ε₀ ‖f‖` by
at most `‖f‖ / 100`. -/
private theorem norm_toLp_leftTranslate_transvection_sub_le
    (f : SpecialLinearGroup (Fin 3) (ZMod p) → ℝ)
    (hgen : ∀ x, ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f - f)‖ ≤
      ε₀ * ‖WithLp.toLp 2 f‖) {a b : Fin 3} (hab : a ≠ b) (c : ZMod p) :
    ‖WithLp.toLp 2 (leftTranslate (transvection hab c) f - f)‖ ≤ ‖WithLp.toLp 2 f‖ / 100 := by
  obtain ⟨m, hma, hmb⟩ := exists_third a b
  have ham : a ≠ m := Ne.symm hma
  set F : SpecialLinearGroup (Fin 3) (ZMod p) → ℂ := fun g => (f g : ℂ)
  have hcx : ∀ s : SpecialLinearGroup (Fin 3) (ZMod p),
      ‖WithLp.toLp 2 (leftTranslate s F - F)‖ = ‖WithLp.toLp 2 (leftTranslate s f - f)‖ := by
    intro s
    simp [PiLp.norm_eq_of_L2, F, ← Complex.ofReal_sub, Complex.norm_real]
  have hF : ‖WithLp.toLp 2 F‖ = ‖WithLp.toLp 2 f‖ := by
    simp [PiLp.norm_eq_of_L2, F, Complex.norm_real]
  have g1 := hgen (true, ⟨(a, b), hab⟩)
  have g2 := hgen (true, ⟨(m, b), hmb⟩)
  have g3 := hgen (true, ⟨(a, m), ham⟩)
  have g4 := hgen (true, ⟨(m, a), hma⟩)
  simp only [elementaryFamily_gen_true] at g1 g2 g3 g4
  have hε0 : (0 : ℝ) ≤ ε₀ := by norm_num [ε₀]
  have hε1 : ε₀ ≤ 1 := by norm_num [ε₀]
  have ht₁ : ∀ v, transvection ham (1 : ZMod p) * columnTransvection hab hmb v =
      columnTransvection hab hmb (planeTransvecFst v) * transvection ham 1 := fun v => by
    simpa [planeTransvecFst] using transvection_mul_columnTransvection ham hab hmb 1 v
  have ht₂ : ∀ v, transvection hma (1 : ZMod p) * columnTransvection hab hmb v =
      columnTransvection hab hmb (planeTransvecSnd v) * transvection hma 1 := fun v => by
    simpa [planeTransvecSnd] using transvection_mul_columnTransvection_swap ham hab hmb 1 v
  have e1 : ‖WithLp.toLp 2 (leftTranslate (columnTransvection hab hmb (1, 0)) F - F)‖ ≤
      ε₀ * ‖WithLp.toLp 2 F‖ := by
    rw [columnTransvection_fst, hcx, hF]; exact g1
  have e2 : ‖WithLp.toLp 2 (leftTranslate (columnTransvection hab hmb (0, 1)) F - F)‖ ≤
      ε₀ * ‖WithLp.toLp 2 F‖ := by
    rw [columnTransvection_snd, hcx, hF]; exact g2
  have e3 : ‖WithLp.toLp 2 (leftTranslate (transvection ham 1) F - F)‖ ≤
      ε₀ * ‖WithLp.toLp 2 F‖ := by rw [hcx, hF]; exact g3
  have e4 : ‖WithLp.toLp 2 (leftTranslate (transvection hma 1) F - F)‖ ≤
      ε₀ * ‖WithLp.toLp 2 F‖ := by rw [hcx, hF]; exact g4
  have key := sq_norm_toLp_leftTranslate_sub_le_of_almost_invariant
    (columnTransvection hab hmb) (columnTransvection_add hab hmb) (transvection ham 1)
    (transvection hma 1) ht₁ ht₂ F hε0 hε1 e1 e2 e3 e4 (c, 0)
  rw [columnTransvection_fst, hcx, hF] at key
  have : 116 * ε₀ * ‖WithLp.toLp 2 f‖ ^ 2 = (‖WithLp.toLp 2 f‖ / 100) ^ 2 := by
    norm_num [ε₀]; ring
  rw [this] at key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (by norm_num))
    two_ne_zero).mp key

/-- **Upper side.** A mean-zero real function is moved by at least `ε₀ ‖f‖` by some
generator. -/
private theorem exists_gen_far {f : SpecialLinearGroup (Fin 3) (ZMod p) → ℝ}
    (hf : ∑ g, f g = 0) :
    ∃ x, ε₀ * ‖WithLp.toLp 2 f‖ ≤
      ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f - f)‖ := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hgen : ∀ x, ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f - f)‖ ≤
      ε₀ * ‖WithLp.toLp 2 f‖ := fun x => (hcon x).le
  have hall : ∀ g, ‖WithLp.toLp 2 (leftTranslate g f - f)‖ ≤ 17 * (‖WithLp.toLp 2 f‖ / 100) := by
    intro g
    obtain ⟨l, hlen, rfl⟩ := exists_list_transvectionStruct_prod_eq_fin_three g
    refine (norm_toLp_leftTranslate_list_prod_sub_le _ f).trans ?_
    have : ∀ y ∈ l.map TransvectionStruct.toSpecialLinearGroup,
        ‖WithLp.toLp 2 (leftTranslate y f - f)‖ ≤ ‖WithLp.toLp 2 f‖ / 100 := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      exact norm_toLp_leftTranslate_transvection_sub_le f hgen t.hij t.c
    calc ((l.map TransvectionStruct.toSpecialLinearGroup).map
          fun s => ‖WithLp.toLp 2 (leftTranslate s f - f)‖).sum
        ≤ ((l.map TransvectionStruct.toSpecialLinearGroup).map
          fun _ => ‖WithLp.toLp 2 f‖ / 100).sum :=
          List.sum_le_sum fun y hy => this y hy
      _ = l.length * (‖WithLp.toLp 2 f‖ / 100) := by simp [Function.comp_def]
      _ ≤ 17 * (‖WithLp.toLp 2 f‖ / 100) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen)
            (div_nonneg (norm_nonneg _) (by norm_num))
  have hsum := sum_sq_norm_toLp_leftTranslate_sub hf
  have hle : ∑ g, ‖WithLp.toLp 2 (leftTranslate g f - f)‖ ^ 2 ≤
      ∑ _g : SpecialLinearGroup (Fin 3) (ZMod p), (17 * (‖WithLp.toLp 2 f‖ / 100)) ^ 2 :=
    Finset.sum_le_sum fun g _ => pow_le_pow_left₀ (norm_nonneg _) (hall g) 2
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  have hG : (0 : ℝ) < Fintype.card (SpecialLinearGroup (Fin 3) (ZMod p)) := by
    exact_mod_cast Fintype.card_pos
  have h0 : ‖WithLp.toLp 2 f‖ = 0 := by
    have : ‖WithLp.toLp 2 f‖ ^ 2 ≤ 0 := by nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 f), sq_nonneg ‖WithLp.toLp 2 f‖]
  have := hcon (true, ⟨(0, 1), by decide⟩)
  rw [h0, mul_zero] at this
  linarith [norm_nonneg (WithLp.toLp 2
    (leftTranslate ((elementaryFamily p).gen (true, ⟨(0, 1), by decide⟩)) f - f))]

/-- **Lower side.** For every real `f`, some generator `s` has
`(2 / 5) ‖f‖ ≤ ‖leftTranslate s f + f‖`. -/
private theorem exists_gen_antifar (f : SpecialLinearGroup (Fin 3) (ZMod p) → ℝ) :
    ∃ x, 2 / 5 * ‖WithLp.toLp 2 f‖ ≤
      ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f + f)‖ := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have a1 := hcon (true, ⟨(0, 1), h01⟩)
  have a2 := hcon (true, ⟨(1, 2), h12⟩)
  have a3 := hcon (false, ⟨(0, 1), h01⟩)
  have a4 := hcon (false, ⟨(1, 2), h12⟩)
  have a5 := hcon (true, ⟨(0, 2), h02⟩)
  simp only [elementaryFamily_gen_true, elementaryFamily_gen_false] at a1 a2 a3 a4 a5
  have p1 := norm_toLp_leftTranslate_mul_sub_le_add (transvection h01 (1 : ZMod p))
    (transvection h12 1) f
  have p2 := norm_toLp_leftTranslate_mul_sub_le_add (transvection h01 (-1 : ZMod p))
    (transvection h12 (-1)) f
  have p3 := norm_toLp_leftTranslate_mul_sub_le (transvection h01 (1 : ZMod p) *
    transvection h12 1) (transvection h01 (-1) * transvection h12 (-1)) f
  rw [← mul_assoc, transvection_commutator h01 h12 h02, mul_one] at p3
  set E := transvection h02 (1 : ZMod p)
  have htwo : 2 * ‖WithLp.toLp 2 f‖ ≤ ‖WithLp.toLp 2 (leftTranslate E f + f)‖ +
      ‖WithLp.toLp 2 (leftTranslate E f - f)‖ := by
    have : WithLp.toLp 2 ((2 : ℝ) • f) = WithLp.toLp 2 (leftTranslate E f + f) -
        WithLp.toLp 2 (leftTranslate E f - f) := by
      rw [← WithLp.toLp_sub, two_smul]
      congr 1
      abel
    have h := norm_sub_le (WithLp.toLp 2 (leftTranslate E f + f))
      (WithLp.toLp 2 (leftTranslate E f - f))
    rw [← this, WithLp.toLp_smul, norm_smul] at h
    simpa using h
  have := norm_nonneg (WithLp.toLp 2 f)
  linarith

/-- **A constant for the uniform spectral gap.** The real number $c = (1/1160000)^2 / 2$.

Source: defined here. -/
noncomputable def elementarySpectralGap : ℝ :=
  (1 / 1160000) ^ 2 / 2

theorem elementarySpectralGap_pos : 0 < elementarySpectralGap := by
  norm_num [elementarySpectralGap]

theorem elementarySpectralGap_lt_twelve : elementarySpectralGap < 12 := by
  norm_num [elementarySpectralGap]

/-- **Uniform spectral gap for the elementary transvections of $\mathrm{SL}_3(\mathbb{F}_p)$.** Let
$p$ be a prime and $c = (1/1160000)^2 / 2$. The symmetric family of the twelve elementary
transvections $E_{ij}(\pm 1)$, $i \ne j$ in $\{0, 1, 2\}$, of $\mathrm{SL}_3(\mathbb{F}_p)$,
where $E_{ij}(t)$ is the identity matrix with $t$ added in position $(i, j)$, has operator bound
$12 - c$: for every $f : \mathrm{SL}_3(\mathbb{F}_p) \to \mathbb{R}$ with
$\sum_{g} f(g) = 0$,

$$\Bigl\lVert g \mapsto \sum_{i \ne j} \bigl(f(E_{ij}(1)\, g) + f(E_{ij}(-1)\, g)\bigr)
\Bigr\rVert \le (12 - c) \lVert f \rVert,$$

where $\lVert \cdot \rVert$ is the Euclidean norm of functions on $\mathrm{SL}_3(\mathbb{F}_p)$. -/
theorem hasBound_elementaryFamily :
    (elementaryFamily p).HasBound (12 - elementarySpectralGap) := by
  have hc := elementarySpectralGap_lt_twelve
  refine (elementaryFamily p).hasBound_of_abs_inner_le (by linarith) fun f hf => ?_
  have hsum : ∑ g, (elementaryFamily p).op f g * f g =
      ∑ x, ∑ g, f ((elementaryFamily p).gen x * g) * f g := by
    simp only [SymmFamily.op, Finset.sum_mul]
    exact Finset.sum_comm
  have hcard : (Fintype.card ElementaryLabel : ℝ) = 12 := by rw [card_elementaryLabel]; norm_num
  rw [abs_le]
  constructor
  · -- lower bound
    obtain ⟨x₀, hx₀⟩ := exists_gen_antifar f
    have hfx : ∀ x, ∑ g, f ((elementaryFamily p).gen x * g) * f g =
        ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f + f)‖ ^ 2 / 2 -
          ‖WithLp.toLp 2 f‖ ^ 2 :=
      fun x => sum_leftTranslate_mul_eq_add _ f
    rw [hsum]
    simp only [hfx]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hone : ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x₀) f + f)‖ ^ 2 / 2 ≤
        ∑ x, ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f + f)‖ ^ 2 / 2 :=
      Finset.single_le_sum (f := fun x =>
        ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f + f)‖ ^ 2 / 2)
        (fun x _ => by positivity) (Finset.mem_univ x₀)
    have hsq : (2 / 5 * ‖WithLp.toLp 2 f‖) ^ 2 ≤
        ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x₀) f + f)‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg _)) hx₀ 2
    have : elementarySpectralGap ≤ 2 / 25 := by norm_num [elementarySpectralGap]
    nlinarith [sq_nonneg ‖WithLp.toLp 2 f‖]
  · -- upper bound
    obtain ⟨x₀, hx₀⟩ := exists_gen_far hf
    have hfx : ∀ x, ∑ g, f ((elementaryFamily p).gen x * g) * f g =
        ‖WithLp.toLp 2 f‖ ^ 2 -
          ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f - f)‖ ^ 2 / 2 :=
      fun x => sum_leftTranslate_mul_eq_sub _ f
    rw [hsum]
    simp only [hfx]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hone : ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x₀) f - f)‖ ^ 2 / 2 ≤
        ∑ x, ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f - f)‖ ^ 2 / 2 :=
      Finset.single_le_sum (f := fun x =>
        ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x) f - f)‖ ^ 2 / 2)
        (fun x _ => by positivity) (Finset.mem_univ x₀)
    have hsq : (ε₀ * ‖WithLp.toLp 2 f‖) ^ 2 ≤
        ‖WithLp.toLp 2 (leftTranslate ((elementaryFamily p).gen x₀) f - f)‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num [ε₀]) (norm_nonneg _)) hx₀ 2
    have : elementarySpectralGap * ‖WithLp.toLp 2 f‖ ^ 2 = (ε₀ * ‖WithLp.toLp 2 f‖) ^ 2 / 2 := by
      simp only [elementarySpectralGap, ε₀]; ring
    nlinarith [sq_nonneg ‖WithLp.toLp 2 f‖]

end MathlibExt.Combinatorics.CayleyExpander

end
