/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustSign
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustFp
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.BoxIntegral.UnitPartition

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace RealPart

open MvPolynomial PrimitiveLimit Jets Finset Set Filter

variable {d n : ℕ}

private lemma value_eq_valAt (a : Space d n) (x : Fin (n + 1) → ℝ) :
    value d n a x = valAt a x := by
  simp [value, valAt, poly, eval_monomial, Finsupp.prod]

private lemma linePoly (a : Space d n) : FanoSign.LinePoly (value d n a) := by
  intro y i
  refine ⟨line a (Function.update y i 0) i, fun t => ?_⟩
  rw [line_eval, value_eq_valAt]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-- Scaling the real point by `c` scales the value of the degree-`d` form by `c^d`. -/
lemma value_smul (a : Space d n) (c : ℝ) (x : Fin (n + 1) → ℝ) :
    value d n a (c • x) = c ^ d * value d n a x := by
  rw [value_eq_valAt, value_eq_valAt, Medium.valAt_smul]

/-- For fixed real coefficients, the value of the form is continuous in the point. -/
lemma value_cont' (a : Space d n) : Continuous (value d n a) :=
  (value_cont d n).comp (continuous_const.prodMk continuous_id)

private lemma value_add (a b : Space d n) (x : Fin (n + 1) → ℝ) :
    value d n (a + b) x = value d n a x + value d n b x := by
  simp only [value, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scaling the real coefficients by `c` scales the value of the form by `c`. -/
lemma value_smul_coef (c : ℝ) (a : Space d n) (x : Fin (n + 1) → ℝ) :
    value d n (c • a) x = c * value d n a x := by
  simp only [value, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma eq_zero_of_value (a : Space d n) (h : ∀ x, value d n a x = 0) : a = 0 := by
  classical
  have hp : poly a = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    change valAt a x = 0
    rw [← value_eq_valAt]
    exact h x
  funext m
  have hc := congrArg (fun q : MvPolynomial (Fin (n + 1)) ℝ => q.coeff m.1) hp
  simp only [poly, coeff_sum, coeff_monomial] at hc
  rw [Finset.sum_eq_single m (fun m' _ hm' => ite_eq_right (fun h => hm' (Subtype.ext h)))
    (by simp)] at hc
  simpa using hc

/-- The monomial `x_l ^ d`. -/
noncomputable def pw (l : Fin (n + 1)) : Mon d n := ⟨Finsupp.single l d, Finsupp.degree_single l d⟩

/-- The coefficients of `∑ x_l ^ d`. -/
private noncomputable def ee : Space d n := ∑ l, Pi.single (pw l) 1

private lemma value_ee (x : Fin (n + 1) → ℝ) : value d n (ee (d := d)) x = ∑ l, x l ^ d := by
  classical
  have key : ∀ s : Finset (Fin (n + 1)),
      value d n (∑ l ∈ s, Pi.single (pw (d := d) l) (1 : ℝ)) x = ∑ l ∈ s, x l ^ d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [value]
    | insert l s hl ih =>
      rw [sum_insert hl, value_add, ih, sum_insert hl]
      congr 1
      simp only [value, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      change (Finsupp.single l d).prod (fun j e => x j ^ e) = x l ^ d
      exact Finsupp.prod_single_index (pow_zero _)
  exact key univ

private lemma both_signs {a : Space d n} (hs : a ∈ soluble d n)
    (h1 : a ∉ frontier (positive d n 1)) (h2 : a ∉ frontier (positive d n (-1)))
    (h0 : a ≠ 0) : (∃ x, 0 < value d n a x) ∧ ∃ x, value d n a x < 0 := by
  have key : ∀ t : ℝ, (t = 1 ∨ t = -1) → a ∉ frontier (positive d n t) →
      ∃ x, t * value d n a x < 0 := by
    intro t ht hfr
    by_contra hcon
    push Not at hcon
    have ht2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
    rcases Nat.even_or_odd d with he | ho
    · have hmem : ∀ δ : ℝ, 0 < δ → a + δ • (t • ee (d := d) (n := n)) ∈ positive d n t := by
        intro δ hδ x hx
        rw [value_add, value_smul_coef, value_smul_coef, value_ee]
        have hx0 : x ≠ 0 := by
          rintro rfl; simp [Sphere] at hx
        obtain ⟨l, hl⟩ := Function.ne_iff.mp hx0
        have hS : 0 < ∑ l, x l ^ d := Finset.sum_pos' (fun l _ => he.pow_nonneg _)
          ⟨l, mem_univ _, he.pow_pos hl⟩
        have := hcon x
        have e : t * (value d n a x + δ * (t * ∑ l, x l ^ d)) =
            t * value d n a x + δ * (∑ l, x l ^ d) * (t * t) := by ring
        rw [e, ht2]
        nlinarith [mul_pos hδ hS]
      have hcl : a ∈ closure (positive d n t) := by
        have hlim : Tendsto (fun δ : ℝ => a + δ • (t • ee (d := d) (n := n)))
            (nhdsWithin 0 (Ioi 0)) (nhds a) := by
          have : Tendsto (fun δ : ℝ => a + δ • (t • ee (d := d) (n := n))) (nhds 0)
              (nhds (a + (0 : ℝ) • (t • ee (d := d) (n := n)))) := by
            exact (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
          rw [zero_smul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact mem_closure_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun δ hδ => hmem δ hδ)
      have hnot : a ∉ positive d n t := by
        intro hp
        apply hs
        rcases ht with rfl | rfl
        · exact Or.inl hp
        · exact Or.inr hp
      exact hfr ⟨hcl, by rw [(positive_open d n t).interior_eq]; exact hnot⟩
    · apply h0
      apply eq_zero_of_value
      intro x
      have e1 := hcon x
      have e2 := hcon (-x)
      rw [show -x = (-1 : ℝ) • x by simp, value_smul, ho.neg_one_pow] at e2
      have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
      have : t * value d n a x = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left ht0
  obtain ⟨x, hx⟩ := key 1 (Or.inl rfl) h1
  obtain ⟨y, hy⟩ := key (-1) (Or.inr rfl) h2
  exact ⟨⟨y, by linarith⟩, ⟨x, by linarith⟩⟩

/-! ### Grid configurations -/

/-- The mesh size at every natural level is positive. -/
lemma mesh_pos (q : ℕ) : 0 < ((1 : ℝ) / 2 ^ q) := by positivity

/-- Configuration: level, direction, transverse corner, start, length, sign. -/
abbrev Cfg (n : ℕ) := ℕ × Fin (n + 1) × (Fin n → ℤ) × ℤ × ℕ × Bool

/-- The transverse box of a configuration. -/
noncomputable def tbox (q : ℕ) (C : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi univ fun l => Icc ((C l : ℝ) * ((1 : ℝ) / 2 ^ q))
      ((C l : ℝ) * ((1 : ℝ) / 2 ^ q) + ((1 : ℝ) / 2 ^ q))

private lemma tbox_compact (q : ℕ) (C : Fin n → ℤ) : IsCompact (tbox q C) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Admissible configurations have length at least one mesh unit, and the slab extended by one mesh
unit at each end stays in `1/2 < |y| ≤ 1`. -/
def Adm (c : Cfg n) : Prop :=
  1 ≤ c.2.2.2.2.1 ∧ ∀ y' ∈ tbox c.1 c.2.2.1,
      ∀ t ∈ Icc ((c.2.2.2.1 : ℝ) * ((1 : ℝ) / 2 ^ c.1) - ((1 : ℝ) / 2 ^ c.1))
      (((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * ((1 : ℝ) / 2 ^ c.1) + ((1 : ℝ) / 2 ^ c.1)),
    1 / 2 < FanoSign.en (Fin.insertNth c.2.1 t y') ∧ FanoSign.en (Fin.insertNth c.2.1 t y') ≤ 1

/-- Forms for which the configuration is admissible and the value multiplied by its prescribed sign
is strictly positive on the starting face and strictly negative on the ending face. -/
def Gs (c : Cfg n) : Set (Space d n) :=
  {a | Adm c ∧ ∀ y' ∈ tbox c.1 c.2.2.1,
    0 < (if c.2.2.2.2.2 then (1 : ℝ) else -1) * value d n a
        (Fin.insertNth c.2.1 ((c.2.2.2.1 : ℝ) * ((1 : ℝ) / 2 ^ c.1)) y') ∧
    (if c.2.2.2.2.2 then (1 : ℝ) else -1) * value d n a
      (Fin.insertNth c.2.1 (((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * ((1 : ℝ) / 2 ^ c.1)) y') < 0}

/-- Configurations of level at most `Q`, with transverse corner coordinates and start in
`[-2^Q, 2^Q]` and length strictly below `2^(Q+3)`. -/
noncomputable def cfgs (Q : ℕ) : Finset (Cfg n) :=
  Finset.range (Q + 1) ×ˢ (Finset.univ ×ˢ
    ((Fintype.piFinset fun _ => Finset.Icc (-(2 : ℤ) ^ Q) (2 ^ Q)) ×ˢ
    (Finset.Icc (-(2 : ℤ) ^ Q) (2 ^ Q) ×ˢ (Finset.range (2 ^ (Q + 3)) ×ˢ Finset.univ))))

/-- Forms with a robust sign change for some configuration in `cfgs Q`. -/
def Good (Q : ℕ) : Set (Space d n) := ⋃ c ∈ cfgs (n := n) Q, Gs (d := d) c

private lemma cfgs_mono {Q Q' : ℕ} (h : Q ≤ Q') : cfgs (n := n) Q ⊆ cfgs Q' := by
  intro c hc
  simp only [cfgs, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and, and_true,
    Fintype.mem_piFinset, Finset.mem_Icc] at hc ⊢
  have h2 : (2 : ℤ) ^ Q ≤ 2 ^ Q' := pow_le_pow_right₀ (by norm_num) h
  have h3 : 2 ^ (Q + 3) ≤ 2 ^ (Q' + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq := hc.1
  refine ⟨by omega, fun l => ⟨by linarith [(hc.2.1 l).1], by linarith [(hc.2.1 l).2]⟩,
    ⟨by linarith [hc.2.2.1.1], by linarith [hc.2.2.1.2]⟩, lt_of_lt_of_le hc.2.2.2 h3⟩

private lemma good_mono {Q Q' : ℕ} (h : Q ≤ Q') : Good (d := d) (n := n) Q ⊆ Good Q' :=
  biUnion_subset_biUnion_left fun _ hc => cfgs_mono h hc

private lemma open_forall_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y}
    (hK : IsCompact K) {F : X → Y → ℝ} (hF : Continuous fun p : X × Y => F p.1 p.2) :
    IsOpen {x | ∀ y ∈ K, 0 < F x y} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : {x | ∀ y ∈ K, 0 < F x y}ᶜ = Prod.fst '' {p : X × K | F p.1 p.2.1 ≤ 0} := by
    ext x
    constructor
    · intro hx
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hx
      obtain ⟨y, hy, h⟩ := hx
      exact ⟨(x, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨x', y⟩, h, rfl⟩ hx
      exact (hx y.1 y.2).not_ge h
  rw [← isClosed_compl_iff, he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le (hF.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))) continuous_const)

private lemma value_cont_insert (j : Fin (n + 1)) (t : ℝ) (s : ℝ) :
    Continuous fun p : Space d n × (Fin n → ℝ) => s * value d n p.1 (Fin.insertNth j t p.2) :=
  continuous_const.mul ((value_cont d n).comp (continuous_fst.prodMk
    (Continuous.finInsertNth j continuous_const continuous_snd)))

private lemma gs_open (c : Cfg n) : IsOpen (Gs (d := d) c) := by
  by_cases hA : Adm c
  · have h1 := open_forall_compact (tbox_compact c.1 c.2.2.1)
      (F := fun (a : Space d n) (y : Fin n → ℝ) =>
        (if c.2.2.2.2.2 then (1 : ℝ) else -1) * value d n a
            (Fin.insertNth c.2.1 ((c.2.2.2.1 : ℝ) * ((1 : ℝ) / 2 ^ c.1)) y))
      (value_cont_insert (d := d) c.2.1 ((c.2.2.2.1 : ℝ) * ((1 : ℝ) / 2 ^ c.1))
          ((if c.2.2.2.2.2 then (1 : ℝ) else -1)))
    have h2 := open_forall_compact (tbox_compact c.1 c.2.2.1)
      (F := fun (a : Space d n) (y : Fin n → ℝ) => -(if c.2.2.2.2.2 then (1 : ℝ) else -1)
          * value d n a
        (Fin.insertNth c.2.1 (((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * ((1 : ℝ) / 2 ^ c.1)) y))
      (value_cont_insert (d := d) c.2.1 (((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * ((1 : ℝ) / 2 ^ c.1))
        (-(if c.2.2.2.2.2 then (1 : ℝ) else -1)))
    convert h1.inter h2 using 1
    ext a
    simp only [Gs, mem_ofPred_eq, mem_inter_iff, hA, true_and, neg_mul]
    constructor
    · intro h; exact ⟨fun y hy => (h y hy).1, fun y hy => by linarith [(h y hy).2]⟩
    · intro h y hy; exact ⟨h.1 y hy, by linarith [h.2 y hy]⟩
  · convert isOpen_empty
    ext a
    simp only [Gs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h; exact absurd h hA

private lemma gs_convex (c : Cfg n) : Convex ℝ (Gs (d := d) c) := by
  intro a ha b hb x y hx hy hxy
  refine ⟨ha.1, fun y' hy' => ?_⟩
  obtain ⟨ha1, ha2⟩ := ha.2 y' hy'
  obtain ⟨hb1, hb2⟩ := hb.2 y' hy'
  simp only [value_add, value_smul_coef]
  constructor
  · rcases eq_or_lt_of_le hx with h | h
    · subst h; rw [zero_add] at hxy; subst hxy; nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le hx with h | h
    · subst h; rw [zero_add] at hxy; subst hxy; nlinarith
    · nlinarith

/-- For `r > 0`, scaling the coefficients by `r` preserves membership in `Gs c` both ways. -/
lemma gs_radial (c : Cfg n) (a : Space d n) {r : ℝ} (hr : 0 < r) :
    r • a ∈ Gs (d := d) c ↔ a ∈ Gs c := by
  simp only [Gs, mem_ofPred_eq, value_smul_coef]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := h y hy
    constructor <;> nlinarith
  · rintro ⟨hA, h⟩
    refine ⟨hA, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := h y hy
    constructor <;> nlinarith

private lemma floor_mesh (x : ℝ) (q : ℕ) :
    (⌊x * 2 ^ q⌋ : ℝ) * ((1 : ℝ) / 2 ^ q) ≤ x
        ∧ x < (⌊x * 2 ^ q⌋ : ℝ) * ((1 : ℝ) / 2 ^ q) + ((1 : ℝ) / 2 ^ q) := by
  have h1 := Int.floor_le (x * 2 ^ q)
  have h2 := Int.lt_floor_add_one (x * 2 ^ q)
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  constructor
  · rw [← div_eq_mul_one_div, div_le_iff₀ hq]; exact h1
  · rw [← div_eq_mul_one_div, show (⌊x * 2 ^ q⌋ : ℝ) / 2 ^ q + 1 / 2 ^ q =
      ((⌊x * 2 ^ q⌋ : ℝ) + 1) / 2 ^ q by ring, lt_div_iff₀ hq]; linarith

private lemma ceil_mesh {x : ℝ} (hx : 0 < x) (q : ℕ) :
    x ≤ (⌈x * 2 ^ q⌉₊ : ℝ) * ((1 : ℝ) / 2 ^ q)
        ∧ (⌈x * 2 ^ q⌉₊ : ℝ) * ((1 : ℝ) / 2 ^ q) < x + ((1 : ℝ) / 2 ^ q) ∧
      1 ≤ ⌈x * 2 ^ q⌉₊ := by
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have hy : 0 < x * 2 ^ q := by positivity
  have h1 := Nat.le_ceil (x * 2 ^ q)
  have h2 := Nat.ceil_lt_add_one hy.le
  refine ⟨?_, ?_, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy).ne'⟩
  · rw [← div_eq_mul_one_div, le_div_iff₀ hq]; exact h1
  · rw [← div_eq_mul_one_div, show x + 1 / 2 ^ q = (x * 2 ^ q + 1) / 2 ^ q by field_simp,
      div_lt_div_iff_of_pos_right hq]; exact h2

private lemma en_le_sum {m : ℕ} (u : Fin m → ℝ) : FanoSign.en u ≤ ∑ l, |u l| := by
  rw [FanoSign.en_eq]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun l => |u l|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at h
  calc √(∑ l, u l ^ 2) ≤ √((∑ l, |u l|) ^ 2) := Real.sqrt_le_sqrt h
    _ = ∑ l, |u l| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma en_sub_le {m : ℕ} (z z' : Fin m → ℝ) :
    |FanoSign.en z - FanoSign.en z'| ≤ ∑ l, |z l - z' l| := by
  have h := abs_norm_sub_norm_le (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 z')
  rw [← WithLp.toLp_sub] at h
  exact h.trans (en_le_sum (z - z'))

private lemma insertNth_close {j : Fin (n + 1)} {t t' r : ℝ} {y w : Fin n → ℝ} (ht : |t - t'| < r)
    (hy : ∀ l, |y l - w l| < r) : ∀ l, |Fin.insertNth j t y l - Fin.insertNth j t' w l| < r := by
  intro l
  refine Fin.succAboveCases j ?_ (fun l => ?_) l
  · simpa using ht
  · simpa using hy l

private lemma sum_insertNth_le {j : Fin (n + 1)} {t t' r : ℝ} {y w : Fin n → ℝ} (ht : |t - t'| ≤ r)
    (hy : ∀ l, |y l - w l| ≤ r) :
    ∑ l, |Fin.insertNth j t y l - Fin.insertNth j t' w l| ≤ (n + 1) * r := by
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  calc |t - t'| + ∑ l, |y l - w l| ≤ r + ∑ _l : Fin n, r :=
        add_le_add ht (Finset.sum_le_sum fun l _ => hy l)
    _ = (n + 1) * r := by simp; ring

private lemma exists_fine_grid (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ q : ℕ, let h := (1 : ℝ) / 2 ^ q;
      0 < (2 : ℝ) ^ q ∧ 0 < h ∧ h * 2 ^ q = 1 ∧ 3 * h < r₁ ∧ 3 * h < r₂ ∧
        ((n : ℝ) + 1) * (2 * h) ≤ 1 / 10 ∧ h ≤ 1 / 20 := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (3 / r₁ + 3 / r₂ + 20 * ((n : ℝ) + 1))
    (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 2 ^ q := by positivity
  have h3a : 3 / r₁ < 2 ^ q := by
    have : 0 < 3 / r₂ := by positivity
    have : 0 < 20 * ((n : ℝ) + 1) := by positivity
    linarith
  have h3b : 3 / r₂ < 2 ^ q := by
    have : 0 < 3 / r₁ := by positivity
    have : 0 < 20 * ((n : ℝ) + 1) := by positivity
    linarith
  have h3c : 20 * ((n : ℝ) + 1) < 2 ^ q := by
    have : 0 < 3 / r₁ := by positivity
    have : 0 < 3 / r₂ := by positivity
    linarith
  set h := ((1 : ℝ) / 2 ^ q) with hh
  have hh0 : 0 < h := mesh_pos q
  have hhe : h * 2 ^ q = 1 := by rw [hh]; field_simp
  have hhr₁ : 3 * h < r₁ := by
    have := (div_lt_iff₀ hr₁).mp h3a
    nlinarith
  have hhr₂ : 3 * h < r₂ := by
    have := (div_lt_iff₀ hr₂).mp h3b
    nlinarith
  have hhn : ((n : ℝ) + 1) * (2 * h) ≤ 1 / 10 := by nlinarith
  have hh5 : h ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  exact ⟨q, hpos, hh0, hhe, hhr₁, hhr₂, hhn, hh5⟩

/-- For `n ≥ 1`, a form taking both strictly positive and strictly negative values belongs to
`Good Q` for some `Q`. -/
private lemma good_of_signs (hn : 1 ≤ n) (a : Space d n) (hp : ∃ x, 0 < value d n a x)
    (hm : ∃ x, value d n a x < 0) : ∃ Q, a ∈ Good (d := d) (n := n) Q := by
  classical
  obtain ⟨xp, hxp⟩ := hp
  obtain ⟨xm, hxm⟩ := hm
  obtain ⟨v, i, ta, tb, hab, hsgn, hnorm⟩ := FanoSign.robust_segment (m := n + 1) (d := d)
    (by omega) (linePoly a) (value_cont' a) (fun c _ y => value_smul a c y) hxp hxm
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : Bool, 0 < (if σ then (1 : ℝ) else -1)
      * value d n a (Function.update v i ta) ∧
      0 < -(if σ then (1 : ℝ) else -1) * value d n a (Function.update v i tb) := by
    rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨true, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨false, by norm_num; linarith, by norm_num; linarith⟩
  set w := Fin.removeNth i v with hwdef
  have hup : ∀ t, Function.update v i t = Fin.insertNth i t w :=
    fun t => (Fin.insertNth_removeNth i t v).symm
  obtain ⟨r₁, hr₁, hb₁⟩ := FanoSign.ball_of_cont (value_cont' a) hσ1
  obtain ⟨r₂, hr₂, hb₂⟩ := FanoSign.ball_of_cont (value_cont' a) hσ2
  obtain ⟨q, hpos, hh0, hhe, hhr₁, hhr₂, hhn, hh5⟩ := exists_fine_grid n hr₁ hr₂
  set h := ((1 : ℝ) / 2 ^ q) with hh
  set C : Fin n → ℤ := fun l => ⌊w l * 2 ^ q⌋ with hCdef
  set U : ℤ := ⌊ta * 2 ^ q⌋ with hUdef
  have hU := floor_mesh ta q
  have hC : ∀ l, (C l : ℝ) * h ≤ w l ∧ w l < (C l : ℝ) * h + h := fun l => floor_mesh (w l) q
  have htbU : 0 < tb - U * h := by linarith [hU.1]
  set S : ℕ := ⌈(tb - U * h) * 2 ^ q⌉₊ with hSdef
  have hS := ceil_mesh htbU q
  have hen : ∀ t ∈ Icc ta tb, 7 / 10 ≤ FanoSign.en (Fin.insertNth i t w) ∧
      FanoSign.en (Fin.insertNth i t w) ≤ 8 / 10 := fun t ht => by rw [← hup]; exact hnorm t ht
  have hta : |ta| ≤ 8 / 10 := by
    have := FanoSign.abs_le_en (Function.update v i ta) i
    rw [Function.update_self] at this
    exact this.trans (hnorm ta ⟨le_rfl, hab.le⟩).2
  have htb : |tb| ≤ 8 / 10 := by
    have := FanoSign.abs_le_en (Function.update v i tb) i
    rw [Function.update_self] at this
    exact this.trans (hnorm tb ⟨hab.le, le_rfl⟩).2
  have hw : ∀ l, |w l| ≤ 8 / 10 := by
    intro l
    have := FanoSign.abs_le_en (Function.update v i ta) (i.succAbove l)
    rw [Function.update_of_ne (Fin.succAbove_ne i l)] at this
    exact this.trans (hnorm ta ⟨le_rfl, hab.le⟩).2
  have hbox : ∀ y' ∈ tbox q C, ∀ l, |y' l - w l| ≤ h := by
    intro y' hy' l
    have := hy' l (Set.mem_univ _)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2, (hC l).1, (hC l).2]
  refine ⟨q, Set.mem_iUnion₂.mpr ⟨(q, i, C, U, S, σ), ?_, ?_⟩⟩
  · simp only [cfgs, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and, and_true,
      Fintype.mem_piFinset, Finset.mem_Icc]
    have hint : ∀ x : ℝ, |x| ≤ 8 / 10 → -(2 : ℤ) ^ q ≤ ⌊x * 2 ^ q⌋ ∧ ⌊x * 2 ^ q⌋ ≤ 2 ^ q := by
      intro x hx
      rw [abs_le] at hx
      have h1 := Int.floor_le (x * 2 ^ q)
      have h2 := Int.lt_floor_add_one (x * 2 ^ q)
      constructor
      · have : (-(2 : ℤ) ^ q : ℝ) ≤ (⌊x * 2 ^ q⌋ : ℝ) := by push_cast; nlinarith
        exact_mod_cast this
      · have : (⌊x * 2 ^ q⌋ : ℝ) ≤ ((2 : ℤ) ^ q : ℝ) := by push_cast; nlinarith
        exact_mod_cast this
    refine ⟨by omega, fun l => hint (w l) (hw l), hint ta hta, ?_⟩
    have hSr : (S : ℝ) < 2 ^ (q + 3) := by
      have h1 := hS.2.1
      have h2 : (S : ℝ) * h < 2 := by
        rw [abs_le] at hta htb
        linarith [hU.1, hU.2]
      have h3 : (S : ℝ) < 2 * 2 ^ q := by
        have := mul_lt_mul_of_pos_right h2 hpos
        rw [mul_assoc, hhe, mul_one] at this
        exact this
      calc (S : ℝ) < 2 * 2 ^ q := h3
        _ ≤ 2 ^ (q + 3) := by rw [pow_add]; nlinarith
    exact_mod_cast hSr
  · refine ⟨⟨hS.2.2, fun y' hy' t ht => ?_⟩, fun y' hy' => ⟨?_, ?_⟩⟩
    · simp only at ht
      obtain ⟨ht1, ht2⟩ := ht
      have hu1 := hU.1
      have hu2 := hU.2
      have hs1 := hS.1
      have hs2 := hS.2.1
      obtain ⟨t', ht', htt'⟩ : ∃ t' ∈ Icc ta tb, |t - t'| ≤ 2 * h := by
        rcases lt_or_ge t ta with h1 | h1
        · refine ⟨ta, ⟨le_rfl, hab.le⟩, ?_⟩
          rw [abs_le]; constructor <;> linarith
        rcases le_or_gt t tb with h2 | h2
        · exact ⟨t, ⟨h1, h2⟩, by rw [sub_self, abs_zero]; linarith⟩
        · refine ⟨tb, ⟨hab.le, le_rfl⟩, ?_⟩
          rw [abs_le]; constructor <;> nlinarith
      have hsum := sum_insertNth_le (j := i) htt' (fun l => (hbox y' hy' l).trans (by linarith))
      have hd := (en_sub_le (Fin.insertNth i t y') (Fin.insertNth i t' w)).trans hsum
      rw [abs_le] at hd
      have := hen t' ht'
      constructor <;> linarith
    · apply hb₁
      rw [hup]
      refine insertNth_close ?_ (fun l => (hbox y' hy' l).trans_lt (by linarith))
      rw [abs_lt]; constructor <;> linarith [hU.1, hU.2]
    · have := hb₂ (Fin.insertNth i (((U : ℝ) + S) * h) y') (by
        rw [hup]
        refine insertNth_close ?_ (fun l => (hbox y' hy' l).trans_lt (by linarith))
        rw [abs_lt]; constructor <;> nlinarith [hS.1, hS.2.1])
      linarith

/-! ### For `n ≥ 1`, the exceptional volume in the unit ball can be made arbitrarily small -/

open MeasureTheory Bornology

/-- Forms in `soluble d n` without a robust sign change for any configuration in `cfgs Q`. -/
def Ex (Q : ℕ) : Set (Space d n) := soluble d n ∩ (Good (d := d) (n := n) Q)ᶜ

private lemma frontier_biUnion_subset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (A : ι → Set X) : frontier (⋃ i ∈ s, A i) ⊆ ⋃ i ∈ s, frontier (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
    refine (frontier_union_subset _ _).trans ?_
    exact union_subset_union inter_subset_left (inter_subset_right.trans ih)

private lemma good_open (Q : ℕ) : IsOpen (Good (d := d) (n := n) Q) :=
  isOpen_biUnion fun c _ => gs_open c

private lemma soluble_closed : IsClosed (soluble d n) :=
  ((positive_open d n 1).union (positive_open d n (-1))).isClosed_compl

/-- The exceptional set `Ex Q` is closed. -/
lemma ex_closed (Q : ℕ) : IsClosed (Ex (d := d) (n := n) Q) :=
  soluble_closed.inter (good_open Q).isClosed_compl

private lemma positive_radial (t : ℝ) (a : Space d n) {r : ℝ} (hr : 0 < r) :
    r • a ∈ positive d n t ↔ a ∈ positive d n t := by
  simp only [positive, mem_ofPred_eq, value_smul_coef]
  constructor
  · intro h x hx; have := h x hx; nlinarith
  · intro h x hx; have := h x hx; nlinarith

/-- Membership in `Ex Q` is invariant under positive real scaling. -/
lemma ex_radial (Q : ℕ) : radial d n (Ex (d := d) (n := n) Q) := by
  intro a r hr
  simp only [Ex, soluble, Good, mem_inter_iff, mem_compl_iff, mem_union, mem_iUnion,
    positive_radial _ a hr, gs_radial _ a hr]

private lemma frontier_soluble_null : volume (frontier (soluble d n)) = 0 := by
  rw [soluble, frontier_compl]
  exact measure_mono_null (frontier_union_subset _ _) (measure_union_null
    (measure_mono_null inter_subset_left ((positive_convex d n 1).addHaar_frontier volume))
    (measure_mono_null inter_subset_right ((positive_convex d n (-1)).addHaar_frontier volume)))

/-- The frontier of `Ex Q` has volume zero. -/
lemma frontier_ex_null (Q : ℕ) : volume (frontier (Ex (d := d) (n := n) Q)) = 0 := by
  refine measure_mono_null (frontier_inter_subset _ _) (measure_union_null
    (measure_mono_null inter_subset_left frontier_soluble_null)
    (measure_mono_null inter_subset_right ?_))
  rw [frontier_compl]
  refine measure_mono_null (frontier_biUnion_subset _ _) ?_
  exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun c _ =>
    (gs_convex c).addHaar_frontier volume

private lemma inter_ex_subset (hn : 1 ≤ n) :
    (⋂ Q, unit d n ∩ Ex (d := d) (n := n) Q) ⊆
      frontier (positive d n 1) ∪ frontier (positive d n (-1)) ∪ {0} := by
  intro a ha
  rw [mem_iInter] at ha
  by_contra hcon
  simp only [mem_union, mem_singleton_iff, not_or] at hcon
  obtain ⟨⟨h1, h2⟩, h0⟩ := hcon
  have hs : a ∈ soluble d n := (ha 0).2.1
  obtain ⟨hp, hm⟩ := both_signs hs h1 h2 h0
  obtain ⟨Q, hQ⟩ := good_of_signs hn a hp hm
  exact (ha Q).2.2 hQ

/-- For `n ≥ 1` and `ε > 0`, some `Q` makes the volume of `Ex Q` in the unit ball less than `ε`. -/
lemma small_ex (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q, volume.real (unit d n ∩ Ex (d := d) (n := n) Q) < ε := by
  have hanti : Antitone fun Q => unit d n ∩ Ex (d := d) (n := n) Q := by
    intro Q Q' h
    exact inter_subset_inter_right _ (inter_subset_inter_right _
      (compl_subset_compl.mpr (good_mono h)))
  have hunit : IsClosed (unit d n) := isClosed_le (by fun_prop) continuous_const
  have hmeas : ∀ Q, NullMeasurableSet (unit d n ∩ Ex (d := d) (n := n) Q) volume := fun Q =>
    (hunit.inter (ex_closed Q)).measurableSet.nullMeasurableSet
  have hfin : ∃ Q, volume (unit d n ∩ Ex (d := d) (n := n) Q) ≠ ⊤ :=
    ⟨0, ((unit_bounded d n).subset inter_subset_left).measure_lt_top.ne⟩
  have ht := tendsto_measure_iInter_atTop hmeas hanti hfin
  have : Nonempty (Mon d n) := ⟨pw 0⟩
  have h0 : volume (⋂ Q, unit d n ∩ Ex (d := d) (n := n) Q) = 0 := by
    refine measure_mono_null (inter_ex_subset hn) (measure_union_null (measure_union_null
      ((positive_convex d n 1).addHaar_frontier volume)
      ((positive_convex d n (-1)).addHaar_frontier volume)) (measure_singleton _))
  rw [h0] at ht
  obtain ⟨Q, hQ⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨Q, ENNReal.toReal_lt_of_lt_ofReal hQ⟩

end RealPart

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
