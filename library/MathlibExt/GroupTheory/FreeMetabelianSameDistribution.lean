/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equally distributed words in a free metabelian group

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 19.94 (E. I. Timoshenko). UnsolvedMath
record UM-00701642 (`KOU-19.94`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`Mₙ = Fₙ / Fₙ''` (`derivedSeries _ 2`); elements of `Mₙ` are given by words `w ∈ Fₙ`, evaluated in a
finite metabelian group (`derivedSeries G 2 = ⊥`) by `FreeGroup.lift`, which depends only on the
image in `Mₙ`. "Conjugate by an automorphism" means mapped one to the other by an automorphism of
`Mₙ`.

For non-automorphy we use rational affine transformations with slopes powers of two. Two
noncommuting pairs annihilate the second word; their slope exponents give the primitive
characters `(0,1)` and `(7,-2)`. Pulling these back by an automorphism carrying the first
word to the second would force each character to take value `±1` on `y`, incompatible with
being in the ratio `-2` modulo seven.

For the distribution, conjugations induce commuting operators `X` and `Y` on the derived
group. A change of variables `(a,b) ↦ (a^u,a^l b^v)` transforms the first word into the second
up to a product of geometric sums of these operators. The sums are injective because powering
by `u` and by `v` permutes the group. Their product has weight one modulo the exponent, so it
can be realized on commutators by another bijective change of variables which preserves both
conjugation operators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeMetabelianSameDistributionKourovka19Problem94Wanted

/-- **Free metabelian group of rank $n$ (Kourovka 19.94).** For a natural number $n$, let $F_n$
be the free group on $n$ generators. The free metabelian group of rank $n$ is the quotient
$M_n = F_n / F_n''$ of $F_n$ by its second derived subgroup $F_n'' = [[F_n, F_n], [F_n, F_n]]$. -/
abbrev FreeMetabelian (n : ℕ) :=
  FreeGroup (Fin n) ⧸ Subgroup.derivedSeries (FreeGroup (Fin n)) 2

/-- **Words with the same distribution.** Let $n$ be a natural number and $F_n$ the free group on
generators $x_1, \dots, x_n$. Words $w_1, w_2 \in F_n$ have the same distribution when, for every
finite metabelian group $G$ (that is, $G'' = 1$) and every $g \in G$, the number of tuples
$(a_1, \dots, a_n) \in G^n$ with $w_1(a_1, \dots, a_n) = g$ equals the number of tuples with
$w_2(a_1, \dots, a_n) = g$. Here $w(a_1, \dots, a_n)$ is the image of $w$ under the homomorphism
$F_n \to G$ sending $x_i$ to $a_i$.

Since $G$ is metabelian, this depends only on the images of $w_1, w_2$ in the free metabelian group
$F_n / F_n''$. -/
def SameDistribution {n : ℕ} (w₁ w₂ : FreeGroup (Fin n)) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Subgroup.derivedSeries G 2 = ⊥ → ∀ g : G,
    Nat.card {a : Fin n → G // FreeGroup.lift a w₁ = g} =
      Nat.card {a : Fin n → G // FreeGroup.lift a w₂ = g}

/-- **Timoshenko's question on equally distributed elements (Kourovka 19.94).** The statement that
for every natural number $n$ and all words $w_1, w_2$ in the free group $F_n$ of rank $n$, the
words $w_1$ and $w_2$ have the same distribution if and only if some automorphism of the free
metabelian group $M_n = F_n / F_n''$ maps the image of $w_1$ in $M_n$ to the image of $w_2$. -/
def sameDistributionIffAutomorphic : Prop :=
  ∀ (n : ℕ) (w₁ w₂ : FreeGroup (Fin n)), SameDistribution w₁ w₂ ↔
    ∃ φ : MulAut (FreeMetabelian n), φ (QuotientGroup.mk w₁) = QuotientGroup.mk w₂

private def comm {G : Type*} [Group G] (a b : G) := a⁻¹ * b⁻¹ * a * b

private def conjR {G : Type*} [Group G] (u z : G) := z⁻¹ * u * z

private def word {G : Type*} [Group G] (j : ℕ) (a b : G) :=
  let c := comm a b
  conjR c (a ^ (j + 1) * b ^ 7) * (conjR c a)⁻¹ * (conjR c (a ^ j * b ^ 7))⁻¹ * c

private theorem map_word {G H : Type*} [Group G] [Group H] (f : G →* H) (j : ℕ) (a b : G) :
    f (word j a b) = word j (f a) (f b) := by simp [word, conjR, comm]

private abbrev F := FreeGroup (Fin 2)
private abbrev M := FreeMetabelian 2
private abbrev q : F →* M := QuotientGroup.mk' _
private abbrev x : M := q (FreeGroup.of 0)
private abbrev y : M := q (FreeGroup.of 1)

private theorem genInd (P : M → Prop) (h1 : P 1) (hx : P x) (hy : P y)
    (hi : ∀ z, P z → P z⁻¹) (hm : ∀ z t, P z → P t → P (z * t)) (z : M) : P z := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ z
  induction u using FreeGroup.induction_on with
  | one => exact (map_one q).symm ▸ h1
  | of i => fin_cases i <;> assumption
  | inv_of i ih => rw [map_inv]; exact hi _ ih
  | mul u v hu hv => rw [map_mul]; exact hm _ _ hu hv

private structure Aff where
  s : ℤ
  t : ℚ

private theorem aff_ext {a b : Aff} (hs : a.s = b.s) (ht : a.t = b.t) : a = b := by
  cases a; cases b; congr

private abbrev scale (s : ℤ) : ℚ := 2 ^ s

@[local simp] private theorem sc_add (r s : ℤ) : scale (r + s) = scale r * scale s :=
  zpow_add₀ (by norm_num) _ _

private instance : Group Aff where
  mul a b := ⟨a.s + b.s, a.t + scale a.s * b.t⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.s, -scale (-a.s) * a.t⟩
  mul_assoc a b c := aff_ext (add_assoc ..) (by
    change a.t + scale a.s * b.t + scale (a.s + b.s) * c.t =
      a.t + scale a.s * (b.t + scale b.s * c.t)
    rw [sc_add]; ring)
  one_mul a := aff_ext (zero_add _) (by change 0 + scale 0 * _ = _; norm_num [scale])
  mul_one a := aff_ext (add_zero _) (by change a.t + scale a.s * 0 = a.t; simp)
  inv_mul_cancel a := aff_ext (neg_add_cancel _) (by
    change -scale (-a.s) * a.t + scale (-a.s) * a.t = 0
    ring)

private def tr (u : ℚ) : Aff := ⟨0, u⟩

private def slope : Aff →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.s
  map_one' := rfl
  map_mul' _ _ := rfl

@[local simp] private theorem slope_mul (a b : Aff) : (a * b).s = a.s + b.s := rfl
@[local simp] private theorem slope_inv (a : Aff) : a⁻¹.s = -a.s := rfl
@[local simp] private theorem slope_one : (1 : Aff).s = 0 := rfl
@[local simp] private theorem slope_pow (a : Aff) (n : ℕ) : (a ^ n).s = n * a.s := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]

private theorem tr_mul (a b : ℚ) : tr a * tr b = tr (a + b) := by
  refine aff_ext ?_ ?_
  · rfl
  · change a + scale 0 * b = a + b
    simp [scale]

private theorem tr_inv (a : ℚ) : (tr a)⁻¹ = tr (-a) := by
  refine aff_ext ?_ ?_
  · rfl
  · change -scale (-0) * a = -a
    simp [scale]

private theorem conj_tr (a : ℚ) (z : Aff) : conjR (tr a) z = tr (scale (-z.s) * a) := by
  apply aff_ext
  · change -z.s + 0 + z.s = 0; omega
  · change -scale (-z.s) * z.t + scale (-z.s) * a + scale (-z.s + 0) * z.t = scale (-z.s) * a
    rw [add_zero]; ring

private theorem scale_eq_one (n : ℤ) : scale n = 1 ↔ n = 0 := by
  constructor
  · intro h
    apply (zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
    simpa [scale] using h
  · rintro rfl; simp [scale]

private theorem word_test (j : ℕ) (a b : Aff) : word j a b = 1 ↔
    comm a b = 1 ∨ a.s = 0 ∨ (j : ℤ) * a.s + 7 * b.s = 0 := by
  let t := (comm a b).t
  have hc : comm a b = tr t := aff_ext (by simp [comm, tr]) rfl
  have ht (u : ℚ) : tr u = 1 ↔ u = 0 := ⟨fun h => congrArg Aff.t h, fun h => by rw [h]; rfl⟩
  have hs : -(((j : ℤ) + 1) * a.s + 7 * b.s) = -a.s + -((j : ℤ) * a.s + 7 * b.s) := by ring
  simp only [word, hc, conj_tr, tr_inv, tr_mul, ht, slope_mul, slope_pow]
  push_cast
  rw [hs, sc_add]
  have e (u v : ℚ) : u * v * t + -(u * t) + -(v * t) + t = t * (u - 1) * (v - 1) := by ring
  rw [e]
  simp only [mul_eq_zero, sub_eq_zero, scale_eq_one, neg_eq_zero, or_assoc]

private def evaluate (a b : Aff) : M →* Aff :=
  let f : F →* Aff := FreeGroup.lift ![a, b]
  QuotientGroup.lift _ f (by
    apply Subgroup.commutator_le.mpr
    intro u hu v hv
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have hz (u : F) (hu : u ∈ commutator F) : (f u).s = 0 :=
      Group.Abelianization.commutator_le_ker (slope.comp f) hu
    apply aff_ext
    · simp [add_comm]
    · change (f u).t + scale (f u).s * (f v).t = (f v).t + scale (f v).s * (f u).t
      simp [hz _ hu, hz _ hv, scale, add_comm])

private theorem ev_x (a b : Aff) : evaluate a b x = a := by
  change FreeGroup.lift ![a, b] (FreeGroup.of 0) = a
  rw [FreeGroup.lift_apply_of]; rfl
private theorem ev_y (a b : Aff) : evaluate a b y = b := by
  change FreeGroup.lift ![a, b] (FreeGroup.of 1) = b
  rw [FreeGroup.lift_apply_of]; rfl

private def f₀ := evaluate ⟨0, 1⟩ ⟨1, 0⟩
private def f₂ := evaluate ⟨7, 0⟩ ⟨-2, 1⟩

private theorem chars (z : M) : 7 ∣ (f₂ z).s + 2 * (f₀ z).s := by
  induction z using genInd with
  | h1 => simp
  | hx => rw [f₀, f₂, ev_x, ev_x]; decide
  | hy => rw [f₀, f₂, ev_y, ev_y]; decide
  | hi z hz => simp only [map_inv, slope_inv]; omega
  | hm z t hz ht => simp only [map_mul, slope_mul]; omega

private theorem eval_comm (f : M →* Aff) (h : comm (f x) (f y) = 1) (z t : M) :
    Commute (f z) (f t) := by
  have hxy : Commute (f x) (f y) := by
    change f x * f y = f y * f x
    calc f x * f y = (f y * f x) * comm (f x) (f y) := by unfold comm; group
         _ = _ := by rw [h, mul_one]
  have gen (a : Aff) (hx : Commute (f x) a) (hy : Commute (f y) a) (v : M) :
      Commute (f v) a := by
    induction v using genInd with
    | h1 => simp
    | hx => exact hx
    | hy => exact hy
    | hi u hu => simpa only [map_inv] using hu.inv_left
    | hm u v hu hv => simpa only [map_mul] using hu.mul_left hv
  apply gen
  · exact (gen _ (Commute.refl _) hxy.symm t).symm
  · exact (gen _ hxy (Commute.refl _) t).symm

-- In a noncommuting affine image killing the first word, the slope exponents satisfy
-- r = 0 or r = -7s. If they generate the integers, s must therefore be a unit.
private theorem transformed_y (f : M →* Aff) (e : MulAut M)
    (hs : ∃ v, (f v).s = 1) (hn : ¬ Commute (f x) (f y))
    (hw : f (e (word 1 x y)) = 1) : (f (e y)).s = 1 ∨ (f (e y)).s = -1 := by
  let g := f.comp e.toMonoidHom
  change g (word 1 x y) = 1 at hw
  rw [map_word, word_test] at hw
  have hd : (g y).s ∣ (g x).s := by
    rcases hw with hc | hx | hxy
    · exact False.elim (hn (by
        simpa only [g, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
          using eval_comm g hc (e.symm x) (e.symm y)))
    · rw [hx]; exact dvd_zero _
    · exact ⟨-7, by simp only [Nat.cast_one, one_mul] at hxy; omega⟩
  have h_all (z : M) : (g y).s ∣ (g z).s := by
    induction z using genInd with
    | h1 => simp
    | hx => exact hd
    | hy => exact dvd_refl _
    | hi u hu => simpa only [map_inv, slope_inv, dvd_neg] using hu
    | hm u v hu hv => simpa only [map_mul, slope_mul] using dvd_add hu hv
  obtain ⟨v, hv⟩ := hs
  have hdiv : (g y).s ∣ 1 := by simpa [g, hv] using h_all (e.symm v)
  exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdiv)

private theorem not_automorphic : ¬ ∃ e : MulAut M, e (word 1 x y) = word 2 x y := by
  rintro ⟨e, he⟩
  have h₀ : (f₀ (e y)).s = 1 ∨ (f₀ (e y)).s = -1 := by
    apply transformed_y f₀ e
    · exact ⟨y, by rw [f₀, ev_y]⟩
    · rw [f₀, ev_x, ev_y]
      intro h
      have ht := congrArg Aff.t h.eq
      change 1 + (2 : ℚ) ^ (0 : ℤ) * 0 = 0 + (2 : ℚ) ^ (1 : ℤ) * 1 at ht
      norm_num at ht
    · rw [he, map_word, word_test, f₀, ev_x]; exact Or.inr (Or.inl rfl)
  have h₂ : (f₂ (e y)).s = 1 ∨ (f₂ (e y)).s = -1 := by
    apply transformed_y f₂ e
    · exact ⟨x * y ^ 3, by rw [map_mul, map_pow, slope_mul, slope_pow, f₂, ev_x, ev_y]; decide⟩
    · rw [f₂, ev_x, ev_y]
      intro h
      have ht := congrArg Aff.t h.eq
      change 0 + (2 : ℚ) ^ (7 : ℤ) * 1 = 1 + (2 : ℚ) ^ (-2 : ℤ) * 0 at ht
      norm_num at ht
    · rw [he, map_word, word_test, f₂, ev_x, ev_y]; exact Or.inr (Or.inr (by decide))
  have := chars (e y)
  omega

section Operators

variable {V : Type*} [AddCommGroup V]

-- An operator of weight k acts by k on coinvariants. The two witnesses describe the
-- corrections to the two entries of a generating pair.
private def balanced (X Y T : AddMonoid.End V) (k : ℕ) :=
  ∀ t, ∃ m n, T t = k • t + (Y m - m) + (n - X n)

private theorem bal_one (X Y : AddMonoid.End V) : balanced X Y 1 1 := fun t =>
  ⟨0, 0, by simp⟩
private theorem bal_x (X Y : AddMonoid.End V) : balanced X Y X 1 := fun t =>
  ⟨0, -t, by simp⟩
private theorem bal_y (X Y : AddMonoid.End V) : balanced X Y Y 1 := fun t =>
  ⟨t, 0, by simp⟩

private theorem bal_add {X Y P Q : AddMonoid.End V} {k l : ℕ}
    (hp : balanced X Y P k) (hq : balanced X Y Q l) : balanced X Y (P + Q) (k + l) := by
  intro t
  obtain ⟨m, n, hm⟩ := hp t
  obtain ⟨u, v, hu⟩ := hq t
  refine ⟨m + u, n + v, ?_⟩
  change P t + Q t = _
  rw [hm, hu, map_add, map_add, add_nsmul]; abel

private theorem bal_mul {X Y P Q : AddMonoid.End V} {k l : ℕ}
    (hp : balanced X Y P k) (hq : balanced X Y Q l) : balanced X Y (P * Q) (k * l) := by
  intro t
  obtain ⟨m, n, hm⟩ := hp (Q t)
  obtain ⟨u, v, hu⟩ := hq t
  refine ⟨k • u + m, k • v + n, ?_⟩
  change P (Q t) = _
  rw [hm, hu, map_add, map_add, map_nsmul, map_nsmul, Nat.mul_comm k l, mul_nsmul]
  simp only [nsmul_add, nsmul_sub]; abel

private theorem bal_pow {X Y T : AddMonoid.End V} (h : balanced X Y T 1) (n : ℕ) :
    balanced X Y (T ^ n) 1 := by
  induction n with
  | zero => simpa using bal_one X Y
  | succ n ih => simpa [pow_succ] using bal_mul ih h

private abbrev geom (T : AddMonoid.End V) (n : ℕ) := ∑ i ∈ Finset.range n, T ^ i

private theorem geom_succ (T : AddMonoid.End V) (n : ℕ) :
    geom T (n + 1) = T * geom T n + 1 := geom_sum_succ

private theorem bal_geom {X Y T : AddMonoid.End V} (h : balanced X Y T 1) (n : ℕ) :
    balanced X Y (geom T n) n := by
  induction n with
  | zero => exact fun t => ⟨0, 0, by simp [geom]⟩
  | succ n ih => simpa only [geom_succ, one_mul] using bal_add (bal_mul h ih) (bal_one X Y)

private theorem geom_comm {T S : AddMonoid.End V} (h : Commute T S) (n : ℕ) :
    Commute (geom T n) S := by
  change (∑ i ∈ Finset.range n, T ^ i) * S = S * (∑ i ∈ Finset.range n, T ^ i)
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (h.pow_left i).eq

end Operators

section Action

open scoped commutatorElement

variable {G : Type} [Group G] [hg : Fact (Subgroup.derivedSeries G 2 = ⊥)]

private instance : CommGroup (commutator G) where
  __ := (inferInstance : Group (commutator G))
  mul_comm := fun a b => Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hg.out ▸ (Subgroup.commutator_mem_commutator a.property b.property :
        _ ∈ Subgroup.derivedSeries G 2))))

private abbrev D (G : Type) [Group G] := Additive (commutator G)
private abbrev raw (t : D G) : G := t.toMul.val
omit hg in
private theorem raw_inj : Function.Injective (raw (G := G)) := fun _ _ h => Subtype.ext h

private def act (z : G) : AddMonoid.End (D G) where
  toFun t := Additive.ofMul ⟨conjR (raw t) z, by
    simpa [conjR] using (inferInstance : (commutator G).Normal).conj_mem _ t.toMul.property z⁻¹⟩
  map_zero' := raw_inj (by change z⁻¹ * 1 * z = 1; simp)
  map_add' a b := raw_inj (by change z⁻¹ * (_ * _) * z = (z⁻¹ * _ * z) * (z⁻¹ * _ * z); group)

private def cv (a b : G) : D G := Additive.ofMul ⟨comm a b, by
  have hm : ⁅a⁻¹, b⁻¹⁆ ∈ commutator G := Subgroup.commutator_mem_commutator trivial trivial
  simpa [comm, commutatorElement_def] using hm⟩

omit hg in
private theorem raw_add (s t : D G) : raw (s + t) = raw s * raw t := rfl
omit hg in
private theorem raw_sub (s t : D G) : raw (s - t) = raw s * (raw t)⁻¹ := by rw [sub_eq_add_neg]; rfl
omit hg in
private theorem raw_pow (s : D G) (k : ℕ) : raw (k • s) = raw s ^ k := rfl

omit hg in
private theorem act_mul (a b : G) : act (a * b) = act b * act a := by
  ext1 t; apply raw_inj
  change (a * b)⁻¹ * _ * (a * b) = b⁻¹ * (a⁻¹ * _ * a) * b
  group

omit hg in
private theorem act_one : act (1 : G) = 1 := by
  ext1 t; apply raw_inj; change 1⁻¹ * _ * 1 = _; simp

omit hg in
private theorem act_pow (a : G) (k : ℕ) : act (a ^ k) = act a ^ k := by
  induction k with
  | zero => simpa using (act_one (G := G))
  | succ k ih => rw [pow_succ, act_mul, ih, ← pow_succ']

private theorem act_raw (m : D G) : act (raw m) = 1 := by
  ext1 t; apply raw_inj
  have h := congrArg Subtype.val (mul_comm m.toMul t.toMul)
  change raw m * raw t = raw t * raw m at h
  change (raw m)⁻¹ * raw t * raw m = raw t
  rw [mul_assoc, ← h, inv_mul_cancel_left]

private theorem act_comm (a b : G) : Commute (act a) (act b) := by
  change act a * act b = act b * act a
  rw [← act_mul, ← act_mul]
  have he : a * b = b * a * raw (cv a b) := by change _ = b * a * (a⁻¹ * b⁻¹ * a * b); group
  conv_rhs => rw [he, act_mul, act_raw, one_mul]

private theorem cv_right (a b d : G) : cv a (b * d) = act d (cv a b) + cv a d := by
  apply raw_inj; change a⁻¹ * (b * d)⁻¹ * a * (b * d) =
    (d⁻¹ * (a⁻¹ * b⁻¹ * a * b) * d) * (a⁻¹ * d⁻¹ * a * d)
  -- In this commutator identity the two derived-group factors commute.
  rw [show (d⁻¹ * (a⁻¹ * b⁻¹ * a * b) * d) * (a⁻¹ * d⁻¹ * a * d) =
      (a⁻¹ * d⁻¹ * a * d) * (d⁻¹ * (a⁻¹ * b⁻¹ * a * b) * d) from
      congrArg raw (add_comm (act d (cv a b)) (cv a d))]
  group

omit hg in
private theorem cv_left (a b d : G) : cv (a * b) d = act b (cv a d) + cv b d := by
  apply raw_inj; change (a * b)⁻¹ * d⁻¹ * (a * b) * d =
    (b⁻¹ * (a⁻¹ * d⁻¹ * a * d) * b) * (b⁻¹ * d⁻¹ * b * d)
  group

private theorem cv_pow_left (a b : G) (n : ℕ) : cv (a ^ n) b = geom (act a) n (cv a b) := by
  induction n with
  | zero =>
    simp only [geom, Finset.range_zero, Finset.sum_empty]
    apply raw_inj; change _ = 1; simp [cv, comm, raw]
  | succ n ih => rw [pow_succ, cv_left, ih, geom_succ]; rfl

private theorem cv_pow_right (a b : G) (n : ℕ) : cv a (b ^ n) = geom (act b) n (cv a b) := by
  induction n with
  | zero =>
    simp only [geom, Finset.range_zero, Finset.sum_empty]
    apply raw_inj; change _ = 1; simp [cv, comm, raw]
  | succ n ih => rw [pow_succ, cv_right, ih, geom_succ]; rfl

-- The geometric sum on a translation is exactly the translation part of a power.
private theorem pow_twist (a : G) (m : D G) (n : ℕ) :
    (a * raw m) ^ n = a ^ n * raw (geom (act a) n m) := by
  induction n with
  | zero =>
    simp only [geom, Finset.range_zero, Finset.sum_empty]
    change _ = a ^ 0 * 1; simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, geom_succ]
    change a ^ n * raw (geom (act a) n m) * (a * raw m) =
      a ^ n * a * ((a⁻¹ * raw (geom (act a) n m) * a) * raw m)
    group

private theorem geom_inj (a : G) (n : ℕ) (h : Function.Injective (fun g : G => g ^ n)) :
    Function.Injective (geom (act a) n) := by
  intro t s he
  apply raw_inj
  apply mul_left_cancel (a := a)
  apply h
  change (a * raw t) ^ n = (a * raw s) ^ n
  rw [pow_twist, pow_twist, he]

private theorem corrected (a b : G) (m n : D G) : cv (a * raw m) (b * raw n) =
    cv a b + (act b m - m) + (n - act a n) := by
  have hb : cv (raw m) b = act b m - m := by
    rw [← neg_add_eq_sub]
    apply raw_inj; change (raw m)⁻¹ * b⁻¹ * raw m * b = (raw m)⁻¹ * (b⁻¹ * raw m * b); group
  have ha (a : G) : cv a (raw n) = n - act a n := by
    rw [← neg_add_eq_sub]
    apply raw_inj; change a⁻¹ * (raw n)⁻¹ * a * raw n = (a⁻¹ * raw n * a)⁻¹ * raw n; group
  rw [cv_right, act_raw, cv_left, hb, ha, act_mul, act_raw, one_mul]
  rfl

private theorem raw_word (j : ℕ) (a b : G) :
    word j a b = raw (((act a - 1) * (act (a ^ j * b ^ 7) - 1)) (cv a b)) := by
  let t := cv a b
  let h := a ^ j * b ^ 7
  have he : act (a ^ (j + 1) * b ^ 7) = act a * act h := by
    rw [pow_succ', mul_assoc, act_mul, (act_comm a h).eq]
  change raw (act (a ^ (j + 1) * b ^ 7) t) * (raw (act a t))⁻¹ * (raw (act h t))⁻¹ * raw t = _
  rw [he]
  rw [← raw_sub, ← raw_sub, ← raw_add]
  change raw (act a (act h t) - act a t - act h t + t) =
    raw (act a (act h t - t) - (act h t - t))
  rw [map_sub]; congr 1; abel

private def multOp {V : Type*} [AddCommGroup V] (X Y : AddMonoid.End V) (u v : ℕ) :=
  geom X u * geom (Y ^ 7 * X ^ 2) v * geom Y v * geom X u

private theorem mult_bal {V : Type*} [AddCommGroup V] (X Y : AddMonoid.End V) (u v : ℕ) :
    balanced X Y (multOp X Y u v) (u * v * v * u) := by
  have h : balanced X Y (Y ^ 7 * X ^ 2) 1 := by
    simpa using bal_mul (bal_pow (bal_y X Y) 7) (bal_pow (bal_x X Y) 2)
  exact bal_mul (bal_mul (bal_mul (bal_geom (bal_x X Y) u) (bal_geom h v))
    (bal_geom (bal_y X Y) v)) (bal_geom (bal_x X Y) u)

private noncomputable def correction {V : Type*} [AddCommGroup V]
    (X Y : AddMonoid.End V) (u v : ℕ) (t : V) : V × V :=
  ((mult_bal X Y u v t).choose, (mult_bal X Y u v t).choose_spec.choose)

private noncomputable def adjust (u v : ℕ) (p : G × G) : G × G :=
  let c := correction (act p.1) (act p.2) u v (cv p.1 p.2)
  (p.1 * raw c.1, p.2 * raw c.2)

private theorem adjust_x (u v : ℕ) (p : G × G) : act (adjust u v p).1 = act p.1 := by
  simp only [adjust, act_mul, act_raw, one_mul]

private theorem adjust_y (u v : ℕ) (p : G × G) : act (adjust u v p).2 = act p.2 := by
  simp only [adjust, act_mul, act_raw, one_mul]

private theorem adjust_cv {u v : ℕ} (hr : ∀ a : G, a ^ (u * v) = a) (p : G × G) :
    cv (adjust u v p).1 (adjust u v p).2 = multOp (act p.1) (act p.2) u v (cv p.1 p.2) := by
  have hs (t : D G) : (u * v * v * u) • t = t := by
    apply raw_inj; rw [raw_pow, show u * v * v * u = (u * v) * (u * v) by ring, pow_mul, hr, hr]
  let X := act p.1
  let Y := act p.2
  let t := cv p.1 p.2
  let c := correction X Y u v t
  rw [adjust, corrected]
  change t + (Y c.1 - c.1) + (c.2 - X c.2) = _
  calc t + (Y c.1 - c.1) + (c.2 - X c.2) =
      (u * v * v * u) • t + (Y c.1 - c.1) + (c.2 - X c.2) := by rw [hs]
       _ = _ := (mult_bal X Y u v t).choose_spec.choose_spec.symm

omit hg in
private theorem pow_inj' {u v : ℕ} (hr : ∀ a : G, a ^ (u * v) = a) :
    Function.Injective (fun a : G => a ^ u) := by
  intro a b he
  change a ^ u = b ^ u at he
  rw [← hr a, ← hr b, pow_mul, pow_mul, he]

-- The adjusted pair recovers its original conjugation operators, then its original
-- commutator by injectivity, and hence the two corrections which must be cancelled.
private theorem adj_inj {u v : ℕ} (hr : ∀ a : G, a ^ (u * v) = a) :
    Function.Injective (adjust (G := G) u v) := by
  intro p q he
  have hX : act p.1 = act q.1 := by simpa only [adjust_x] using congrArg (fun r => act r.1) he
  have hY : act p.2 = act q.2 := by simpa only [adjust_y] using congrArg (fun r => act r.2) he
  have hc := congrArg (fun r => cv r.1 r.2) he
  simp only [adjust_cv hr, hX, hY] at hc
  have hu := pow_inj' hr
  have hv := pow_inj' (u := v) (v := u) (G := G) (by simpa [Nat.mul_comm v u] using hr)
  have hj := geom_inj (q.1 ^ 2 * q.2 ^ 7) v hv
  rw [act_mul, act_pow, act_pow] at hj
  have inj : Function.Injective (multOp (act q.1) (act q.2) u v) :=
    (((geom_inj q.1 u hu).comp hj).comp (geom_inj q.2 v hv)).comp (geom_inj q.1 u hu)
  have hc' := inj hc
  apply Prod.ext
  · simpa only [adjust, hX, hY, hc', mul_left_inj] using congrArg Prod.fst he
  · simpa only [adjust, hX, hY, hc', mul_left_inj] using congrArg Prod.snd he

private def shear (u v l : ℕ) (p : G × G) : G × G := (p.1 ^ u, p.1 ^ l * p.2 ^ v)

omit hg in
private theorem shear_inj {u v : ℕ} (hr : ∀ a : G, a ^ (u * v) = a) (l : ℕ) :
    Function.Injective (shear (G := G) u v l) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ he
  have ha := pow_inj' hr (congrArg Prod.fst he)
  change a = a' at ha
  subst a'
  have hb : a ^ l * b ^ v = a ^ l * b' ^ v := congrArg Prod.snd he
  have hr' : ∀ a : G, a ^ (v * u) = a := by simpa [Nat.mul_comm v u] using hr
  exact Prod.ext rfl (pow_inj' hr' (mul_left_cancel hb))

private theorem shear_action {u v l : ℕ} (hl : l * 7 + u = 2 * v) (a b : G) :
    act (a ^ u * (a ^ l * b ^ v) ^ 7) = act (a ^ 2 * b ^ 7) ^ v := by
  let X := act a
  let Y := act b
  simp only [act_mul, act_pow]
  change (Y ^ v * X ^ l) ^ 7 * X ^ u = (Y ^ 7 * X ^ 2) ^ v
  have h : Commute Y X := act_comm b a
  rw [((h.pow_left v).pow_right l).mul_pow, ((h.pow_left 7).pow_right 2).mul_pow,
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, hl, Nat.mul_comm v 7]

private theorem intertwines {u v l : ℕ} (hr : ∀ a : G, a ^ (u * v) = a)
    (hl : l * 7 + u = 2 * v) (p : G × G) :
    word 1 (shear u v l p).1 (shear u v l p).2 = word 2 (adjust u v p).1 (adjust u v p).2 := by
  obtain ⟨a,b⟩ := p
  let X : AddMonoid.End (D G) := act a
  let Y : AddMonoid.End (D G) := act b
  let H : AddMonoid.End (D G) := act (a ^ 2 * b ^ 7)
  have hh : H = Y ^ 7 * X ^ 2 := by simp only [H, act_mul, act_pow, X, Y]
  have hz : cv (a ^ u) (a ^ l) = 0 := by
    apply raw_inj
    change (a ^ u)⁻¹ * (a ^ l)⁻¹ * a ^ u * a ^ l = 1
    rw [mul_assoc, mul_assoc, (Commute.pow_pow_self a u l).eq]; group
  have hc : cv (a ^ u) (a ^ l * b ^ v) = geom Y v (geom X u (cv a b)) := by
    rw [cv_right, hz, map_zero, zero_add, cv_pow_right, cv_pow_left]
  rw [raw_word, raw_word, adjust_cv hr, act_mul (a := (adjust u v _).1 ^ 2),
    act_pow, act_pow, adjust_x, adjust_y]
  simp only [shear, pow_one, shear_action hl, act_pow]
  rw [hc]
  apply congrArg raw
  suffices he : (X ^ u - 1) * (H ^ v - 1) * (geom Y v * geom X u) =
      (X - 1) * (Y ^ 7 * X ^ 2 - 1) * multOp X Y u v from
    congrArg (fun T : AddMonoid.End (D G) => T (cv a b)) he
  rw [multOp, ← hh, ← mul_geom_sum X u, ← mul_geom_sum H v]
  have hcomm : geom X u * (H - 1) = (H - 1) * geom X u :=
    ((geom_comm (show Commute X H from act_comm a (a ^ 2 * b ^ 7)) u).sub_right
      (Commute.one_right (geom X u))).eq
  calc (X - 1) * geom X u * ((H - 1) * geom H v) * (geom Y v * geom X u) =
      (X - 1) * (geom X u * (H - 1)) * geom H v * geom Y v * geom X u := by simp [mul_assoc]
       _ = _ := by rw [hcomm]; simp [mul_assoc]

end Action

-- Lift 3 modulo seven to a unit modulo seven times the group order. Its inverse is
-- 5 modulo seven, so the exponent needed for the shear is an integer.
private theorem exponents (G : Type) [Group G] [Finite G] :
    ∃ u v l : ℕ, l * 7 + u = 2 * v ∧ ∀ a : G, a ^ (u * v) = a := by
  let m := Nat.card G
  have hm : 0 < m := Nat.card_pos
  let N := 7 * m
  have hN : 1 < N := by dsimp [N]; omega
  let : NeZero N := ⟨by omega⟩
  have hd : 7 ∣ N := dvd_mul_right ..
  let t : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  obtain ⟨z, hz⟩ := ZMod.unitsMap_surjective hd t
  let u := (z : ZMod N).val
  let v := (↑z⁻¹ : ZMod N).val + N
  have hu : (u : ZMod N) = z := by simp [u]
  have hv : (v : ZMod N) = ↑z⁻¹ := by simp [v]
  have cast (k : ℕ) (w : (ZMod N)ˣ) (h : (k : ZMod N) = w) :
      (k : ZMod 7) = (ZMod.unitsMap hd w : ZMod 7) := by
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hd), ← h, map_natCast]
  have h7u : u ≡ 3 [MOD 7] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [cast u z hu, hz]; rfl)
  have h7v : v ≡ 5 [MOD 7] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    rw [cast v z⁻¹ hv, map_inv, hz]; rfl)
  change u % 7 = 3 % 7 at h7u
  change v % 7 = 5 % 7 at h7v
  have huN : u < N := ZMod.val_lt _
  have hvN : N ≤ v := Nat.le_add_left ..
  refine ⟨u, v, (2 * v - u) / 7, by omega, ?_⟩
  have hr : u * v ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff ..).mp (by simp [hu, hv])
  change (u * v) % N = 1 % N at hr
  rw [Nat.mod_eq_of_lt hN] at hr
  have he := Nat.mod_add_div (u * v) N
  rw [hr] at he
  intro a
  have hpow : a ^ N = 1 := by
    rw [show N = m * 7 by dsimp [N]; omega, pow_mul, (pow_card_eq_one' (x := a)), one_pow]
  rw [← he, pow_add, pow_one, pow_mul, hpow, one_pow, mul_one]

private def w (j : ℕ) : F := word j (FreeGroup.of 0) (FreeGroup.of 1)

private theorem same : SameDistribution (w 1) (w 2) := by
  intro G _ _ h g
  let : Fact (Subgroup.derivedSeries G 2 = ⊥) := ⟨h⟩
  obtain ⟨u, v, l, hl, hr⟩ := exponents G
  let S := Equiv.ofBijective (shear u v l) (Finite.injective_iff_bijective.mp (shear_inj hr l))
  let T := Equiv.ofBijective (adjust u v) (Finite.injective_iff_bijective.mp (adj_inj hr))
  let E := (((finTwoArrowEquiv G).trans S.symm).trans T).trans (finTwoArrowEquiv G).symm
  have hev (a : Fin 2 → G) : FreeGroup.lift a (w 1) = FreeGroup.lift (E a) (w 2) := by
    simp only [w, map_word, FreeGroup.lift_apply_of]
    have eq := intertwines hr hl (S.symm ((finTwoArrowEquiv G) a))
    change word 1 (S (S.symm _)).1 (S (S.symm _)).2 = _ at eq
    rw [S.apply_symm_apply] at eq
    exact eq
  exact Nat.card_congr (Equiv.subtypeEquiv E (fun a => by rw [hev]))

/--
**Equally distributed elements need not be automorphic (Kourovka 19.94).** It is not the case
that for every natural number $n$ and all words $w_1, w_2$ in the free group $F_n$ of rank $n$,
the words $w_1$ and $w_2$ have the same distribution if and only if some automorphism of the free
metabelian group $M_n = F_n / F_n''$ maps the image of $w_1$ in $M_n$ to the image of $w_2$.

Ionin and Semidetnov (Answer 2.2) give two elements of the free metabelian group of rank $2$ with
the same distribution on every finite metabelian group that no automorphism maps one to the other
(the converse direction is automatic). The solution was found with the assistance of large
language models and checked by the authors; the 21st issue of the Kourovka Notebook marks 19.94
solved ("No, it is not true").

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem
19.94 (E. I. Timoshenko); resolution: V. Ionin and A. Semidetnov, On Some More Problems from the
Kourovka Notebook, preprint, arXiv:2608.29219 (2026), Section 2, Answer 2.2 with Proposition 2.3 and
Lemmas 2.6-2.7: in M₂ = ⟨x, y⟩ with c = [x, y] and a^z = z⁻¹az, the elements g₁ =
c^{x²y⁷}(c^x)⁻¹(c^{xy⁷})⁻¹c and g₂ = c^{x³y⁷}(c^x)⁻¹(c^{x²y⁷})⁻¹c have the same distribution on
every finite metabelian group but lie in distinct Aut(M₂)-orbits; found with the assistance of large
language models and checked by the authors; the Kourovka Notebook (21st issue) marks 19.94 solved:
No, it is not true, https://arxiv.org/abs/2608.29219.
-/
theorem sameDistributionIffAutomorphic_refuted : ¬ sameDistributionIffAutomorphic := by
  intro h
  obtain ⟨e, he⟩ := (h 2 (w 1) (w 2)).mp same
  apply not_automorphic
  refine ⟨e, ?_⟩
  change e (q (word 1 (FreeGroup.of 0) (FreeGroup.of 1))) =
    q (word 2 (FreeGroup.of 0) (FreeGroup.of 1)) at he
  rwa [map_word, map_word] at he

end MathlibExt.GroupTheory.FreeMetabelianSameDistributionKourovka19Problem94Wanted
