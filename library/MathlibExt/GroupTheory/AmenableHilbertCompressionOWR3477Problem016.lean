/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# An amenable group of Hilbert space compression below 1/2 (Oberwolfach Reports 27/2009)

Oberwolfach workshop Manifold Perspectives (2009), G. N. Arzhantseva, Uniform embeddings of groups
into a Hilbert space, open problem (ii): is there an amenable group of Hilbert space compression
value `< 1/2`?
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import MathlibExt.GroupTheory.AmenableGroup
import MathlibExt.GroupTheory.DiagonalSwitchGroup
import MathlibExt.GroupTheory.FiniteShearEstimate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted

@[expose] public section

/-!
Source: G. N. Arzhantseva, Uniform embeddings of groups into a Hilbert space, in Manifold
Perspectives, Oberwolfach Reports 6 (2009), no. 27, pp. 1527-1529, open problem (ii), p. 1529, DOI
10.4171/OWR/2009/27. UnsolvedMath record UM-30001267 (`OWR-3477-016`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

Groups are finitely generated with the word metric of a finite generating set `S` (graph distance in
`SimpleGraph.mulCayley S`); the source defines the compression `R(G)` as the supremum of the `α`
with `d(g, h)^α ≼ ‖f(g) - f(h)‖` over `1`-Lipschitz maps `f` into a separable Hilbert space, `≼`
read as `C d^α - D ≤ ‖f g - f h‖`. Attained exponents form a down-set, so `R(G) < 1/2` is stated as:
some `α < 1/2` is not attained (this also keeps finite groups, which attain every exponent, out).
Amenability is MathlibExt's Følner condition `IsAmenable`. Problems (i) (the compression of
Grigorchuk's group, open-ended), (iii) and (iv) of the same list are not formalized.
-/

/-- The word metric of `G` for the finite set `S`: the graph distance in the Cayley graph
`SimpleGraph.mulCayley S` (the length of a shortest word in `S ∪ S⁻¹` representing `g⁻¹ h` when
`S` generates `G`). -/
noncomputable def wordDist {G : Type*} [Group G] (S : Finset G) (g h : G) : ℝ :=
  ((SimpleGraph.mulCayley (S : Set G)).dist g h : ℝ)

/-- The exponent `α` is attained for `S`: some map `f : G → H` into a separable real Hilbert
space, `1`-Lipschitz for `d_S` (`‖f g - f h‖ ≤ d_S(g, h)`), and constants `C > 0`, `D` satisfy
`C d_S(g, h)^α - D ≤ ‖f g - f h‖` for all `g, h`. When `S` generates `G` and `α > 0`, the lower
bound grows without bound as `d_S(g, h)` tends to infinity. At `α = 0` a constant map
with `C = D = 1` qualifies,
even on `ℤ` with its usual word metric. When `G` is infinite and `S` generates `G`, the Hilbert
space compression of `G` is the supremum of the attained exponents. A finite group attains every
exponent, with `f = 0` and `D` large: for the trivial group and `S = ∅`, `C = 1` and `D = 0`
attain every `α > 0`. -/
def AttainsCompression (G : Type*) [Group G] (S : Finset G) (α : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (_ : TopologicalSpace.SeparableSpace H) (f : G → H) (C D : ℝ),
    0 < C ∧ (∀ g h, ‖f g - f h‖ ≤ wordDist S g h) ∧
      ∀ g h, C * wordDist S g h ^ α - D ≤ ‖f g - f h‖

/-- Arzhantseva's question (ii) (Oberwolfach Report 27/2009, p. 1529): there is a finitely generated
amenable group whose Hilbert space compression is less than `1/2`. Since the attained exponents form
a down-set (`d_S ≥ 1` off the diagonal), compression `< 1/2` means that some exponent `α < 1/2` is
not attained. -/
def amenableCompressionBelowHalf : Prop :=
  ∃ (G : Type) (_ : Group G) (S : Finset G), Subgroup.closure (S : Set G) = ⊤ ∧ IsAmenable G ∧
    ∃ α : ℝ, α < 1 / 2 ∧ ¬ AttainsCompression G S α

end

open Finset SimpleGraph
open scoped Pointwise

private theorem reachable {G : Type} [Group G] (S : Finset G)
    (hs : Subgroup.closure (S : Set G) = ⊤) (g x : G) :
    (mulCayley (S : Set G)).Reachable x (x * g) := by
  have hm : g ∈ Subgroup.closure (S : Set G) := hs.symm ▸ Subgroup.mem_top g
  induction hm using Subgroup.closure_induction_right with
  | one => rw [mul_one]
  | mul_right a _ b hb ih =>
    rw [← mul_assoc]
    by_cases he : x * a = x * a * b
    · rwa [← he]
    exact ih.trans (Adj.reachable ((mulCayley_adj' _ _ _).mpr ⟨he, b, hb, Or.inl rfl⟩))
  | mul_inv_cancel a _ b hb ih =>
    rw [← mul_assoc]
    by_cases he : x * a = x * a * b⁻¹
    · rwa [← he]
    exact ih.trans (Adj.reachable ((mulCayley_adj' _ _ _).mpr
      ⟨he, b, hb, Or.inr (inv_mul_cancel_right _ _).symm⟩))

private theorem walk_mem {G : Type} [Group G] [DecidableEq G] (S : Finset G)
    {x y : G} (w : (mulCayley (S : Set G)).Walk x y) :
    x⁻¹ * y ∈ (insert 1 (S ∪ S⁻¹)) ^ w.length := by
  induction w with
  | nil => simp
  | @cons x y z ha w ih =>
    have h : x⁻¹ * y ∈ insert 1 (S ∪ S⁻¹) := by
      apply mem_insert_of_mem
      rcases ((mulCayley_adj _ _ _).mp ha).2 with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inv'.mpr (by simpa using h))
    rw [Walk.length_cons, pow_succ']
    simpa only [mul_assoc, mul_inv_cancel_left] using mul_mem_mul h ih

-- Count words in the full group. No lower bound on an intrinsic subgroup distance would suffice.
private theorem far {G I : Type} [Group G] [Fintype I] (S : Finset G)
    (hs : Subgroup.closure (S : Set G) = ⊤) (hc : S.card ≤ 17) (t : I → G)
    (ht : Function.Injective t) (r : ℕ) (hr : 35 ^ r < Fintype.card I) :
    ∃ i, ∀ x, (r : ℝ) ≤ wordDist S x (x * t i) := by
  classical
  let B := insert 1 (S ∪ S⁻¹)
  have hB : B.card ≤ 35 := by
    have h := card_union_le S S⁻¹
    rw [card_inv] at h
    exact (card_insert_le _ _).trans (by omega)
  have hh : ∃ i, t i ∉ B ^ r := by
    by_contra! h
    have hu := card_le_card_of_injOn (s := univ) (t := B ^ r) t (fun i _ => h i) ht.injOn
    rw [card_univ] at hu
    exact hr.not_ge (hu.trans (card_pow_le.trans (Nat.pow_le_pow_left hB r)))
  obtain ⟨i, hi⟩ := hh
  refine ⟨i, fun x => ?_⟩
  obtain ⟨w, hw⟩ := (reachable S hs (t i) x).exists_walk_length_eq_dist
  unfold wordDist
  rw [← hw]
  apply Nat.cast_le.mpr
  by_contra! hl
  have hm := walk_mem S w
  rw [inv_mul_cancel_left] at hm
  exact hi (pow_subset_pow_right (show 1 ∈ B by simp [B]) hl.le hm)

private def q (n : ℕ) := 2 * 35 ^ (n ^ 8) + 1

private instance instNeZeroQ (n : ℕ) : NeZero (q n) := ⟨by unfold q; omega⟩

private abbrev R (n : ℕ) := ZMod (q n)
private abbrev V (n : ℕ) := R n × R n
private abbrev Label := Bool × Option (Fin 3) × Bool

private def basis (n : ℕ) (b : Bool) : V n := if b then (0, 1) else (1, 0)

private theorem span {n : ℕ} (v : V n) : ∃ a b : ℕ, v = a • basis n false + b • basis n true := by
  refine ⟨v.1.val, v.2.val, ?_⟩
  ext <;> simp [basis, nsmul_eq_mul]

private def shear (n : ℕ) (b : Bool) (j : Fin 3) : V n ≃+ V n :=
  let k := ((4 * (j.val + 1) : ℕ) : R n)
  { toFun := fun v => if b then (v.1, v.2 + k * v.1) else (v.1 + k * v.2, v.2)
    invFun := fun v => if b then (v.1, v.2 - k * v.1) else (v.1 - k * v.2, v.2)
    left_inv := by intro v; cases b <;> simp
    right_inv := by intro v; cases b <;> simp
    map_add' := by intro v w; cases b <;> ext <;> simp <;> ring }

private theorem shear_basis (n : ℕ) (b : Bool) (j : Fin 3) :
    shear n b j (basis n b) = basis n b ∧ shear n b j (basis n (!b)) =
      (4 * (j.val + 1)) • basis n b + basis n (!b) := by
  cases b <;> constructor <;> ext <;> simp [shear, basis, nsmul_eq_mul]

-- The square of a product of two parallel reflections translates by twice their offset.
private def offset (n : ℕ) (j : Option (Fin 3)) (x : R n) : R n :=
  match j with
  | none => -(35 : R n) ^ (n ^ 8)
  | some i => 2 * (i.val + 1 : R n) * x

private def reflect (n : ℕ) (i : Label) (v : V n) : V n :=
  let c (x : R n) := if i.2.2 then offset n i.2.1 x else 0
  if i.1 then (v.1, c v.1 - v.2) else (c v.2 - v.1, v.2)

private def lamp (i : Label) (n : ℕ) : Equiv.Perm (V n) :=
  let h : Function.Involutive (reflect n i) := by
    intro v
    unfold reflect
    cases i.1 <;> simp
  ⟨reflect n i, reflect n i, h, h⟩

private theorem lamp_sq (i : Label) (n : ℕ) : lamp i n ^ 2 = 1 := by
  rw [sq]
  exact Equiv.Perm.ext (lamp i n).left_inv

private def pair (n : ℕ) (b : Bool) (j : Option (Fin 3)) : Equiv.Perm (V n) :=
  let x := lamp (b, j, true) n
  let y := lamp (b, j, false) n
  x * y * x⁻¹ * y⁻¹

private theorem pair_translation (n : ℕ) (b : Bool) :
    pair n b none = Equiv.addLeft (basis n b) := by
  have h : 2 * (35 : R n) ^ (n ^ 8) + 1 = 0 := by
    have hz : ((2 * 35 ^ (n ^ 8) + 1 : ℕ) : R n) = 0 := ZMod.natCast_self (q n)
    push_cast at hz
    exact hz
  apply Equiv.Perm.ext
  intro v
  change _ = basis n b + v
  cases b <;> ext <;>
    simp [pair, Equiv.Perm.inv_def, lamp, reflect, offset, basis] <;> linear_combination -h

private theorem pair_shear (n : ℕ) (b : Bool) (j : Fin 3) :
    pair n b (some j) = (shear n b j).toEquiv := by
  apply Equiv.Perm.ext
  intro v
  cases b <;> ext <;>
    simp [pair, Equiv.Perm.inv_def, lamp, reflect, offset, shear] <;> ring

private theorem many (n : ℕ) : 35 ^ (n ^ 8) < Fintype.card (V n) := by
  rw [Fintype.card_prod, ZMod.card]
  exact lt_of_lt_of_le (show 35 ^ (n ^ 8) < q n by unfold q; omega)
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _)))

private theorem collapse {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset G) (hs : Subgroup.closure (S : Set G) = ⊤) (hc : S.card ≤ 17)
    (f : G → E) (hf : ∀ x y, ‖f x - f y‖ ≤ wordDist S x y) (n : ℕ)
    (H : Subgroup (Equiv.Perm (V n))) (e : H →* G) (he : Function.Injective e)
    (hp : ∀ b j, ∃ g : H, g.val = pair n b j ∧
      ∀ x, (mulCayley (S : Set G)).dist x (x * e g) ≤ 128 * n) :
    ∃ x y, (n : ℝ) ^ 8 ≤ wordDist S x y ∧ ‖f x - f y‖ ≤ 1280000 * n := by
  classical
  let := Fintype.ofFinite H
  choose u hu hd using hp
  have ht (b : Bool) : (u b none).val = Equiv.addLeft (basis n b) :=
    (hu b none).trans (pair_translation n b)
  have hm (v : V n) : Equiv.addLeft v ∈ H := by
    obtain ⟨a, b, rfl⟩ := span v
    rw [Equiv.addLeft_add, ← Equiv.nsmul_addLeft, ← Equiv.nsmul_addLeft, ← ht, ← ht]
    exact H.mul_mem (H.pow_mem (u false none).property _) (H.pow_mem (u true none).property _)
  let T (v : V n) : H := ⟨Equiv.addLeft v, hm v⟩
  have hT (v w : V n) : T (v + w) = T v * T w := Subtype.ext (Equiv.addLeft_add v w)
  have hTi : Function.Injective (fun v => e (T v)) := by
    intro v w hv
    have h : Equiv.addLeft v = Equiv.addLeft w := congrArg Subtype.val (he hv)
    have heq : v + 0 = w + 0 := congrArg (fun p : Equiv.Perm (V n) => p 0) h
    exact add_right_cancel heq
  let g (b : Bool) (j : Fin 3) := u b (some j)
  have hg (b : Bool) (j : Fin 3) (v : V n) : g b j * T v = T (shear n b j v) * g b j := by
    apply Subtype.ext
    change (u b (some j)).val * Equiv.addLeft v = Equiv.addLeft _ * (u b (some j)).val
    rw [hu, pair_shear]
    exact Equiv.Perm.ext fun w => map_add (shear n b j) v w
  obtain ⟨v, hv⟩ := far S hs hc _ hTi _ (many n)
  let F (h : H) := f (e h)
  let B := (Fintype.card H : ℝ) * (128 * (n : ℝ)) ^ 2
  have hub (b : Bool) (j : Option (Fin 3)) :
      (∑ h, ‖F (h * u b j) - F h‖ ^ 2) ≤ B := by
    calc
      _ ≤ ∑ _h : H, (128 * (n : ℝ)) ^ 2 := by
        apply sum_le_sum
        intro h _
        rw [norm_sub_rev]
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        apply (hf (e h) (e (h * u b j))).trans
        rw [map_mul, wordDist]
        exact_mod_cast hd b j (e h)
      _ = B := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h₁ : (∑ b, ∑ h, ‖F (h * T (basis n b)) - F h‖ ^ 2) ≤ 2 * B := by
    have ht' (b : Bool) : T (basis n b) = u b none := Subtype.ext (ht b).symm
    simp only [Fintype.sum_bool, ht', two_mul]
    exact add_le_add (hub true none) (hub false none)
  have h₂ : (∑ j, ∑ b, ∑ h, ‖F (h * g b j) - F h‖ ^ 2) ≤ 6 * B := by
    calc
      _ ≤ ∑ _j : Fin 3, ∑ _b : Bool, B :=
        sum_le_sum fun j _ => sum_le_sum fun b _ => hub b (some j)
      _ = 6 * B := by simp [sum_const, nsmul_eq_mul]; ring
  have h₃ := FiniteShear.energy_le (basis n) (shear n) (shear_basis n) T hT g hg F v (span v)
  have hup : (∑ h, ‖F (h * T v) - F h‖ ^ 2) ≤ ∑ _h : H, (1280000 * (n : ℝ)) ^ 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hp' : 0 ≤ B := by unfold B; positivity
    have hb : (Fintype.card H : ℝ) * (1280000 * (n : ℝ)) ^ 2 = 100000000 * B := by
      unfold B; ring
    rw [hb]
    linarith only [h₁, h₂, h₃, hp']
  have hex : ∃ h, ‖F (h * T v) - F h‖ ≤ 1280000 * n := by
    by_contra! hl
    apply hup.not_gt
    exact sum_lt_sum_of_nonempty univ_nonempty fun h _ =>
      (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr (hl h)
  obtain ⟨h, hh⟩ := hex
  refine ⟨e h, e (h * T v), ?_, by rw [norm_sub_rev]; exact hh⟩
  rw [map_mul]
  simpa only [Nat.cast_pow] using hv (e h)

private theorem scale {C D : ℝ} (hC : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ 1280000 * (n : ℝ) < C * ((n : ℝ) ^ 8) ^ (1 / 4 : ℝ) - D := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1280000 + |D|) / C)
  have hn' := (div_lt_iff₀ hC).mp hn
  have hp : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hn'
    linarith [abs_nonneg D]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hp
  have he : ((n : ℝ) ^ 8) ^ (1 / 4 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast_mul (by positivity),
      show ((8 : ℕ) : ℝ) * (1 / 4) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨n, hp, ?_⟩
  rw [he]
  linarith only [le_abs_self D, mul_le_mul_of_nonneg_right h1 (abs_nonneg D),
    mul_lt_mul_of_pos_right hn' (show (0 : ℝ) < n by exact_mod_cast hp)]

/--
Resolved true: Austin (Theorem 1.1) constructs a finitely generated amenable group with no
`1`-Lipschitz embedding into `L₂` (a separable Hilbert space) with positive compression exponent, so
its Hilbert space compression is `0 < 1/2`. Source: G. N. Arzhantseva, Uniform embeddings of groups
into a Hilbert space, in Manifold Perspectives, Oberwolfach Reports 6 (2009), no. 27, pp. 1527-1529,
open problem (ii), p. 1529, DOI 10.4171/OWR/2009/27; resolution: T. Austin, Amenable groups with
very poor compression into Lebesgue spaces, Duke Math. J. 159 (2011), 187-222, DOI
10.1215/00127094-1415860, arXiv:0909.2047, Theorem 1.1: there is a finitely generated amenable group
that does not admit any embedding into L_p with a positive compression exponent for any p ∈ [1, ∞)
(abstract: no coarse 1-Lipschitz embedding with positive compression exponent, answering a question
of Arzhantseva, Guba and Sapir); for p = 2 its Hilbert space compression is 0,
https://arxiv.org/abs/0909.2047.
-/
public theorem amenableCompressionBelowHalf_holds : amenableCompressionBelowHalf := by
  obtain ⟨G, inst, S, hs, ha, hc, h⟩ := DiagonalSwitch.exists_group
    (D := fun n => Equiv.Perm (V n)) lamp (by decide) lamp_sq
  refine ⟨G, inst, S, hs, ha, 1 / 4, by norm_num, ?_⟩
  rintro ⟨E, _, _, _, _, f, C, D, hC, hf, hl⟩
  obtain ⟨n, hn, hscale⟩ := scale (D := D) hC
  obtain ⟨H, e, he, hp⟩ := h n hn
  obtain ⟨x, y, hd, hu⟩ := collapse S hs hc f hf n H e he
    (fun b j => hp (b, j, true) (b, j, false) (by simp))
  have hpow := Real.rpow_le_rpow (by positivity) hd (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  linarith only [hscale, mul_le_mul_of_nonneg_left hpow hC.le, hl x y, hu]

end MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted
