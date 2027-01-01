/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.AdditiveControl

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic
import MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.MonomialRecurrence

/-!
# Straightening partial families of characters on grids

**Indexed-grid estimate.** Let `p > 0`, `16 ≤ B`, `d ≤ B` and `2 ≤ L`. Let `S ⊆ (ZMod p)^d`, and let
`r` assign a character of `ZMod p` to every point of `(ZMod p)^d`, in such a way that on every
axis-parallel line the graph of `r` over `S` has at most `B p` differences. Then there are
`z ∈ (ZMod p)^d`, a step `q` with `0 < q ≤ (B L) ^ 2 ^ B ^ (128 * 32 ^ d * 16384 ^ d)`, and a set of
indices `V ⊆ [0, L)^d` whose density in `[0, L)^d` is at least that of `S` in `(ZMod p)^d` less
`1 / B`, such that for every `x ∈ V` the point `z + q x` belongs to `S` and its character
`r (z + q x)` takes a value within `1 / L ^ 2` of `1` at `q`. Different indices may give the same
point. This is an auxiliary result for `MathlibExt.Combinatorics.Additive.SzemerediGowersBound`.
-/

open scoped BigOperators ComplexConjugate Pointwise
open Finset

namespace MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal

section

variable {X : Type*} [Fintype X]

open Classical in
-- The density of the set of points at which `W` holds.
private noncomputable def density (W : X → Prop) : ℝ := dens {x | W x}

open Classical in
private lemma density_eq_expect (W : X → Prop) : density W = 𝔼 x, if W x then 1 else 0 := by
  rw [density, ← expect_indicator_one]
  exact expect_congr rfl fun x _ => by by_cases h : W x <;> simp [h]

private lemma density_mono {W V : X → Prop} (h : ∀ x, W x → V x) : density W ≤ density V := by
  classical
  exact NNRat.cast_le.mpr (dens_le_dens (monotone_filter_right _ fun x _ => h x))

private lemma density_exists_le {ι : Type*} (W : ι → X → Prop) (A : Finset ι) :
    density (fun x => ∃ i ∈ A, W i x) ≤ ∑ i ∈ A, density (W i) := by
  classical
  have h := (NNRat.cast_le (K := ℝ)).mpr
    (dens_biUnion_le (s := A) (t := fun i => univ.filter (W i)))
  rw [NNRat.cast_sum] at h
  refine le_trans (le_of_eq ?_) h
  unfold density; congr 2; ext x; simp

private lemma density_le_add (W P : X → Prop) :
    density W ≤ density (fun x => W x ∧ ¬ P x) + density P := by
  classical
  have h : univ.filter (fun x => W x ∧ ¬ P x) = univ.filter W \ univ.filter P := by ext x; simp
  simp only [density, h, ← NNRat.cast_add]
  exact NNRat.cast_le.mpr dens_le_dens_sdiff_add_dens

end

section

-- The integer grid `[0, M)^d`.
private abbrev Grid (d M : ℕ) := Fin d → Fin M

variable {d M L N : ℕ}

-- A partial map, given by its domain and a value at every point.
private structure PartialMap (X H : Type*) where
  domain : X → Prop
  value : X → H

-- A translated and dilated copy of `[0, L)^d` inside `[0, M)^d`.
private structure Subgrid (d M L : ℕ) where
  base : Fin d → ℕ
  step : ℕ
  pos : 0 < step
  span : L * step ≤ M
  fits : ∀ i, ∀ n : Fin L, base i + n.val * step < M

namespace Subgrid

-- The embedding of the small grid.
private def emb (P : Subgrid d M L) (x : Grid d L) : Grid d M :=
  fun i => ⟨P.base i + (x i).val * P.step, P.fits i (x i)⟩

-- The composition of two subgrids.
private def comp (P : Subgrid d M L) (Q : Subgrid d L N) : Subgrid d M N where
  base := fun i => P.base i + Q.base i * P.step
  step := Q.step * P.step
  pos := Nat.mul_pos Q.pos P.pos
  span := by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ Q.span).trans P.span
  fits := by
    intro i n
    have h := P.fits i ⟨Q.base i + n.val * Q.step, Q.fits i n⟩
    simpa only [add_mul, mul_assoc, add_assoc] using h

private lemma emb_comp (P : Subgrid d M L) (Q : Subgrid d L N) (x : Grid d N) :
    (P.comp Q).emb x = P.emb (Q.emb x) := by
  funext i
  apply Fin.ext
  simp [comp, emb, add_mul, mul_assoc, add_assoc]

end Subgrid

private lemma tile [NeZero M] [NeZero L] (W : Grid d M → Prop) {q : ℕ} (hq : 0 < q)
    (hlen : L * q ≤ M) :
    ∃ P : Subgrid d M L, P.step = q ∧
      density W ≤ density (fun x => W (P.emb x)) + (d : ℝ) * (L * q) / M := by
  classical
  let edge (z : Grid d M) (i : Fin d) : Prop := M - L * q ≤ (z i).val
  let a (x : Grid d L) : Grid d M :=
    fun i => ⟨(x i).val * q, (Nat.mul_lt_mul_of_pos_right (x i).isLt hq).trans_le hlen⟩
  let val (z : Grid d M) := density fun x : Grid d L => W (z + a x)
  have he : (𝔼 z, val z) = density W := by
    simp only [val, density_eq_expect]
    rw [expect_comm]
    have hx (x : Grid d L) :
        (𝔼 z, if W (z + a x) then (1 : ℝ) else 0) = 𝔼 z, if W z then 1 else 0 :=
      Fintype.expect_equiv (Equiv.addRight (a x)) _ _ fun _ => rfl
    simp_rw [hx]; simp
  have hm : 0 < M := NeZero.pos M
  have hbound (i : Fin d) : (𝔼 z, if edge z i then (1 : ℝ) else 0) ≤ (L : ℝ) * q / M := by
    rw [← expect_expect_update _ i]
    refine expect_le univ_nonempty fun z _ => ?_
    rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hc : (univ.filter fun y : Fin M => edge (Function.update z i y) i).card ≤
        (Ico (M - L * q) M).card := by
      refine card_le_card_of_injOn Fin.val (fun y hy => mem_Ico.mpr ⟨?_, y.isLt⟩)
        Fin.val_injective.injOn
      simpa [edge] using (mem_filter.mp hy).2
    rw [Nat.card_Ico, Nat.sub_sub_self hlen] at hc
    exact_mod_cast hc
  have hh : (𝔼 z, ∑ i, if edge z i then (1 : ℝ) else 0) ≤ (d : ℝ) * (L * q) / M := by
    rw [expect_sum_comm]
    refine (sum_le_sum (fun i _ => hbound i)).trans_eq ?_
    simp; ring
  by_cases hsmall : density W ≤ (d : ℝ) * (L * q) / M
  · let P : Subgrid d M L := ⟨fun _ => 0, q, hq, hlen, fun i n => by
      rw [zero_add]; exact (Nat.mul_lt_mul_of_pos_right n.isLt hq).trans_le hlen⟩
    exact ⟨P, rfl, hsmall.trans (le_add_of_nonneg_left (NNRat.cast_nonneg _))⟩
  let f (z : Grid d M) := val z - ∑ i, if edge z i then (1 : ℝ) else 0
  have hs : density W - (d : ℝ) * (L * q) / M ≤ 𝔼 z, f z := by
    unfold f
    rw [expect_sub_distrib, he]
    linarith
  obtain ⟨z, _, hz⟩ := exists_le_of_le_expect univ_nonempty hs
  have hgood (i : Fin d) : (z i).val < M - L * q := by
    by_contra! hi
    have h1 : 1 ≤ ∑ j, if edge z j then (1 : ℝ) else 0 := by
      apply le_trans _ (single_le_sum (fun j _ => by positivity) (mem_univ i))
      exact (ite_eq_left (show edge z i from hi)).ge
    have h2 : val z ≤ 1 := by unfold val density; exact_mod_cast dens_le_one
    unfold f at hz; linarith
  let P : Subgrid d M L := ⟨fun i => (z i).val, q, hq, hlen, fun i n => by
    have := hgood i; have := Nat.mul_le_mul_right q n.isLt.le; omega⟩
  have hP (x : Grid d L) : P.emb x = z + a x := by
    funext i
    apply Fin.ext
    have hh := P.fits i (x i)
    have hlt : (x i).val * q < M := (Nat.mul_lt_mul_of_pos_right (x i).isLt hq).trans_le hlen
    simp only [Pi.add_apply, Fin.val_add, a]
    exact (Nat.mod_eq_of_lt hh).symm
  refine ⟨P, rfl, ?_⟩
  simp_rw [hP]
  have h0 : 0 ≤ ∑ i, if edge z i then (1 : ℝ) else 0 := by positivity
  change _ ≤ val z + _
  unfold f at hz; linarith

end

section

variable {p : ℕ} {H : Type*} [AddCommGroup H]

private lemma seminorm_nsmul_le (ρ : AddGroupSeminorm H) (n : ℕ) (x : H) :
    ρ (n • x) ≤ n * ρ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (map_add_le_add ρ _ _).trans (add_le_add ih le_rfl)

private lemma seminorm_sub_sub_le (ρ : AddGroupSeminorm H) (u v x y : H) :
    ρ (u - v - (x - y)) ≤ ρ (u - x) + ρ (v - y) := by
  rw [show u - v - (x - y) = u - x - (v - y) by abel]; exact map_sub_le_add ρ _ _

-- The characters of `ZMod p`.
private abbrev Phase (p : ℕ) := AddChar (ZMod p) ℂ

-- The distance from `1` of the value of a character at the residue of `q`.
private noncomputable def gaugeAt [NeZero p] (q : ℕ) : AddGroupSeminorm (Phase p) where
  toFun φ := ‖φ q - 1‖
  map_zero' := by simp
  add_le' φ ψ := by
    have he : (φ + ψ) q - 1 = (φ q - 1) * ψ q + (ψ q - 1) := by rw [AddChar.add_apply]; ring
    rw [he]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, ψ.norm_apply, mul_one]
  neg' φ := by
    rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]
    simpa using Complex.norm_conj (φ q - 1)

private lemma gaugeAt_apply [NeZero p] (q : ℕ) (φ : Phase p) : gaugeAt q φ = ‖φ q - 1‖ := rfl

private lemma gauge_mult [NeZero p] (φ : Phase p) (q n : ℕ) :
    gaugeAt q (n • φ) = gaugeAt (n * q) φ := by
  rw [gaugeAt_apply, gaugeAt_apply, AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    Nat.cast_mul]

end

section

variable {p d L M N s R c : ℕ}

-- The partial map depends only on the coordinates in `J`.
private def PartialMap.uses {U H : Type*} (f : PartialMap (Fin d → U) H) (J : Finset (Fin d)) :=
  ∀ x y, (∀ i ∈ J, x i = y i) → (f.domain x ↔ f.domain y) ∧ f.value x = f.value y

-- The partial map obtained by fixing the `i`-th coordinate at `v`.
private def PartialMap.freeze {U H : Type*} (f : PartialMap (Fin d → U) H) (i : Fin d) (v : U) :
    PartialMap (Fin d → U) H :=
  ⟨fun x => f.domain (Function.update x i v), fun x => f.value (Function.update x i v)⟩

private lemma PartialMap.uses.freeze {U H : Type*} {f : PartialMap (Fin d → U) H}
    {J : Finset (Fin d)} (h : f.uses J) (i : Fin d) (v : U) : (f.freeze i v).uses (J.erase i) := by
  intro x y he
  apply h
  intro j hj
  by_cases hij : j = i
  · simp [hij]
  · simp [Function.update_of_ne hij, he j (mem_erase.mpr ⟨hij, hj⟩)]

-- A partial map from a grid to the characters of `ZMod p`.
private abbrev Cell (p d M : ℕ) := PartialMap (Grid d M) (Phase p)

-- The error `M ^ (-R)`.
private noncomputable def err (M R : ℕ) := ((M : ℝ) ^ R)⁻¹

-- On the domain, the values along each axis-parallel line are affine up to `M ^ (-R)`, as measured
-- at `1`.
private def Affine [NeZero p] (f : Cell p d M) (R : ℕ) :=
  ∀ (x : Grid d M) (i : Fin d), ∃ a b : Phase p,
    ∀ n : Fin M, f.domain (Function.update x i n) →
      gaugeAt 1 (f.value (Function.update x i n) - (a + n.val • b)) ≤ err M R

private lemma Affine.freeze [NeZero p] {f : Cell p d M} (h : Affine f R) (i : Fin d) (v : Fin M) :
    Affine (f.freeze i v) R := by
  intro x j
  by_cases hj : j = i
  · subst j
    refine ⟨f.value (Function.update x i v), 0, fun n _ => ?_⟩
    simp [PartialMap.freeze, err]
  obtain ⟨a, b, hab⟩ := h (Function.update x i v) j
  refine ⟨a, b, fun n hn => ?_⟩
  simpa only [PartialMap.freeze, Function.update_comm hj] using hab n (by
    simpa only [PartialMap.freeze, Function.update_comm hj] using hn)

-- The restriction to a subgrid, with the values multiplied by the `s`-th power of its step.
private noncomputable def PartialMap.pull (f : Cell p d M) (P : Subgrid d M L) (s : ℕ) :
    Cell p d L :=
  ⟨fun x => f.domain (P.emb x), fun x => P.step ^ s • f.value (P.emb x)⟩

private lemma PartialMap.uses.pull {f : Cell p d M} {J : Finset (Fin d)} (h : f.uses J)
    (P : Subgrid d M L) (s : ℕ) : (f.pull P s).uses J := by
  intro x y he
  have hh := h (P.emb x) (P.emb y) (fun i hi => by simp only [Subgrid.emb, he i hi])
  exact ⟨hh.1, congrArg (fun z => P.step ^ s • z) hh.2⟩

private lemma Subgrid.emb_update (P : Subgrid d M L) (x : Grid d L) (i : Fin d) (v : Fin L) :
    P.emb (Function.update x i v) =
      Function.update (P.emb x) i ⟨P.base i + v.val * P.step, P.fits i v⟩ := by
  funext j
  by_cases h : j = i
  · subst j; simp [emb]
  · simp [Function.update_of_ne h, emb]

private lemma PartialMap.pull_comp (f : Cell p d M) (P : Subgrid d M L) (Q : Subgrid d L N)
    (s : ℕ) :
    f.pull (P.comp Q) s = (f.pull P s).pull Q s := by
  simp only [pull, Subgrid.emb_comp, show (P.comp Q).step = Q.step * P.step by
    rfl, mul_pow, mul_smul]

private lemma err_mul {q M L s R : ℕ} (hl : 0 < L) (hq : 0 < q) (h : L * q ≤ M) (hs : s ≤ R) :
    ((q ^ s : ℕ) : ℝ) * err M R ≤ err L R := by
  have hm := (Nat.mul_pos hl hq).trans_le h
  have h1 := (Nat.mul_le_mul_left (L ^ R) (Nat.pow_le_pow_right hq hs)).trans
    (le_trans (mul_pow L q R).symm.le (Nat.pow_le_pow_left h R))
  unfold err
  field_simp
  exact_mod_cast (by simpa [mul_comm] using h1 : q ^ s * L ^ R ≤ M ^ R)

private lemma Affine.pull [NeZero p] [NeZero L] {f : Cell p d M} (h : Affine f R) (hs : s ≤ R)
    (P : Subgrid d M L) : Affine (f.pull P s) R := by
  intro x i
  obtain ⟨a, b, hab⟩ := h (P.emb x) i
  refine ⟨P.step ^ s • (a + P.base i • b), P.step ^ s • (P.step • b), fun n hn => ?_⟩
  simp only [PartialMap.pull, Subgrid.emb_update] at hn ⊢
  have hh := hab _ hn
  apply le_trans _ (err_mul (NeZero.pos L) P.pos P.span hs)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  refine le_trans (le_of_eq ?_) (seminorm_nsmul_le _ _ _)
  rw [smul_sub, add_smul, mul_smul, ← add_assoc]
  simp only [smul_add, smul_comm (P.step ^ s) n.val]

-- At the points of `W` in the domain, the values are within `M ^ (-c)` of the trivial character
-- at `1`.
private def Settled [NeZero p] (f : Cell p d M) (W : Grid d M → Prop) (c : ℕ) :=
  ∀ x, W x → f.domain x → gaugeAt 1 (f.value x) ≤ err M c

end

section

variable {p d B M : ℕ}

-- The part of the domain on the line through `x` in direction `i`.
private def lineDom (f : Cell p d M) (i : Fin d) (x : Grid d M) (v : Fin M) :=
  f.domain (Function.update x i v)

-- Every map in `A` that is defined at `x` is defined at two nearby points over `C` of the line
-- through `x` in direction `i`.
private def Anchored (A : Finset (Cell p d M)) (K : ℕ) (i : Fin d) (C : Finset (Fin M))
    (x : Grid d M) :=
  ∀ f ∈ A, f.domain x → PairAt K (lineDom f i x) C

private lemma find_pairs [NeZero M] (A : Finset (Cell p d M)) (i : Fin d) (W : Grid d M → Prop)
    (hb : 16 ≤ B) (hm : B ^ 5 ≤ M) (ha : A.card ≤ B) :
    ∃ C : Finset (Fin M), ∃ V : Grid d M → Prop, C.card ≤ B ^ 14 ∧
      density W ≤ density V + err B 2 ∧ ∀ x, V x → W x ∧ Anchored A (B ^ 5) i C x := by
  classical
  choose C hc hbound using fun f : Cell p d M => pair_samples (lineDom f i) hb hm
  let bad (f : Cell p d M) (x : Grid d M) := f.domain x ∧ ¬ PairAt (B ^ 5) (lineDom f i x) (C f)
  have hbad (f : Cell p d M) : density (bad f) ≤ 3 / (B : ℝ) ^ 4 := by
    rw [density_eq_expect, ← expect_expect_update _ i]
    apply le_trans _ (hbound f)
    refine expect_le_expect fun x _ => le_of_eq ?_
    have hu (n : Fin M) : lineDom f i (Function.update x i n) = lineDom f i x := by
      funext m; simp [lineDom]
    simp only [bad, hu]
    split_ifs with h
    · simp [h]
    · simp only [h, not_false_eq_true, and_true]
      exact (density_eq_expect _).symm
  let U := A.biUnion C
  let V (x : Grid d M) := W x ∧ ¬ ∃ f ∈ A, bad f x
  refine ⟨U, V, ?_, ?_, ?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum (fun f _ => hc f)).trans (by
      rw [sum_const, smul_eq_mul, pow_succ' B 13]; gcongr))
  · apply (density_le_add W (fun x => ∃ f ∈ A, bad f x)).trans
    apply add_le_add le_rfl
    apply (density_exists_le bad A).trans
    apply (sum_le_sum (fun f _ => hbad f)).trans
    rw [sum_const, nsmul_eq_mul]
    have hbr : (16 : ℝ) ≤ B := by exact_mod_cast hb
    have hb0 : 0 < B := by omega
    have har : (A.card : ℝ) ≤ B := by exact_mod_cast ha
    unfold err; field_simp; nlinarith
  · rintro x ⟨hw, hb'⟩
    refine ⟨hw, fun f hf hfx => ?_⟩
    have hp : PairAt (B ^ 5) (lineDom f i x) (C f) := by
      by_contra hh
      exact hb' ⟨f, hf, hfx, hh⟩
    obtain ⟨l, hl, r, hr, ht⟩ := hp
    exact ⟨l, mem_biUnion.mpr ⟨f, hf, hl⟩, r, mem_biUnion.mpr ⟨f, hf, hr⟩, ht⟩

open Classical in
-- The partial maps obtained from those in `A` by fixing the `i`-th coordinate at a point of `C`.
private noncomputable def slices (A : Finset (Cell p d M)) (i : Fin d) (C : Finset (Fin M)) :=
  (A ×ˢ C).image (fun t => t.1.freeze i t.2)

private lemma slice_mem {A : Finset (Cell p d M)} {i : Fin d} {C : Finset (Fin M)} {f : Cell p d M}
    {v : Fin M} (hf : f ∈ A) (hv : v ∈ C) : f.freeze i v ∈ slices A i C := by
  classical
  exact mem_image.mpr ⟨(f, v), mem_product.mpr ⟨hf, hv⟩, rfl⟩

private lemma slice_size {A : Finset (Cell p d M)} {i : Fin d} {C : Finset (Fin M)}
    (ha : A.card ≤ B) (hc : C.card ≤ B ^ 14) : (slices A i C).card ≤ B ^ 16 := by
  classical
  apply card_image_le.trans
  rw [card_product]
  apply (Nat.mul_le_mul ha hc).trans
  rw [← pow_succ' B 14, pow_succ B 15]
  by_cases h : B = 0
  · simp [h]
  · exact Nat.le_mul_of_pos_right _ (by omega)

end

section

variable {p d L M V s R c : ℕ} {H : Type*} [AddCommGroup H]

private lemma affine_pair (ρ : AddGroupSeminorm H) {f : ℕ → H} {a b : H} {ε : ℝ} {x y : ℕ}
    (hle : x ≤ y) (hx : ρ (f x - (a + x • b)) ≤ ε) (hy : ρ (f y - (a + y • b)) ≤ ε) :
    ρ (f y - f x - (y - x) • b) ≤ ε + ε := by
  have he : a + y • b - (a + x • b) = (y - x) • b := by
    rw [add_sub_add_left_eq_sub, sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel hle]
  rw [← he]
  exact (seminorm_sub_sub_le ρ _ _ _ _).trans (add_le_add hy hx)

private lemma transport (ρ : AddGroupSeminorm H) {f : ℕ → H} {a b : H} {ε η : ℝ} {x y u v q r k : ℕ}
    (hxy : x ≤ y) (huv : u ≤ v) (he : y - x = k * q * (v - u)) (hx : ρ (f x - (a + x • b)) ≤ ε)
    (hy : ρ (f y - (a + y • b)) ≤ ε) (hu : ρ (f u - (a + u • b)) ≤ ε)
    (hv : ρ (f v - (a + v • b)) ≤ ε) (h1 : ρ (q ^ (s + 1) • f u) ≤ η)
    (h2 : ρ (q ^ (s + 1) • f v) ≤ η) :
    ρ ((r * q) ^ s • (f y - f x)) ≤
      (↑((r * q) ^ s) : ℝ) * (ε + ε) + (↑(r ^ s * k) : ℝ) *
        (η + η + (↑(q ^ (s + 1)) : ℝ) * (ε + ε)) := by
  have h3 := affine_pair ρ hxy hx hy
  have h4 := affine_pair ρ huv hu hv
  have h5 : ρ (q ^ (s + 1) • ((v - u) • b)) ≤ η + η + (↑(q ^ (s + 1)) : ℝ) * (ε + ε) := by
    let t := q ^ (s + 1)
    have h6 := (seminorm_nsmul_le ρ t _).trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
    rw [smul_sub, map_sub_rev] at h6
    have h7 : ρ (t • (f v - f u)) ≤ η + η := by
      rw [smul_sub]
      exact (map_sub_le_add ρ _ _).trans (add_le_add h2 h1)
    have hh := (le_map_sub_add_map_sub ρ (t • ((v - u) • b)) (t • (f v - f u)) 0).trans
      (add_le_add h6 (by simpa using h7))
    simpa [add_comm, t] using hh
  have h6 := (seminorm_nsmul_le ρ ((r * q) ^ s) _).trans
    (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  rw [smul_sub] at h6
  have h7 := (seminorm_nsmul_le ρ (r ^ s * k) _).trans
    (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _))
  have he' : (r * q) ^ s • ((y - x) • b) = (r ^ s * k) • (q ^ (s + 1) • ((v - u) • b)) := by
    rw [he]
    simp only [← mul_smul]
    congr 1
    rw [mul_pow, pow_succ]; ring
  rw [← he'] at h7
  have ht := le_map_sub_add_map_sub ρ ((r * q) ^ s • (f y - f x)) ((r * q) ^ s • ((y - x) • b)) 0
  rw [sub_zero, sub_zero] at ht
  exact ht.trans (add_le_add h6 h7)

private lemma transport_err {M L q r k : ℕ} (hl : 6 ≤ L) (hq : 0 < q) (hqM : L * q ≤ M) (hr : r ≤ L)
    (hk : k ≤ L) (hR : c + s + 4 ≤ R) :
    (↑((r * q) ^ s) : ℝ) * (err M R + err M R) +
      (↑(r ^ s * k) : ℝ) *
        (err L (c + s + 4) + err L (c + s + 4) + (↑(q ^ (s + 1)) : ℝ) * (err M R + err M R)) ≤
        err L (c + 1) := by
  let η := err L (c + s + 4)
  have hl0 : 0 < L := by omega
  have hη : 0 ≤ η := by unfold η err; positivity
  have he1 : err L R ≤ η := by
    unfold η err
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hR)
  have h1 := (err_mul hl0 hq hqM (show s ≤ R by omega)).trans he1
  have h2 := (err_mul hl0 hq hqM (show s + 1 ≤ R by omega)).trans he1
  have h3 : (r : ℝ) ^ s ≤ (L : ℝ) ^ (s + 1) := by
    exact_mod_cast (Nat.pow_le_pow_left hr s).trans
      (Nat.pow_le_pow_right hl0 (by omega : s ≤ s + 1))
  have h4 : (↑(r ^ s * k) : ℝ) ≤ (L : ℝ) ^ (s + 1) := by
    rw [pow_succ]; exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hr s) hk
  have h5 : 6 * ((L : ℝ) ^ (s + 1) * η) ≤ err L (c + 1) := by
    unfold η err
    rw [show c + s + 4 = s + 1 + (c + 1) + 2 by
      omega, pow_add (L : ℝ) (s + 1 + (c + 1)) 2, pow_add (L : ℝ) (s + 1) (c + 1)]
    field_simp
    nlinarith [show (6 : ℝ) ≤ L by exact_mod_cast hl]
  apply le_trans _ h5
  have h6 := mul_le_mul h3 h1 (by unfold err; positivity) (by positivity)
  have h7 :=
    mul_le_mul h4 (show η + η + (↑(q ^ (s + 1)) : ℝ) * (err M R + err M R) ≤ 4 * η by linarith)
    (by unfold err; positivity) (by positivity)
  rw [mul_pow, Nat.cast_mul, Nat.cast_pow]
  unfold η at *
  linarith only [h6, h7]

private lemma Grid.transport [NeZero p] [NeZero M] {f : Cell p d M} (hf : Affine f R) {q r K : ℕ}
    (hq : 0 < q) (hqM : L * q ≤ M) (hl : 6 ≤ L) (hr : r ≤ L) (hR : c + s + 4 ≤ R) {i : Fin d}
    (z : Grid d M) {u v x y : Fin M} (huv : u.val < v.val) (hg : v.val - u.val ≤ K)
    (hd : ∀ j, 0 < j → j ≤ K → j ∣ r) (hgap : ∃ k ≤ L, y.val = x.val + k * q ∧ r ∣ k)
    (hx : lineDom f i z x) (hy : lineDom f i z y) (hu : lineDom f i z u) (hv : lineDom f i z v)
    (h1 : gaugeAt 1 (q ^ (s + 1) • f.value (Function.update z i u)) ≤ err L (c + s + 4))
    (h2 : gaugeAt 1 (q ^ (s + 1) • f.value (Function.update z i v)) ≤ err L (c + s + 4)) :
    gaugeAt 1 ((r * q) ^ s • (f.value (Function.update z i y) - f.value (Function.update z i x))) ≤
      err L (c + 1) := by
  obtain ⟨k, hk, hk', hd'⟩ := hgap
  have hdv := (hd _ (by omega : 0 < v.val - u.val) hg).trans hd'
  let t := k / (v.val - u.val)
  have ht : t ≤ L := (Nat.div_le_self _ _).trans hk
  have he : y.val - x.val = t * q * (v.val - u.val) := by
    rw [mul_right_comm, Nat.div_mul_cancel hdv, hk', Nat.add_sub_cancel_left]
  let g (n : ℕ) := f.value (Function.update z i (Fin.ofNat M n))
  have ge (v : Fin M) : g v.val = f.value (Function.update z i v) := by simp [g]
  obtain ⟨a, b, hab⟩ := hf z i
  have h3 (n : Fin M) (hn : lineDom f i z n) : gaugeAt 1 (g n.val - (a + n.val • b)) ≤ err M R := by
    rw [ge]; exact hab _ hn
  rw [← ge] at h1 h2
  rw [← ge, ← ge]
  exact (_root_.MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.transport
    (gaugeAt 1) (by omega) huv.le he (h3 _ hx) (h3 _ hy) (h3 _ hu) (h3 _ hv) h1 h2).trans
    (transport_err hl hq hqM hr ht hR)

-- On the domain, the values along the line through `z` in direction `i` differ by at most
-- `V ^ (-c)` at `1`.
private def FlatLine [NeZero p] (f : Cell p d V) (i : Fin d) (z : Grid d V) (c : ℕ) :=
  ∀ x y, lineDom f i z x → lineDom f i z y →
    gaugeAt 1 (f.value (Function.update z i y) - f.value (Function.update z i x)) ≤ err V c

private lemma err_anti {V L : ℕ} (hv : 0 < V) (hvl : V ≤ L) (n : ℕ) : err L n ≤ err V n :=
  inv_anti₀ (by positivity) (by gcongr)

private lemma slope_flat [NeZero p] [NeZero M] [NeZero V] {f : Cell p d M} (hf : Affine f R) {K : ℕ}
    (P : Subgrid d M L) (Q : Subgrid d L V) (hl : 6 ≤ L) (hR : c + s + 4 ≤ R)
    (hd : ∀ j, 0 < j → j ≤ K → j ∣ Q.step) (i : Fin d) (z : Grid d V) (C : Finset (Fin M))
    (hpair : PairAt K (lineDom f i ((P.comp Q).emb z)) C)
    (hgood : ∀ v ∈ C, lineDom f i ((P.comp Q).emb z) v →
      gaugeAt 1 (P.step ^ (s + 1) • f.value (Function.update ((P.comp Q).emb z) i v)) ≤
      err L (c + s + 4)) :
    FlatLine (f.pull (P.comp Q) s) i z (c + 1) := by
  have hvl := (Nat.le_mul_of_pos_right V Q.pos).trans Q.span
  have hq := (Nat.le_mul_of_pos_left Q.step (NeZero.pos V)).trans Q.span
  intro x y hx hy
  wlog hxy : x.val ≤ y.val generalizing x y
  · rw [map_sub_rev]
    exact this y x hy hx (by omega)
  obtain ⟨u, hu, v, hv, hu', hv', huv, hgap⟩ := hpair
  simp only [lineDom, PartialMap.pull, Subgrid.emb_update] at hx hy ⊢
  apply le_trans _ (err_anti (NeZero.pos V) hvl (c + 1))
  suffices hg : ∃ k ≤ L, (P.comp Q).base i + y.val * (P.comp Q).step =
      (P.comp Q).base i + x.val * (P.comp Q).step + k * P.step ∧ Q.step ∣ k by
    have hh :=
      Grid.transport (s := s) (c := c) hf P.pos P.span hl hq hR ((P.comp Q).emb z) huv hgap hd hg
      (x := ⟨_, (P.comp Q).fits i x⟩) (y := ⟨_, (P.comp Q).fits i y⟩) hx hy hu' hv' (hgood _ hu hu')
        (hgood _ hv hv')
    rw [smul_sub] at hh
    exact hh
  refine ⟨(y.val - x.val) * Q.step,
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans y.isLt.le)).trans Q.span, ?_, dvd_mul_left _ _⟩
  simp only [Subgrid.comp]
  rw [Nat.sub_mul, Nat.sub_mul, ← mul_assoc, ← mul_assoc]
  have hh := Nat.mul_le_mul_right P.step (Nat.mul_le_mul_right Q.step hxy)
  omega

private lemma flat_settle [NeZero p] {f : Cell p d V} {i : Fin d} (P : Subgrid d V L) (hl : 2 ≤ L)
    (hs : s ≤ c) (x : Grid d L) (hx : (f.pull P s).domain x)
    (hflat : FlatLine f i (P.emb x) (c + 1)) (v : Fin V) (hv : lineDom f i (P.emb x) v)
    (hv' : gaugeAt 1 (((f.freeze i v).pull P s).value x) ≤ err L (c + 1)) :
    gaugeAt 1 ((f.pull P s).value x) ≤ err L c := by
  have hz : lineDom f i (P.emb x) (P.emb x i) := by
    rw [lineDom, Function.update_eq_self]
    exact hx
  have hh := hflat _ _ hv hz
  rw [Function.update_eq_self] at hh
  have he := ((seminorm_nsmul_le (gaugeAt 1) (P.step ^ s) _).trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans
    (err_mul (by omega : 0 < L) P.pos P.span (by omega : s ≤ c + 1))
  rw [smul_sub] at he
  have h1 := le_map_sub_add_map_sub (gaugeAt 1) ((f.pull P s).value x)
    (((f.freeze i v).pull P s).value x) 0
  rw [sub_zero, sub_zero] at h1
  refine h1.trans ((add_le_add he hv').trans ?_)
  have hl0 : 0 < L := by omega
  unfold err
  rw [pow_succ]
  field_simp
  linarith [show (2 : ℝ) ≤ L by exact_mod_cast hl]

end

section

variable {d B L M s c : ℕ}

-- The exponent in `gridSize`.
private def gridExponent (k B : ℕ) : ℕ := 2 ^ (B ^ (8 * 32 ^ k : ℕ) : ℕ)
-- The side of a grid on which `k` active coordinates can be straightened down to side `L`.
private def gridSize (k B L : ℕ) : ℕ := (B * L) ^ gridExponent k B

private lemma gexp_large (k B : ℕ) (hb : 16 ≤ B) : B ^ 8 ≤ gridExponent k B := by
  have hb0 : 0 < B := by omega
  have h : 8 ≤ 8 * 32 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.pow_le_pow_right hb0 h).trans Nat.lt_two_pow_self.le

private lemma gsz_large (k B L : ℕ) : B * L ≤ gridSize k B L := by
  exact Nat.le_self_pow (by unfold gridExponent; positivity) _

private lemma gexp_next (k B : ℕ) (hb : 16 ≤ B) :
    (gridExponent k (B ^ 16)) ^ 4 ≤ gridExponent (k + 1) B := by
  unfold gridExponent
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Nat.mul_le_mul_left _ (by omega : 4 ≤ B))
  rw [← pow_succ]
  have h1 := Nat.one_le_pow k 32 (by decide)
  apply Nat.pow_le_pow_right (by omega)
  rw [pow_succ 32 k]; omega

-- The side of the grid on which intercepts are straightened.
private def MiddleLen (k B L : ℕ) := gridSize k (B ^ 16) L
-- The side of the grid on which slopes are straightened.
private def FirstLen (k B L : ℕ) := (MiddleLen k B L) ^ gridExponent k (B ^ 16)

private lemma mid_large (k : ℕ) (hb : 16 ≤ B) (hl : 2 ≤ L) : B ^ 16 ≤ MiddleLen k B L := by
  have hb16 : 16 ≤ B ^ 16 := hb.trans (Nat.le_self_pow (by decide) _)
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans (gsz_large k _ _)

private lemma gsz_next (k : ℕ) (hb : 16 ≤ B) (hl : 2 ≤ L) :
    gridSize k (B ^ 16) (FirstLen k B L) ≤ gridSize (k + 1) B L := by
  let E := gridExponent k (B ^ 16)
  have hb16 : 16 ≤ B ^ 16 := hb.trans (Nat.le_self_pow (by decide) _)
  have hb0 : 0 < B := by omega
  have hl0 : 0 < L := by omega
  have he : 33 ≤ E := le_trans (by decide : 33 ≤ (16 : ℕ) ^ 8)
    ((Nat.pow_le_pow_left hb16 8).trans (gexp_large k _ hb16))
  have he1 : 1 ≤ E := by omega
  have h : B ^ 16 * L ≤ (B * L) ^ 16 := by rw [mul_pow]; gcongr; exact Nat.le_self_pow (by decide) _
  have h2 : FirstLen k B L ≤ (B * L) ^ (16 * E * E) := by
    calc
      _ ≤ ((B * L) ^ 16 ^ (1 : ℕ)) ^ (E * E) := by
        rw [pow_one, pow_mul, FirstLen, MiddleLen, gridSize]
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
      _ = _ := by rw [pow_one, ← pow_mul, mul_assoc]
  have h3 : B ^ 16 ≤ FirstLen k B L :=
    (mid_large k hb hl).trans (Nat.le_self_pow (by unfold gridExponent; positivity) _)
  calc
    _ ≤ (FirstLen k B L * FirstLen k B L) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h3) _
    _ ≤ ((B * L) ^ (16 * E * E) * (B * L) ^ (16 * E * E)) ^ E := by gcongr
    _ = (B * L) ^ (32 * E ^ 3) := by rw [← pow_add, ← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (le_trans (b := E ^ 4) (by
      rw [show E ^ 4 = E * E ^ 3 by ring]; gcongr; omega) (gexp_next k B hb))

private lemma tile_small [NeZero M] [NeZero L] (W : Grid d M → Prop) (hb : 16 ≤ B) (hd : d ≤ B)
    {q : ℕ} (hq : 0 < q) (hlen : B ^ 3 * L * q ≤ M) :
    ∃ P : Subgrid d M L, P.step = q ∧ density W ≤ density (fun x => W (P.emb x)) + err B 2 := by
  have hb0 : 0 < B := by omega
  have hh : L * q ≤ M :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))).trans hlen
  obtain ⟨P, he, h⟩ := tile W hq hh
  refine ⟨P, he, h.trans (add_le_add le_rfl ?_)⟩
  have h1 : d * (L * q) * B ^ 2 ≤ M := calc
    _ ≤ B * (L * q) * B ^ 2 := by gcongr
    _ = B ^ 3 * L * q := by ring
    _ ≤ _ := hlen
  have hm := NeZero.pos M
  rw [err, ← one_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < M) (by positivity), one_mul]
  exact_mod_cast h1

private lemma thin_cost (k : ℕ) (hb : 16 ≤ B) (hl : 2 ≤ L) :
    B ^ 3 * MiddleLen k B L * (B ^ 5).factorial ≤ FirstLen k B L := by
  let V := MiddleLen k B L
  have hb0 : 0 < B := by omega
  have hv : B ^ 16 ≤ V := mid_large _ hb hl
  have hv1 : B ≤ V := (Nat.le_self_pow (by decide) _).trans hv
  have hv0 : 0 < V := by omega
  have hv5 : B ^ 5 ≤ V := (Nat.pow_le_pow_right hb0 (by decide : 5 ≤ 16)).trans hv
  have hfac : (B ^ 5).factorial ≤ V ^ (B ^ 5) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hv5 _)
  have h3 : 2 + B ^ 5 ≤ gridExponent k (B ^ 16) := by
    have h16 : 16 ≤ B ^ 16 := hb.trans (Nat.le_self_pow (by decide) _)
    apply le_trans _ (gexp_large _ _ h16)
    have he : 2 + B ^ 5 ≤ B ^ 6 := by
      have hp : 0 < B ^ 5 := by positivity
      rw [pow_succ B 5]; nlinarith
    exact he.trans
      ((Nat.pow_le_pow_right hb0 (by decide : 6 ≤ 16)).trans (Nat.le_self_pow (by decide) _))
  calc
    _ ≤ V * V * V ^ (B ^ 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_right hb0 (by decide : 3 ≤ 16)).trans hv)) hfac
    _ = V ^ (2 + B ^ 5) := by rw [← sq, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hv0 h3

private lemma base_cost {q n : ℕ} (hb : 16 ≤ B) (hl : 2 ≤ L) (hs : s ≤ B) (hc : c ≤ B) (hn : n ≤ B)
    (hq : q ≤ ((B * L) ^ c) ^ (2 ^ (16 * s)) ^ n) : B ^ 3 * L * q ≤ gridSize 0 B L := by
  have hb0 : 0 < B := by omega
  have hl0 : 0 < L := by omega
  have h1 : B ^ 3 * L ≤ (B * L) ^ 3 := by rw [mul_pow]; gcongr; exact Nat.le_self_pow (by decide) _
  have h2 : c * (2 ^ (16 * s)) ^ n ≤ 2 ^ (17 * B ^ 2) := by
    calc
      _ ≤ 2 ^ B * (2 ^ (16 * B)) ^ B := by
        exact Nat.mul_le_mul (hc.trans Nat.lt_two_pow_self.le) ((Nat.pow_le_pow_left
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)) _).trans
          (Nat.pow_le_pow_right (by positivity) hn))
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide); nlinarith
  have h3 : 3 + c * (2 ^ (16 * s)) ^ n ≤ gridExponent 0 B := by
    have hp : 3 ≤ 2 ^ (17 * B ^ 2) :=
      le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have h4 : 17 * B ^ 2 + 1 ≤ B ^ 8 := by
      have he : 18 ≤ B ^ 6 := le_trans (by decide : 18 ≤ 16 ^ 6) (Nat.pow_le_pow_left hb _)
      rw [show B ^ 8 = B ^ 6 * B ^ 2 by ring]
      nlinarith [Nat.mul_le_mul_right (B ^ 2) he, show 0 < B ^ 2 by positivity]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h4)
    rw [pow_succ 2 (17 * B ^ 2)]; omega
  apply (Nat.mul_le_mul h1 hq).trans
  rw [← pow_mul (B * L) c, ← pow_add]
  exact Nat.pow_le_pow_right (by positivity) h3

private lemma err_budget (hb : 16 ≤ B) : 3 * err B 2 + 2 * ((B ^ 16 : ℕ) : ℝ)⁻¹ ≤ (B : ℝ)⁻¹ := by
  have hb0 : 0 < B := by omega
  have h : ((B ^ 16 : ℕ) : ℝ)⁻¹ ≤ err B 2 := by
    exact inv_anti₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ 2)
      (by exact_mod_cast Nat.pow_le_pow_right hb0 (by decide : 2 ≤ 16))
  apply le_trans (b := 5 * err B 2) (by linarith)
  unfold err
  field_simp
  linarith [show (16 : ℝ) ≤ B by exact_mod_cast hb]

end

section

variable {p d B L M k s c R : ℕ} [NeZero p]

-- Given a set `W`, every small family of nearly affine partial maps of the same `k` coordinates on
-- a large grid is nearly trivial on a part of `W` in some subgrid, after multiplication by a power
-- of its step. The density of this part in the subgrid is at least that of `W` less `1 / B`.
private def Flattens (p d k : ℕ) [NeZero p] : Prop :=
  ∀ (B M L s c R : ℕ) [NeZero M] [NeZero L], 16 ≤ B → d ≤ B → 2 ≤ L → 1 ≤ s →
    s ≤ c → c + (s + k + 4) * k ≤ R → R ≤ B → gridSize k B L ≤ M →
  ∀ (J : Finset (Fin d)), J.card = k → ∀ (A : Finset (Cell p d M)), A.card ≤ B →
    (∀ f ∈ A, f.uses J ∧ Affine f R) → ∀ W : Grid d M → Prop,
    ∃ P : Subgrid d M L, ∃ U : Grid d L → Prop, density W ≤ density U + (B : ℝ)⁻¹ ∧
      (∀ x, U x → W (P.emb x)) ∧ ∀ f ∈ A, Settled (f.pull P s) U c

private lemma flatten_zero : Flattens p d 0 := by
  intro B M L s c R instM instL hb hd hl hs hc hrc hr hm J hj A ha hf W
  have hj0 := card_eq_zero.mp hj
  subst J
  have hb0 : 0 < B := by omega
  have hl0 : 0 < L := by omega
  have hu : B ≤ B * L := Nat.le_mul_of_pos_right _ hl0
  have hcl : B * L ≤ (B * L) ^ c := Nat.le_self_pow (by omega) _
  obtain ⟨q, hq, hq', hgood⟩ := exists_norm_pow_pow_sub_one_le A hs (by omega : 2 ≤ (B * L) ^ c)
    (by omega) (fun f => f.value (0 : Grid d M) 1) (fun f => AddChar.norm_apply _ _)
  obtain ⟨P, he, hP⟩ :=
    tile_small W hb hd hq ((base_cost hb hl (by omega : s ≤ B) (by omega : c ≤ B) ha hq').trans hm)
  refine ⟨P, fun x => W (P.emb x), hP.trans (add_le_add le_rfl ?_), fun _ hx => hx, ?_⟩
  · apply inv_anti₀ (by positivity : (0 : ℝ) < B)
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) B
  · intro f h x _ _
    have heq := ((hf f h).1 (P.emb x) 0 (by simp)).2
    change gaugeAt 1 (P.step ^ s • f.value (P.emb x)) ≤ _
    rw [he, heq, gaugeAt_apply, AddChar.nsmul_apply, Nat.cast_one]
    apply (hgood f h).trans
    simpa only [err, Nat.cast_pow] using (err_anti hl0 (Nat.le_mul_of_pos_left L hb0) c)

private lemma flatten_slices (ih : Flattens p d k) [NeZero M] [NeZero L] (hb : 16 ≤ B) (hd : d ≤ B)
    (hl : 2 ≤ L) (hs : 1 ≤ s) (hc : s ≤ c) (hrc : c + (s + k + 4) * k ≤ R) (hr : R ≤ B)
    (hm : gridSize k (B ^ 16) L ≤ M) {J : Finset (Fin d)} (hj : J.card = k + 1) {i : Fin d}
    (hi : i ∈ J) (A : Finset (Cell p d M)) (ha : A.card ≤ B) (hf : ∀ f ∈ A, f.uses J ∧ Affine f R)
    (W : Grid d M → Prop) :
    ∃ P : Subgrid d M L, ∃ V : Grid d L → Prop,
      density W ≤ density V + err B 2 + ((B ^ 16 : ℕ) : ℝ)⁻¹ ∧ (∀ x, V x → W (P.emb x)) ∧
      ∀ x, V x → ∀ f ∈ A, f.domain (P.emb x) →
        ∃ C : Finset (Fin M), PairAt (B ^ 5) (lineDom f i (P.emb x)) C ∧
          ∀ v ∈ C, lineDom f i (P.emb x) v →
          gaugeAt 1 (P.step ^ s • f.value (Function.update (P.emb x) i v)) ≤ err L c := by
  have hb0 : 0 < B := by omega
  have hh : B ≤ B ^ 16 := Nat.le_self_pow (by decide) _
  have h16 : 16 ≤ B ^ 16 := hb.trans hh
  have hm' : B ^ 5 ≤ M := (Nat.pow_le_pow_right hb0 (by decide : 5 ≤ 16)).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans ((gsz_large k _ _).trans hm))
  obtain ⟨C, U, hC, hU, hpairs⟩ := find_pairs A i W hb hm' ha
  have hJ : (J.erase i).card = k := by rw [card_erase_of_mem hi, hj]; omega
  have hf' : ∀ f ∈ slices A i C, f.uses (J.erase i) ∧ Affine f R := by
    classical
    intro f h
    obtain ⟨⟨f, v⟩, hx, rfl⟩ := mem_image.mp h
    have hh' := hf f (mem_product.mp hx).1
    exact ⟨hh'.1.freeze i v, hh'.2.freeze i v⟩
  obtain ⟨P, V, hV, hUV, hgood⟩ :=
    ih _ M L s c R h16 (hd.trans hh) hl hs hc hrc (hr.trans hh) hm _ hJ
    _ (slice_size ha hC) hf' U
  refine ⟨P, V, by linarith, fun x hx => (hpairs _ (hUV x hx)).1, fun x hx f h hdom => ?_⟩
  exact ⟨C, (hpairs _ (hUV x hx)).2 f h hdom, fun v hv hv' => hgood _ (slice_mem h hv) _ hx hv'⟩

private lemma flatten_succ (ih : Flattens p d k) : Flattens p d (k + 1) := by
  classical
  intro B M L s c R instM instL hb hd hl hs hc hrc hr hm J hj A ha hf W
  have hb0 : 0 < B := by omega
  have hsr : s ≤ R := by nlinarith
  have h1 : c + s + 4 + (s + 1 + k + 4) * k ≤ R := by nlinarith
  have h2 : c + 1 + (s + k + 4) * k ≤ R := by nlinarith
  have h3 : c + s + 4 ≤ R := by nlinarith
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < J.card)
  let U := FirstLen k B L
  let V := MiddleLen k B L
  have hv : B ^ 16 ≤ V := mid_large _ hb hl
  have hvl : 16 ≤ V := hb.trans ((Nat.le_self_pow (by decide) _).trans hv)
  have hvu : V ≤ U := Nat.le_self_pow (by unfold gridExponent; positivity) _
  have hu : 16 ≤ U := hvl.trans hvu
  let _ : NeZero U := ⟨by omega⟩
  let _ : NeZero V := ⟨by omega⟩
  obtain ⟨P, W1, hW1, hsub1, hgood1⟩ :=
    flatten_slices (L := U) (s := s + 1) (c := c + s + 4) ih hb hd
    (by omega) (by omega) (by omega) h1 hr ((gsz_next k hb hl).trans hm) hj hi A ha hf W
  obtain ⟨Q, hQ, hW2⟩ :=
    tile_small (L := V) W1 hb hd (Nat.factorial_pos (B ^ 5)) (thin_cost k hb hl)
  let Z := P.comp Q
  let W2 (x : Grid d V) := W1 (Q.emb x)
  have hdiv (j : ℕ) (hj' : 0 < j) (hle : j ≤ B ^ 5) : j ∣ Q.step := by
    rw [hQ]; exact Nat.dvd_factorial hj' hle
  have hflat (f : Cell p d M) (h : f ∈ A) (x : Grid d V) (hx : W2 x) (hh : (f.pull Z s).domain x) :
      FlatLine (f.pull Z s) i x (c + 1) := by
    have hd' : f.domain (P.emb (Q.emb x)) := by rw [← Subgrid.emb_comp]; exact hh
    obtain ⟨C, hpair, he⟩ := hgood1 (Q.emb x) hx f h hd'
    rw [← Subgrid.emb_comp] at hpair he
    exact slope_flat (hf _ h).2 P Q (by omega) h3 hdiv i x C hpair he
  let A' := A.image fun f => f.pull Z s
  have hf' : ∀ f ∈ A', f.uses J ∧ Affine f R := by
    intro f h
    obtain ⟨g, hg, rfl⟩ := mem_image.mp h
    exact ⟨(hf _ hg).1.pull _ _, (hf _ hg).2.pull hsr Z⟩
  obtain ⟨T, W3, hW3, hsub3, hgood3⟩ := flatten_slices ih hb hd hl hs (by omega : s ≤ c + 1) h2 hr
    (le_refl V) hj hi A' (card_image_le.trans ha) hf' W2
  refine ⟨Z.comp T, W3, ?_, ?_, ?_⟩
  · change density W1 ≤ density W2 + err B 2 at hW2
    linarith only [hW1, hW2, hW3, err_budget hb]
  · intro x hx
    rw [Subgrid.emb_comp]
    unfold Z
    rw [Subgrid.emb_comp]
    exact hsub1 _ (hsub3 _ hx)
  · intro f h
    rw [PartialMap.pull_comp]
    intro x hx he
    obtain ⟨C, ⟨u, hu, v, _, hdu, _⟩, hgood⟩ := hgood3 x hx _ (mem_image_of_mem _ h) he
    exact flat_settle T hl hc x he (hflat f h _ (hsub3 _ hx) he) u hdu (hgood _ hu hdu)

private theorem flatten (p d k : ℕ) [NeZero p] : Flattens p d k := by
  induction k with
  | zero => exact flatten_zero
  | succ k ih => exact flatten_succ ih

end

section

-- A partial map from `(ZMod p)^d` to the characters of `ZMod p`.
private abbrev PhaseArray (p d : ℕ) := PartialMap (Fin d → ZMod p) (Phase p)
variable {p d B k : ℕ}

-- The values of `f` along the line through `x` in direction `i`.
private noncomputable def values (f : PhaseArray p d) (x : Fin d → ZMod p) (i : Fin d) :=
  fun v => f.value (Function.update x i v)

private lemma values_up (f : PhaseArray p d) (x : Fin d → ZMod p) (i : Fin d) (v : ZMod p) :
    values f (Function.update x i v) i = values f x i := by funext; simp [values]

private lemma NearlyLinearOn.mono {D E : Finset (ZMod p)} {g : ZMod p → Phase p}
    {ρ : AddGroupSeminorm (Phase p)} {e : ℝ} (h : NearlyLinearOn D g ρ e) (hs : E ⊆ D) :
    NearlyLinearOn E g ρ e := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2, fun x hx y hy => h3 x (hs hx) y (hs hy)⟩

variable [NeZero p]

open Classical in
-- The points of a line in direction `i` that belong to `D`.
private noncomputable def fiber (D : (Fin d → ZMod p) → Prop) (x : Fin d → ZMod p) (i : Fin d) :=
  univ.filter (fun v => D (Function.update x i v))

private lemma fiber_mem {D : (Fin d → ZMod p) → Prop} {x : Fin d → ZMod p} {i : Fin d}
    {v : ZMod p} :
    v ∈ fiber D x i ↔ D (Function.update x i v) := by
  simp [fiber]

private lemma fiber_up (D : (Fin d → ZMod p) → Prop) (x : Fin d → ZMod p) (i : Fin d) (v : ZMod p) :
    fiber D (Function.update x i v) i = fiber D x i := by ext; simp [fiber_mem]

-- On every line in direction `i`, the graph of `f` has at most `B p` differences.
private def RowsAt (f : PhaseArray p d) (B : ℕ) (i : Fin d) := ∀ x,
    ((graphDifferences (fiber f.domain x i) (values f x i)).card : ℝ) ≤
      B * (Fintype.card (ZMod p) : ℝ)

-- The partial map depends on at most `k` coordinates, and has few graph differences along each.
private def Regular (f : PhaseArray p d) (B k : ℕ) :=
  ∃ J : Finset (Fin d), J.card ≤ k ∧ f.uses J ∧ ∀ i ∈ J, RowsAt f B i

private lemma RowsAt.mono {f : PhaseArray p d} {i : Fin d} (h : RowsAt f B i) {C : ℕ} (hc : B ≤ C) :
    RowsAt f C i := by
  intro x
  apply (h x).trans
  gcongr

private lemma RowsAt.freeze {f : PhaseArray p d} {i j : Fin d} (h : RowsAt f B j) (hij : j ≠ i)
    (v : ZMod p) :
    RowsAt (f.freeze i v) B j := by
  intro x
  have he : fiber (f.freeze i v).domain x j = fiber f.domain (Function.update x i v) j := by
    ext u
    rw [fiber_mem, fiber_mem]
    unfold PartialMap.freeze
    dsimp only
    rw [Function.update_comm hij]
  have he' : values (f.freeze i v) x j = values f (Function.update x i v) j := by
    funext u
    simp only [values, PartialMap.freeze]
    rw [Function.update_comm hij]
  rw [he, he']
  exact h _

private lemma axis_controller (f : PhaseArray p d) {J : Finset (Fin d)} (hf : f.uses J)
    (hi : ∀ i ∈ J, RowsAt f B i) (hb : 4 ≤ B) (i : Fin d) :
    ∃ (A : Finset (ZMod p)) (U : (Fin d → ZMod p) → Prop), A.card ≤ B ^ 874 ∧
      (A.Nonempty → i ∈ J) ∧ density (fun x => f.domain x ∧ ¬ U x) ≤ 3 / (B : ℝ) ∧
      ∀ (x : Fin d → ZMod p) (ρ : AddGroupSeminorm (Phase p)) (ε : ℝ), 0 ≤ ε →
        (∀ a ∈ A, (f.freeze i a).domain x → ρ ((f.freeze i a).value x) ≤ ε) →
        NearlyLinearOn (fiber U x i) (values f x i) ρ (24 * ε) := by
  classical
  by_cases hij : i ∈ J
  · obtain ⟨A, D, hA, hD, hconst, hloss, hok⟩ := exists_controlling_set hb
      (fun x => fiber f.domain x i) (fun x => values f x i) (hi _ hij)
    let U (x : Fin d → ZMod p) := x i ∈ D x
    have he (x : Fin d → ZMod p) (v) : U (Function.update x i v) ↔ v ∈ D x := by
      unfold U
      rw [Function.update_self, hconst _ x (fiber_up _ _ _ _) (values_up _ _ _ _)]
    refine ⟨A, U, hA, fun _ => hij, ?_, ?_⟩
    · rw [density_eq_expect, ← expect_expect_update _ i]
      apply le_trans _ hloss
      refine expect_le_expect fun x _ => le_of_eq ?_
      rw [← density_eq_expect, density]
      congr 2; ext v; simp [he, fiber_mem]
    · intro x ρ ε he' h
      have hu : fiber U x i = D x := by ext; rw [fiber_mem, he]
      rw [hu]
      exact hok x ρ ε he' (fun a ha hmem => h a ha (fiber_mem.mp hmem))
  · refine ⟨∅, f.domain, by simp, by simp, ?_, ?_⟩
    · simpa [density] using (by positivity : (0 : ℝ) ≤ 3 / B)
    intro x ρ ε he _
    refine ⟨fun _ => 0, rfl, fun _ _ => ?_, fun y _ z _ => ?_⟩
    · simpa using he
    · have heq : values f x i y = values f x i z := by
        exact (hf _ _ fun j hj => by
          have hn : j ≠ i := fun hh => hij (hh ▸ hj)
          simp [Function.update_of_ne hn]).2
      simpa [heq] using he

-- At every point of `U` where the maps in `A` that are defined there are small, `f` is nearly
-- linear on the part in `U` of each axis-parallel line through the point.
private def Linked (f : PhaseArray p d) (U : (Fin d → ZMod p) → Prop)
    (A : Finset (PhaseArray p d)) :=
  ∀ (x : Fin d → ZMod p), U x → ∀ (ρ : AddGroupSeminorm (Phase p)) (ε : ℝ), 0 ≤ ε →
    (∀ g ∈ A, g.domain x → ρ (g.value x) ≤ ε) → ∀ i : Fin d,
    NearlyLinearOn (fiber U x i) (values f x i) ρ (24 * ε)

private lemma link_one {f : PhaseArray p d} (hb : 4 ≤ B) (hd : d ≤ B) (h : Regular f B (k + 1)) :
    ∃ (A : Finset (PhaseArray p d)) (U : (Fin d → ZMod p) → Prop),
      A.card ≤ B ^ 875 ∧ (∀ g ∈ A, Regular g B k) ∧
      density (fun x => f.domain x ∧ ¬ U x) ≤ d * (3 / (B : ℝ)) ∧ Linked f U A := by
  classical
  obtain ⟨J, hJ, hf, hrow⟩ := h
  choose C V hc hj hl hh using axis_controller f hf hrow hb
  let A := univ.biUnion (fun i => (C i).image (f.freeze i))
  let U (x : Fin d → ZMod p) := ∀ i, V i x
  refine ⟨A, U, ?_, ?_, ?_, ?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum fun i _ => card_image_le.trans (hc i)).trans
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_succ' B 874]; gcongr
  · intro g hg
    obtain ⟨i, _, hg⟩ := mem_biUnion.mp hg
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hg
    refine ⟨J.erase i, ?_, hf.freeze i v,
      fun j h => (hrow j (mem_erase.mp h).2).freeze (mem_erase.mp h).1 v⟩
    rw [card_erase_of_mem (hj i ⟨v, hv⟩)]; omega
  · let W (i : Fin d) (x : Fin d → ZMod p) := f.domain x ∧ ¬ V i x
    calc
      _ ≤ density (fun x => ∃ i ∈ univ, W i x) := by
        refine density_mono fun x => ?_
        rintro ⟨hx, hn⟩
        obtain ⟨i, hi⟩ := not_forall.mp hn
        exact ⟨i, mem_univ _, hx, hi⟩
      _ ≤ _ := (density_exists_le W univ).trans ((sum_le_sum fun i _ => hl i).trans_eq (by simp))
  · intro x _ ρ ε he hv i
    apply (hh i x ρ ε he
      (fun a ha => hv _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ ha⟩))).mono
    exact fun v hv => fiber_mem.mpr ((fiber_mem.mp hv) i)

end

section

variable {p d M L N R : ℕ}

-- A translated grid of side `M` in `(ZMod p)^d` with a step `q > 0` such that `M q ≤ N`.
private structure Patch (p d N M : ℕ) where
  base : Fin d → ZMod p
  step : ℕ
  pos : 0 < step
  span : M * step ≤ N

namespace Patch

-- The grid parametrisation.
private def emb (P : Patch p d N M) (x : Grid d M) : Fin d → ZMod p :=
  fun i => P.base i + (x i).val • (P.step : ZMod p)

-- The restriction of a patch to a subgrid.
private def comp (P : Patch p d N M) (Q : Subgrid d M L) : Patch p d N L where
  base := fun i => P.base i + Q.base i • (P.step : ZMod p)
  step := Q.step * P.step
  pos := Nat.mul_pos Q.pos P.pos
  span := by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ Q.span).trans P.span

private lemma emb_comp (P : Patch p d N M) (Q : Subgrid d M L) (x : Grid d L) :
    (P.comp Q).emb x = P.emb (Q.emb x) := by
  funext i
  simp [emb, comp, Subgrid.emb, add_assoc, add_smul, mul_smul]

private lemma emb_update (P : Patch p d N M) (x : Grid d M) (i : Fin d) (v : Fin M) :
    P.emb (Function.update x i v) =
      Function.update (P.emb x) i (P.base i + v.val • (P.step : ZMod p)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [emb]
  · simp [h, emb]

variable [NeZero p]

private lemma exists_dense [NeZero M] (W : (Fin d → ZMod p) → Prop) (hm : M ≤ N) :
    ∃ P : Patch p d N M, density W ≤ density (fun x => W (P.emb x)) := by
  let P (z : Fin d → ZMod p) : Patch p d N M := ⟨z, 1, by decide, by simpa⟩
  let V (z : Fin d → ZMod p) := density fun x => W ((P z).emb x)
  have hh : density W ≤ 𝔼 z, V z := by
    simp only [V, density_eq_expect]
    rw [expect_comm]
    refine le_expect univ_nonempty fun x _ => le_of_eq ?_
    symm
    exact Fintype.expect_equiv (Equiv.addRight (fun i => (x i).val • ((1 : ℕ) : ZMod p))) _ _
      fun _ => rfl
  obtain ⟨z, _, hz⟩ := exists_le_of_le_expect univ_nonempty hh
  exact ⟨P z, hz⟩

-- The array read at the indices in `W` of a patch, with values multiplied by its step.
private noncomputable def cell (P : Patch p d N M) (W : Grid d M → Prop) (f : PhaseArray p d) :
    Cell p d M :=
  ⟨fun x => W x ∧ f.domain (P.emb x), fun x => P.step • f.value (P.emb x)⟩

end Patch

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma approx_mult (ρ : AddGroupSeminorm H) {e : ℝ} {L : G → H} (hz : L 0 = 0)
    (hL : ∀ x y, ρ (L (x + y) - (L x + L y)) ≤ e) (v : G) (n : ℕ) :
    ρ (L (n • v) - n • L v) ≤ n * e := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul, add_comm (_ * e)]
    apply (le_map_sub_add_map_sub ρ _ (L (n • v) + L v) _).trans
    rw [add_sub_add_right_eq_sub]
    exact add_le_add (hL _ _) ih

private lemma approx_point (ρ : AddGroupSeminorm H) {e : ℝ} {L : G → H} (hz : L 0 = 0)
    (hL : ∀ x y, ρ (L (x + y) - (L x + L y)) ≤ e) {z v : G} {n m : ℕ} {a b : H}
    (hh : ρ (a - b - L (z + n • v - (z + m • v))) ≤ e) :
    ρ (a - ((b - m • L v) + n • L v)) ≤ (2 + (n : ℝ) + m) * e := by
  rw [add_sub_add_left_eq_sub] at hh
  let t := n • v - m • v
  have h1 : ρ (L t - (L (n • v) - L (m • v))) ≤ e := by
    have h := hL t (m • v)
    rw [map_sub_rev, show t + m • v = n • v by unfold t; abel] at h
    simpa only [sub_sub_eq_add_sub, add_comm, add_left_comm, add_assoc] using h
  have h2 := (seminorm_sub_sub_le ρ _ _ _ _).trans
    (add_le_add (approx_mult ρ hz hL v n) (approx_mult ρ hz hL v m))
  rw [show a - ((b - m • L v) + n • L v) = (a - b) - (n • L v - m • L v) by abel]
  apply (le_map_sub_add_map_sub ρ _ (L t) _).trans
  apply (add_le_add hh ((le_map_sub_add_map_sub ρ _ (L (n • v) - L (m • v)) _).trans
    (add_le_add h1 h2))).trans
  exact le_of_eq (by ring)

private lemma point_err (hm : 8 ≤ M) (n m : Fin M) (R : ℕ) :
    (2 + (n.val : ℝ) + m.val) * (24 * err M (R + 4)) ≤ err M R := by
  have hm' : (8 : ℝ) ≤ M := by exact_mod_cast hm
  have hn : (n.val : ℝ) < M := by exact_mod_cast n.isLt
  have hm1 : (m.val : ℝ) < M := by exact_mod_cast m.isLt
  have hm0 : 0 < M := by omega
  unfold err
  rw [pow_add]
  field_simp
  nlinarith [pow_le_pow_left₀ (by norm_num) hm' 3, show (512 : ℝ) * M ≤ (M : ℝ) ^ 4 by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num) hm' 3])
      (by positivity)]

variable [NeZero p]

private lemma patch_affine {P : Patch p d N M} {f : PhaseArray p d} {W : Grid d M → Prop}
    {U : (Fin d → ZMod p) → Prop} {A : Finset (PhaseArray p d)} (hm : 8 ≤ M) (hl : Linked f U A)
    (hu : ∀ x, W x → f.domain (P.emb x) → U (P.emb x))
    (hs : ∀ x, W x → ∀ g ∈ A, g.domain (P.emb x) → gaugeAt P.step (g.value (P.emb x)) ≤
      err M (R + 4)) :
    Affine (P.cell W f) R := by
  classical
  intro x i
  let X := P.emb x
  let v : ZMod p := P.step
  let Y (n : Fin M) := P.base i + n.val • v
  let D (n : Fin M) := (P.cell W f).domain (Function.update x i n)
  by_cases hD : ∃ n, D n
  · obtain ⟨m, hm'⟩ := hD
    have hx (n : Fin M) (hn : D n) : Y n ∈ fiber U X i := by
      rw [fiber_mem]
      have h := hu _ hn.1 hn.2
      rw [Patch.emb_update] at h
      exact h
    have hr := hl _ (hu _ hm'.1 hm'.2) (gaugeAt P.step) (err M (R + 4))
      (by unfold err; positivity) (hs _ hm'.1) i
    rw [Patch.emb_update, fiber_up, values_up] at hr
    obtain ⟨L, hz, hL, hd⟩ := hr
    refine ⟨P.step • (values f X i (Y m) - m.val • L v), P.step • L v, fun n hn => ?_⟩
    have hh := approx_point (gaugeAt P.step) hz hL (z := P.base i) (v := v) (n := n.val)
      (m := m.val) (hd _ (hx _ hn) _ (hx _ hm'))
    have he : (P.cell W f).value (Function.update x i n) = P.step • values f X i (Y n) := by
      simp only [Patch.cell, Patch.emb_update]; rfl
    rw [he, smul_comm n.val P.step]
    have hq := hh.trans (point_err hm n m R)
    rw [← mul_one P.step, ← gauge_mult, smul_sub, smul_add] at hq
    simpa only [X, Y, v, mul_one] using hq
  · exact ⟨0, 0, fun n hn => (hD ⟨n, hn⟩).elim⟩

end

section

variable {d B L M k N c : ℕ}

-- The exponent of `B` in `arrayExponent`.
private def growth (d k : ℕ) := 128 * 32 ^ d * 16384 ^ k
-- The exponent in `arraySize`.
private def arrayExponent (d k B : ℕ) : ℕ := 2 ^ (B ^ growth d k : ℕ)
-- A bound for the length `L q` of a patch of side `L` and step `q` that straightens an array.
private def arraySize (d k B L : ℕ) : ℕ := (B * L) ^ arrayExponent d k B

-- The side of the intermediate patch.
private def mid (d B L : ℕ) := gridSize d (B ^ 8) L
-- The precision required on the intermediate patch.
private def precision (d c : ℕ) := c + (1 + d + 4) * d

private lemma growth_pos (d k : ℕ) : 128 ≤ growth d k := by
  unfold growth
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

private lemma mid_prec (hb : 16 ≤ B) (hd : d ≤ B) (hc : c ≤ B) : precision d c + 4 ≤ B ^ 8 := by
  have hb0 : 0 < B := by omega
  apply le_trans _ (Nat.pow_le_pow_right hb0 (by decide : 3 ≤ 8))
  unfold precision
  have h := Nat.mul_le_mul_right (B ^ 2) hb
  nlinarith

private lemma mid_size (d : ℕ) (hb : 16 ≤ B) (hl : 2 ≤ L) : 16 ≤ mid d B L := by
  have h : 16 ≤ B ^ 8 := hb.trans (Nat.le_self_pow (by decide) _)
  exact h.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans (gsz_large _ _ _))

private lemma ag_large (d k : ℕ) (hb : 16 ≤ B) : B ^ 8 ≤ arrayExponent d k B := by
  have hh := growth_pos d k
  exact (Nat.pow_le_pow_right (by omega : 0 < B) (by omega : 8 ≤ growth d k)).trans
    Nat.lt_two_pow_self.le

private lemma mid_upper (d k : ℕ) (hb : 16 ≤ B) (hl : 2 ≤ L) :
    mid d B L ≤ (B * L) ^ (8 * arrayExponent d k B) := by
  have hb0 : 0 < B := by omega
  have hl0 : 0 < L := by omega
  unfold mid gridSize
  have he : gridExponent d (B ^ 8) ≤ arrayExponent d k B := by
    unfold gridExponent arrayExponent
    rw [← pow_mul B 8]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.pow_le_pow_right hb0
    unfold growth
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity : 0 < 16384 ^ k))
    nlinarith [show 0 < 32 ^ d by positivity]
  rw [pow_mul (B * L) 8]
  apply (Nat.pow_le_pow_right (by positivity : 0 < B ^ 8 * L) he).trans
  exact Nat.pow_le_pow_left
    (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) _

private lemma mid_base (d : ℕ) (hb : 16 ≤ B) (hl : 2 ≤ L) : mid d B L ≤ arraySize d 0 B L := by
  have hb0 : 0 < B := by omega
  have hl0 : 0 < L := by omega
  unfold mid gridSize arraySize
  calc
    _ ≤ ((B * L) ^ 8) ^ gridExponent d (B ^ 8) :=
      Nat.pow_le_pow_left (by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by positivity)
      unfold gridExponent arrayExponent growth
      rw [← pow_mul B 8, show 8 = 2 ^ 3 by decide, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h1 : 8 * (8 * 32 ^ d) + 1 ≤ 128 * 32 ^ d * 16384 ^ 0 := by
        have hh : 0 < 32 ^ d := by positivity
        norm_num; omega
      have h2 := Nat.pow_le_pow_right hb0 h1
      rw [pow_succ] at h2
      have hu : 1 ≤ B ^ (8 * (8 * 32 ^ d)) := Nat.one_le_pow _ _ hb0
      change 3 + B ^ (8 * (8 * 32 ^ d)) ≤ _
      nlinarith

private lemma ag_inc (d k : ℕ) (hb : 16 ≤ B) :
    (arrayExponent d k (B ^ 8192)) ^ 3 ≤ arrayExponent d (k + 1) B := by
  unfold arrayExponent
  rw [← pow_mul, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  apply le_trans (Nat.mul_le_mul_left _ (by omega : 3 ≤ B))
  rw [← pow_succ]
  apply Nat.pow_le_pow_right (by omega)
  have h : growth d (k + 1) = growth d k * 16384 := by unfold growth; rw [pow_succ]; ring
  rw [h]; have := growth_pos d k; omega

private lemma group_next (d k : ℕ) (hb : 16 ≤ B) (hl : 2 ≤ L) :
    arraySize d k (B ^ 8192) (mid d B L) ≤ arraySize d (k + 1) B L := by
  have hb0 : 0 < B := by omega
  have hl0 : 0 < L := by omega
  let E := arrayExponent d k (B ^ 8192)
  have h16 : 16 ≤ B ^ 8192 := hb.trans (le_self_pow₀ hb0 (by decide))
  have hh : 9000 ≤ E :=
    (show 9000 ≤ 16 ^ 8 by decide).trans ((Nat.pow_le_pow_left h16 _).trans (ag_large d k h16))
  have hE : arrayExponent d k B ≤ E := by
    unfold E arrayExponent
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (le_self_pow₀ hb0 (by decide)) _)
  have h1 := mid_upper d k hb hl
  have h2 : B ^ 8192 ≤ (B * L) ^ 8192 := pow_le_pow_left' (Nat.le_mul_of_pos_right _ hl0) _
  unfold arraySize
  calc
    _ ≤ ((B * L) ^ 8192 * (B * L) ^ (8 * E)) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul h2
      (h1.trans (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left 8 hE)))) _
    _ = (B * L) ^ ((8192 + 8 * E) * E) := by rw [← pow_add, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (le_trans (b := E ^ 3)
      (by rw [pow_succ E 2]; exact Nat.mul_le_mul_right _ (by nlinarith)) (ag_inc d k hb))

private lemma total_budget (hb : 16 ≤ B) (hd : d ≤ B) :
    B * (d * (3 / ((B ^ 8 : ℕ) : ℝ))) + ((B ^ 8192 : ℕ) : ℝ)⁻¹ + ((B ^ 8 : ℕ) : ℝ)⁻¹ ≤
      (B : ℝ)⁻¹ := by
  have hb0 : 0 < B := by omega
  have h1 : B * (d * (3 / ((B ^ 8 : ℕ) : ℝ))) ≤ err B 2 := by
    have hB : (16 : ℝ) ≤ B := by exact_mod_cast hb
    have hD : (d : ℝ) ≤ B := by exact_mod_cast hd
    unfold err; push_cast
    field_simp
    have h2 : (3 : ℝ) ≤ (B : ℝ) ^ 4 :=
      (by norm_num : (3 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hB _)
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg B)]
  have h2 (n : ℕ) (hn : 2 ≤ n) : ((B ^ n : ℕ) : ℝ)⁻¹ ≤ err B 2 := by
    exact inv_anti₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ 2)
      (by exact_mod_cast Nat.pow_le_pow_right hb0 hn)
  linarith [h2 8192 (by decide), h2 8 (by decide), err_budget hb, show 0 ≤ ((B ^ 16 : ℕ) : ℝ)⁻¹ by
    positivity]

end

section

variable {p d B k M L N R c : ℕ} [NeZero p]

-- At the points of `P` with index in `W` where they are defined, the maps in `A` are within
-- `L ^ (-c)` of the trivial character at the step of `P`.
private def Satisfies (A : Finset (PhaseArray p d)) (W : Grid d L → Prop) (P : Patch p d N L)
    (c : ℕ) :=
  ∀ x, W x → ∀ f ∈ A, f.domain (P.emb x) → gaugeAt P.step (f.value (P.emb x)) ≤ err L c

-- Given a set `W`, every small family of arrays that are regular in at most `k` coordinates is
-- nearly trivial on a part of `W` in some patch. The density of this part in the patch is at least
-- that of `W` less `1 / B`.
private def Straightens (p d k : ℕ) [NeZero p] :=
  ∀ (B N L c : ℕ), 16 ≤ B → d ≤ B → 2 ≤ L → 1 ≤ c → c ≤ B → arraySize d k B L ≤ N →
    ∀ A : Finset (PhaseArray p d), A.card ≤ B → (∀ f ∈ A, Regular f B k) →
    ∀ W : (Fin d → ZMod p) → Prop,
      ∃ P : Patch p d N L, ∃ V : Grid d L → Prop, density W ≤ density V + (B : ℝ)⁻¹ ∧
        (∀ x, V x → W (P.emb x)) ∧ Satisfies A V P c

private lemma straighten_after (A : Finset (PhaseArray p d)) (ha : A.card ≤ B) (hb : 16 ≤ B)
    (hd : d ≤ B) (hl : 2 ≤ L) (hc : 1 ≤ c) (hc' : c ≤ B) (P : Patch p d N (mid d B L))
    (W : Grid d (mid d B L) → Prop) (hf : ∀ f ∈ A, Affine (P.cell W f) (precision d c)) :
    ∃ Q : Subgrid d (mid d B L) L, ∃ V : Grid d L → Prop,
      density W ≤ density V + ((B ^ 8 : ℕ) : ℝ)⁻¹ ∧ (∀ x, V x → W (Q.emb x)) ∧
        Satisfies A V (P.comp Q) c := by
  classical
  have hb8 : B ≤ B ^ 8 := Nat.le_self_pow (by decide) _
  have hR := mid_prec hb hd hc'
  let _ : NeZero L := ⟨by omega⟩
  let _ : NeZero (mid d B L) := ⟨by have := mid_size d hb hl; omega⟩
  let E := A.image (P.cell W)
  have he : ∀ g ∈ E, g.uses univ ∧ Affine g (precision d c) := by
    intro g hg
    obtain ⟨f, hf', rfl⟩ := mem_image.mp hg
    refine ⟨?_, hf _ hf'⟩
    intro x y hxy
    rw [show x = y from funext fun i => hxy i (mem_univ _)]
    exact ⟨Iff.rfl, rfl⟩
  obtain ⟨Q, V, hV, hsub, hgood⟩ :=
    flatten p d d (B ^ 8) (mid d B L) L 1 c (precision d c) (by omega)
    (by omega) hl le_rfl hc le_rfl (by omega) le_rfl univ (by simp) E
      (card_image_le.trans (ha.trans hb8)) he W
  refine ⟨Q, V, hV, hsub, fun x hx f h hdom => ?_⟩
  rw [Patch.emb_comp] at hdom ⊢
  have hh := hgood _ (mem_image_of_mem (P.cell W) h) x hx ⟨hsub _ hx, hdom⟩
  simp only [PartialMap.pull, Patch.cell, pow_one, gauge_mult, mul_one] at hh
  rw [Nat.mul_comm] at hh
  exact hh

private lemma straighten_base : Straightens p d 0 := by
  intro B N L c hb hd hl hc hc' hn A ha hf W
  have hsize := mid_size d hb hl
  let _ : NeZero (mid d B L) := ⟨by omega⟩
  obtain ⟨P, hP⟩ := Patch.exists_dense W ((mid_base d hb hl).trans hn)
  let V := fun x => W (P.emb x)
  have he (f : PhaseArray p d) (h : f ∈ A) : Affine (P.cell V f) (precision d c) := by
    obtain ⟨J, hJ, hu, _⟩ := hf f h
    have hj : J = ∅ := card_eq_zero.mp (by omega)
    subst J
    intro x i
    refine ⟨P.step • f.value (P.emb x), 0, fun n _ => ?_⟩
    have heq := (hu (P.emb (Function.update x i n)) (P.emb x) (by simp)).2
    simp [Patch.cell, heq, err]
  obtain ⟨Q, V', hV, hsub, hgood⟩ := straighten_after A ha hb hd hl hc hc' P V he
  refine ⟨P.comp Q, V', hP.trans (hV.trans (add_le_add le_rfl ?_)), ?_, hgood⟩
  · exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.le_self_pow (by decide) _))
  · intro x hx; rw [Patch.emb_comp]; exact hsub x hx

private lemma increase_regular {f : PhaseArray p d} (h : Regular f B k) {C : ℕ} (hc : B ≤ C) :
    Regular f C k := by
  obtain ⟨J, hJ, hf, hr⟩ := h
  exact ⟨J, hJ, hf, fun i hi => (hr i hi).mono hc⟩

private lemma straighten_succ (ih : Straightens p d k) : Straightens p d (k + 1) := by
  classical
  intro B N L c hb hd hl hc hc' hn A ha hf W
  let M := mid d B L
  let R := precision d c
  have hM : 16 ≤ M := mid_size d hb hl
  have hb0 : 0 < B := by omega
  have h8 : B ≤ B ^ 8 := Nat.le_self_pow (by decide) _
  have hbig : B ^ 8 ≤ B ^ 8192 := pow_le_pow_right₀ hb0 (by decide)
  have hR : R + 4 ≤ B ^ 8 := mid_prec hb hd hc'
  have hsub (f : PhaseArray p d) : ∃ (C : Finset (PhaseArray p d)) (U : (Fin d → ZMod p) → Prop),
      C.card ≤ (B ^ 8) ^ 875 ∧ (∀ g ∈ C, Regular g (B ^ 8) k) ∧
      density (fun x => f.domain x ∧ ¬ U x) ≤ d * (3 / ((B ^ 8 : ℕ) : ℝ)) ∧
        (f ∈ A → Linked f U C) := by
    by_cases he : f ∈ A
    · obtain ⟨C, U, h1, h2, h3, h4⟩ := link_one (by omega : 4 ≤ B ^ 8) (hd.trans h8)
        (increase_regular (hf f he) h8)
      exact ⟨C, U, h1, h2, h3, fun _ => h4⟩
    · refine ⟨∅, fun _ => True, by simp, by simp, ?_, fun h => (he h).elim⟩
      simpa [density] using (by positivity : (0 : ℝ) ≤ d * (3 / (B : ℝ) ^ 8))
  choose C U hC hreg hloss hlink using hsub
  let E := A.biUnion C
  let bad (f : PhaseArray p d) (x : Fin d → ZMod p) := f.domain x ∧ ¬ U f x
  let W' (x : Fin d → ZMod p) := W x ∧ ¬ ∃ f ∈ A, bad f x
  have he : E.card ≤ B ^ 8192 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum fun f _ => hC f).trans
    rw [sum_const, smul_eq_mul]
    apply (Nat.mul_le_mul_right _ ha).trans
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ hb0 (by decide)
  have he' : ∀ g ∈ E, Regular g (B ^ 8192) k := by
    intro g hg
    obtain ⟨f, _, hf⟩ := mem_biUnion.mp hg
    exact increase_regular (hreg f g hf) hbig
  have hbad : density W ≤ density W' + B * (d * (3 / ((B ^ 8 : ℕ) : ℝ))) := by
    apply (density_le_add W (fun x => ∃ f ∈ A, bad f x)).trans
    apply add_le_add le_rfl
    apply (density_exists_le bad A).trans
    apply (sum_le_sum fun f _ => hloss f).trans
    rw [sum_const, nsmul_eq_mul]
    gcongr
  obtain ⟨P, V, hV, hsubV, hgood⟩ :=
    ih _ N M (R + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((group_next d k hb hl).trans hn) E he he' W'
  have hlin (f : PhaseArray p d) (h : f ∈ A) : Affine (P.cell V f) R := by
    apply patch_affine (by omega) (hlink f h)
    · exact fun x hx hfx => by_contra fun hn => (hsubV _ hx).2 ⟨f, h, hfx, hn⟩
    · exact fun x hx g hg => hgood x hx g (mem_biUnion.mpr ⟨f, h, hg⟩)
  obtain ⟨Q, Z, hZ, hvz, hg⟩ := straighten_after A ha hb hd hl hc hc' P V hlin
  refine ⟨P.comp Q, Z, ?_, ?_, hg⟩
  · linarith only [hbad, hV, hZ, total_budget hb hd]
  · intro x hx
    rw [Patch.emb_comp]
    exact (hsubV _ (hvz x hx)).1

private theorem straighten (p d k : ℕ) [NeZero p] : Straightens p d k := by
  induction k with
  | zero => exact straighten_base
  | succ k ih => exact straighten_succ ih

end

section

variable {p d B L : ℕ} [NeZero p]

open Classical in
-- For `16 ≤ B`, `d ≤ B`, `2 ≤ L`, the indexed-grid estimate of the module docstring holds.
public theorem exists_grid_norm_apply_sub_one_le (hB : 16 ≤ B) (hd : d ≤ B) (hL : 2 ≤ L)
    (S : Finset (Fin d → ZMod p)) (r : (Fin d → ZMod p) → AddChar (ZMod p) ℂ)
    (hr : ∀ (i : Fin d) (h : Fin d → ZMod p),
      ((graphDifferences {x | Function.update h i x ∈ S}
        fun x => r (Function.update h i x)).card : ℝ) ≤ B * p) :
    ∃ (z : Fin d → ZMod p) (q : ℕ) (V : Finset (Fin d → Fin L)), 0 < q ∧
      q ≤ (B * L) ^ 2 ^ B ^ (128 * 32 ^ d * 16384 ^ d) ∧
      (S.dens : ℝ) ≤ V.dens + (B : ℝ)⁻¹ ∧
      ∀ x ∈ V, (fun i => z i + (x i).val • (q : ZMod p)) ∈ S ∧
        ‖r (fun i => z i + (x i).val • (q : ZMod p)) q - 1‖ ≤ ((L : ℝ) ^ 2)⁻¹ := by
  let f : PhaseArray p d := ⟨fun h => h ∈ S, r⟩
  have hf : Regular f B d := by
    refine ⟨univ, by simp, fun x y he => ?_, fun i _ x => ?_⟩
    · rw [show x = y from funext fun i => he i (mem_univ _)]
      exact ⟨Iff.rfl, rfl⟩
    · have he : fiber f.domain x i = univ.filter fun v => Function.update x i v ∈ S := by
        ext v; simp [fiber_mem, f]
      rw [he, ZMod.card]
      exact hr i x
  obtain ⟨P, V, hV, hsub, hgood⟩ := straighten p d d B (arraySize d d B L) L 2 hB hd hL (by decide)
    (by omega) le_rfl {f} (by simp; omega) (fun g hg => (mem_singleton.mp hg).symm ▸ hf) (· ∈ S)
  refine ⟨P.base, P.step, univ.filter V, P.pos, ?_, by simpa [density] using hV, fun x hx => ?_⟩
  · exact (Nat.le_mul_of_pos_left P.step (by omega : 0 < L)).trans P.span
  · have hx := (mem_filter.mp hx).2
    exact ⟨hsub x hx, hgood x hx f (mem_singleton_self f) (hsub x hx)⟩

end

end MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal
