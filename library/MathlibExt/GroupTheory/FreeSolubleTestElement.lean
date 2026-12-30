/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Test elements of free soluble groups of rank 2 (Kourovka Notebook Problem 14.88)

Kourovka Notebook, Archive of Solved Problems, Problem 14.88 (B. Fine, V. Shpilrain): an element `u`
of a group `G` is a test element if every endomorphism `φ` of `G` with `φ(u) = u` is an
automorphism. Does a free soluble group of rank `2` and derived length `d > 2` have any test
elements?
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.GroupTheory.FreeSolubleTestElementKourovka14Problem88Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.88 (B. Fine,
V. Shpilrain). UnsolvedMath record UM-00701072 (`KOU-14.88`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

For `d > 0`, the free soluble group of rank `2` and derived length `d` is `F₂/F₂⁽ᵈ⁾`, the quotient
of the free group on two generators by the `d`-th term of its derived series. The question is read
for every `d > 2`. An automorphism is a bijective endomorphism.

We count signed traversals of each generator edge in the Cayley graph of the preceding
quotient. From derived length two on, the first count embeds the last derived subgroup
into the integral group algebra. We encode a nontrivial loop and its two generator
conjugates in three digits of a test word. Fixing the word forces an endomorphism to fix
the loop and act trivially on the preceding quotient. A finite support argument then
shows it fixes every loop.
-/

/-- The quotient `F₂ / F₂⁽ᵈ⁾` of the free group on two generators by the `d`-th term of its
derived series. For `d > 0` this is the free soluble group of rank `2` and derived length `d`.
For `d = 0` it is the trivial group. -/
abbrev FreeSolubleGroupRankTwo (d : ℕ) : Type :=
  FreeGroup (Fin 2) ⧸ Subgroup.derivedSeries (FreeGroup (Fin 2)) d

/-- **Test element.** An element $u$ of a group $G$ is a test element of $G$ if every endomorphism
$\varphi$ of $G$ with $\varphi(u) = u$ is bijective, that is, an automorphism of $G$. -/
def IsTestElement {G : Type*} [Group G] (u : G) : Prop :=
  ∀ φ : G →* G, φ u = u → Function.Bijective φ

/-- **Kourovka Problem 14.88 (test elements of free soluble groups of rank 2).** The statement that
for every integer $d > 2$ the free soluble group $F_2 / F_2^{(d)}$ of rank $2$ and derived length
$d$ has a test element, where $F_2$ is the free group on two generators and $F_2^{(d)}$ is the
$d$-th term of its derived series.

Kourovka Notebook Problem 14.88 is due to B. Fine and V. Shpilrain. -/
def freeSolubleRankTwoHasTestElement : Prop :=
  ∀ d : ℕ, 2 < d → ∃ u : FreeSolubleGroupRankTwo d, IsTestElement u

noncomputable section

open MonoidAlgebra
open Subgroup (commutator_self_eq_bot_iff commutator_le)
open scoped commutatorElement Pointwise

private abbrev F := FreeGroup (Fin 2)
private abbrev G := FreeSolubleGroupRankTwo
private abbrev proj (n : ℕ) := QuotientGroup.mk' (Subgroup.derivedSeries F n)
private abbrev gen (n : ℕ) (i : Fin 2) := proj n (FreeGroup.of i)

private def down (n : ℕ) : G (n + 1) →* G n :=
  QuotientGroup.lift _ (proj n) (by
    rw [proj, QuotientGroup.ker_mk']
    exact Subgroup.derivedSeries_antitone F (Nat.le_succ n))

private lemma down_surj (n : ℕ) : Function.Surjective (down n) := by
  intro a
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries F n) a
  exact ⟨proj (n + 1) w, rfl⟩

private lemma ker_down (n : ℕ) : (down n).ker = Subgroup.derivedSeries (G (n + 1)) n := by
  rw [down, QuotientGroup.ker_lift, proj, QuotientGroup.ker_mk',
    Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective _)]

private lemma layer_comm (n : ℕ) : IsMulCommutative (down n).ker := by
  rw [← commutator_self_eq_bot_iff, ker_down, ← Subgroup.derivedSeries_succ,
    ← Subgroup.map_derivedSeries_eq
      (QuotientGroup.mk'_surjective (Subgroup.derivedSeries F (n + 1)))]
  exact QuotientGroup.map_mk'_self _

private lemma map_layer {n : ℕ} (φ : G (n + 1) →* G (n + 1)) {w : G (n + 1)}
    (hw : down n w = 1) : down n (φ w) = 1 := by
  change w ∈ (down n).ker at hw
  change φ w ∈ (down n).ker
  rw [ker_down] at hw ⊢
  exact Subgroup.map_derivedSeries_le_derivedSeries φ n (Subgroup.mem_map_of_mem φ hw)

/-! ### Signed edge counts in the Cayley graph of the shorter quotient -/

private abbrev RingOf (Q : Type) [Group Q] := MonoidAlgebra ℤ Q

private def shift (Q : Type) [Group Q] : Q →* MulAut (Multiplicative (RingOf Q)) where
  toFun q :=
    { toFun := fun a => .ofAdd (of ℤ Q q * a.toAdd)
      invFun := fun a => .ofAdd (of ℤ Q q⁻¹ * a.toAdd)
      left_inv := fun a => by
        change Multiplicative.ofAdd (of ℤ Q q⁻¹ * (of ℤ Q q * a.toAdd)) = a
        rw [← mul_assoc, ← map_mul (of ℤ Q), inv_mul_cancel, map_one, one_mul]
        rfl
      right_inv := fun a => by
        change Multiplicative.ofAdd (of ℤ Q q * (of ℤ Q q⁻¹ * a.toAdd)) = a
        rw [← mul_assoc, ← map_mul (of ℤ Q), mul_inv_cancel, map_one, one_mul]
        rfl
      map_mul' := fun a b => by simp [mul_add] }
  map_one' := by
    apply MulEquiv.ext
    intro a
    change Multiplicative.ofAdd (of ℤ Q 1 * a.toAdd) = a
    rw [map_one, one_mul]
    rfl
  map_mul' q r := by
    apply MulEquiv.ext
    intro a
    change Multiplicative.ofAdd (of ℤ Q (q * r) * a.toAdd) =
      Multiplicative.ofAdd (of ℤ Q q * (of ℤ Q r * a.toAdd))
    rw [map_mul (of ℤ Q), mul_assoc]

private abbrev Walk (n : ℕ) := SemidirectProduct (Multiplicative (RingOf (G n))) (G n)
  (shift (G n))

private def walk (n : ℕ) (i : Fin 2) : F →* Walk n :=
  FreeGroup.lift fun j => ⟨.ofAdd (if i = j then 1 else 0), gen n j⟩

private lemma walk_right (n : ℕ) (i : Fin 2) (w : F) : (walk n i w).right = proj n w := by
  have h : SemidirectProduct.rightHom.comp (walk n i) = proj n := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, walk, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h w

-- A loop acts by translation, so the commutator of two loops acts trivially.
private def traceWalk (n : ℕ) (i : Fin 2) : G (n + 1) →* Walk n :=
  QuotientGroup.lift _ (walk n i) (by
    rw [Subgroup.derivedSeries_succ]
    apply commutator_le.mpr
    intro a ha b hb
    have loop (x : F) (hx : x ∈ Subgroup.derivedSeries F n) : (walk n i x).right = 1 :=
      (walk_right n i x).trans ((QuotientGroup.eq_one_iff _).mpr hx)
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    apply SemidirectProduct.ext <;>
      simp [loop a ha, loop b hb, mul_comm])

private def flow (n : ℕ) (i : Fin 2) (w : G (n + 1)) : RingOf (G n) :=
  (traceWalk n i w).left.toAdd

private lemma flow_mul {n : ℕ} (i : Fin 2) (a b : G (n + 1)) :
    flow n i (a * b) = flow n i a + of ℤ _ (down n a) * flow n i b := by
  have h : (traceWalk n i a).right = down n a := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries F (n + 1)) a
    exact walk_right n i w
  unfold flow
  rw [map_mul, SemidirectProduct.mul_left, h]
  rfl

private lemma flow_gen (n : ℕ) (i j : Fin 2) :
    flow n i (gen (n + 1) j) = if i = j then 1 else 0 := by
  change (walk n i (FreeGroup.of j)).left.toAdd = _
  rw [walk, FreeGroup.lift_apply_of]
  rfl

private lemma flow_one (n : ℕ) (i : Fin 2) : flow n i 1 = 0 := by
  rw [flow, map_one]
  rfl

-- A quantity additive along paths is determined by its two edge weights.
private lemma integrate {n : ℕ} {A : Type} [AddCommGroup A]
    (c : G n → G (n + 1) → A)
    (hc : ∀ q a b, c q (a * b) = c q a + c (q * down n a) b)
    (e : Fin 2 → RingOf (G n) →+ A) (he : ∀ i q, e i (of ℤ _ q) = c q (gen (n + 1) i))
    (w : G (n + 1)) : c 1 w = e 0 (flow n 0 w) + e 1 (flow n 1 w) := by
  let v (q : G n) (a : G (n + 1)) :=
    e 0 (of ℤ _ q * flow n 0 a) + e 1 (of ℤ _ q * flow n 1 a)
  have hv (q a b) : v q (a * b) = v q a + v (q * down n a) b := by
    simp only [v, flow_mul, mul_add, map_add, map_mul, mul_assoc]
    abel
  have h1 (q) : c q 1 = v q 1 := by
    have h : c q 1 = 0 := by simpa using (hc q 1 1).symm
    simp only [h, v, flow_one, mul_zero, map_zero, add_zero]
  have hall (u : F) (q : G n) : c q (proj (n + 1) u) = v q (proj (n + 1) u) := by
    induction u using FreeGroup.induction_on generalizing q with
    | one => rw [map_one, h1]
    | of i =>
      change c q (gen (n + 1) i) = v q (gen (n + 1) i)
      simp only [v, flow_gen]
      fin_cases i <;> simp [-of_apply, he]
    | inv_of i ih =>
      rw [map_inv]
      have h := hc q (gen (n + 1) i)⁻¹ (gen (n + 1) i)
      have h' := hv q (gen (n + 1) i)⁻¹ (gen (n + 1) i)
      rw [inv_mul_cancel, h1, gen, ih] at h
      rw [inv_mul_cancel] at h'
      exact add_right_cancel (h.symm.trans h')
    | mul a b ha hb => rw [map_mul, hc, hv, ha, hb]
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries F (n + 1)) w
  simpa only [v, map_one, one_mul] using hall u 1

-- The right factors record the head minus the tail of an edge.
private lemma boundary {n : ℕ} (w : G (n + 1)) :
    of ℤ _ (down n w) - 1 = flow n 0 w * (of ℤ _ (gen n 0) - 1) +
      flow n 1 w * (of ℤ _ (gen n 1) - 1) := by
  let c (q : G n) (a : G (n + 1)) := of ℤ _ (q * down n a) - of ℤ _ q
  let e (i : Fin 2) := AddMonoidHom.mulRight (of ℤ _ (gen n i) - 1)
  have h : c 1 w = e 0 (flow n 0 w) + e 1 (flow n 1 w) := by
    apply integrate
    · intro q a b
      simp only [c, map_mul, mul_assoc]
      abel
    · intro i q
      change of ℤ _ q * (of ℤ _ (gen n i) - 1) = of ℤ _ (q * gen n i) - of ℤ _ q
      rw [mul_sub, mul_one, map_mul]
  simpa only [c, one_mul, map_one] using! h

-- Lift the endpoints of each edge by a section. The differences lie in the abelian
-- kernel, and on a loop the intermediate lifts cancel, leaving a conjugate of the loop.
open scoped IsMulCommutative in
private lemma detect_loop {n : ℕ} {w : G (n + 1)} (hw : down n w = 1)
    (h₀ : flow n 0 w = 0) (h₁ : flow n 1 w = 0) : w = 1 := by
  let := layer_comm n
  let s := Function.surjInv (down_surj n)
  have hs (q : G n) : down n (s q) = q := Function.surjInv_eq _ _
  let c (q : G n) (a : G (n + 1)) : Additive (down n).ker :=
    .ofMul ⟨s q * a * (s (q * down n a))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩
  have hc (q a b) : c q (a * b) = c q a + c (q * down n a) b := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change s q * (a * b) * (s (q * down n (a * b)))⁻¹ =
      s q * a * (s (q * down n a))⁻¹ * (s (q * down n a) * b * (s _)⁻¹)
    simp [map_mul, mul_assoc]
  let e (i : Fin 2) : RingOf (G n) →+ Additive (down n).ker :=
    (Finsupp.liftAddHom fun q =>
      (smulAddHom ℤ _).flip (c q (gen (n + 1) i))).comp coeffAddEquiv.toAddMonoidHom
  have he (i q) : e i (of ℤ _ q) = c q (gen (n + 1) i) := by
    simp [e, coeffAddEquiv]
  have h := integrate c hc e he w
  rw [h₀, h₁, map_zero, map_zero, add_zero] at h
  have h' := congrArg (fun a : Additive (down n).ker => a.toMul.val) h
  change s 1 * w * (s (1 * down n w))⁻¹ = 1 at h'
  simpa [hw, mul_inv_eq_one] using h'


private lemma flow_ext {n : ℕ} {a b : G (n + 1)} (hp : down n a = down n b)
    (h : ∀ i, flow n i a = flow n i b) : a = b := by
  have hf (i) : flow n i (a * b⁻¹) = 0 := by
    rw [flow_mul, h i, hp, ← flow_mul, mul_inv_cancel, flow_one]
  exact mul_inv_eq_one.mp (detect_loop (by simp only [map_mul, map_inv, hp, mul_inv_cancel])
    (hf 0) (hf 1))

-- First separate the two factors downstairs, then separate their edge counts in the
-- two fibers. The second factor's counts have a fixed left translate in these fibers.
private lemma unique_step (n : ℕ) [UniqueProds (G n)] : UniqueProds (G (n + 1)) := by
  classical
  constructor
  intro A B hA hB
  obtain ⟨x, hx, y, hy, hu⟩ := UniqueProds.uniqueMul_of_nonempty
    (hA.image (down n)) (hB.image (down n))
  let A' := A.filter (fun a => down n a = x)
  let B' := B.filter (fun b => down n b = y)
  have ha : A'.Nonempty := by simpa [A', Finset.Nonempty] using hx
  have hb : B'.Nonempty := by simpa [B', Finset.Nonempty] using hy
  let d (a : G (n + 1)) (i : Fin 2) := (flow n i a).coeff
  let e (b : G (n + 1)) (i : Fin 2) := (of ℤ _ x * flow n i b).coeff
  obtain ⟨u, hu', v, hv', hs⟩ := UniqueSums.uniqueAdd_of_nonempty (ha.image d) (hb.image e)
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hv'
  obtain ⟨haA, hax⟩ := Finset.mem_filter.mp ha'
  obtain ⟨hbB, hby⟩ := Finset.mem_filter.mp hb'
  refine ⟨a, haA, b, hbB, ?_⟩
  intro a' b' haA' hbB' heq
  obtain ⟨hax', hby'⟩ := hu (Finset.mem_image_of_mem _ haA') (Finset.mem_image_of_mem _ hbB')
    (by rw [← map_mul, heq, map_mul, hax, hby])
  have eq : d a' + e b' = d a + e b := by
    funext i
    have h := congrArg (flow n i) heq
    rw [flow_mul, flow_mul, hax, hax'] at h
    exact congrArg coeff h
  have hd := (hs (Finset.mem_image_of_mem d (show a' ∈ A' from Finset.mem_filter.mpr ⟨haA', hax'⟩))
    (Finset.mem_image_of_mem e (show b' ∈ B' from Finset.mem_filter.mpr ⟨hbB', hby'⟩)) eq).1
  have he : a' = a := flow_ext (hax'.trans hax.symm) fun i => MonoidAlgebra.ext (congrFun hd i)
  exact ⟨he, mul_left_cancel (he ▸ heq : a * b' = a * b)⟩

private lemma trivial_zero (a : G 0) : a = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries F 0) a
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top _)

private lemma unique_prods (n : ℕ) : UniqueProds (G n) := by
  induction n with
  | zero =>
    let : Subsingleton (G 0) := ⟨fun a b => (trivial_zero a).trans (trivial_zero b).symm⟩
    exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a, ha, b, hb, UniqueMul.of_subsingleton⟩⟩
  | succ n ih => exact unique_step n

private lemma gen_ne_one {n : ℕ} (hn : 1 ≤ n) : of ℤ _ (gen n 1) ≠ 1 := by
  obtain _ | k := n
  · omega
  intro h
  have hg : gen (k + 1) 1 = 1 := of_injective (h.trans (map_one (of ℤ _)).symm)
  have hf := flow_gen k 1 1
  rw [hg, flow_one, ite_eq_left rfl] at hf
  exact zero_ne_one hf

-- In rank two the boundary determines the second coordinate from the first.
private lemma flow_ext_first {n : ℕ} (hn : 1 ≤ n) {a b : G (n + 1)}
    (hp : down n a = down n b) (hf : flow n 0 a = flow n 0 b) : a = b := by
  let := unique_prods n
  have h := boundary a
  rw [hp, boundary b, hf] at h
  have hy := mul_right_cancel₀ (sub_ne_zero.mpr (gen_ne_one hn)) (add_left_cancel h)
  apply flow_ext hp
  intro i
  fin_cases i
  · exact hf
  · exact hy.symm

/-! ### Finite sets with small expansion -/

-- In an abelian group the multiplicity of each factor suffices to recover a product.
private lemma count_products {M : Type} [CommGroup M] [DecidableEq M] (C : Finset M) (k : ℕ) :
    (C ^ k).card ≤ (k + 1) ^ C.card := by
  have h (a : M) (ha : a ∈ C ^ k) : ∃ f : C → Fin (k + 1), ∏ i : C, i.val ^ (f i).val = a := by
    induction k generalizing a with
    | zero =>
      obtain rfl : a = 1 := by simpa using ha
      exact ⟨fun _ => 0, by simp⟩
    | succ k ih =>
      rw [pow_succ] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp ha
      obtain ⟨f, rfl⟩ := ih b hb
      let j : C := ⟨c, hc⟩
      refine ⟨fun i => ⟨(f i).val + if i = j then 1 else 0, by split <;> omega⟩, ?_⟩
      simp only [pow_add, Finset.prod_mul_distrib]
      congr 1
      have hi (i : C) : i.val ^ (if i = j then 1 else 0 : ℕ) = if i = j then i.val else 1 := by
        split <;> simp
      simp [hi, j]
  have hcard := Finset.card_le_card_of_surjOn (s := Finset.univ)
    (t := C ^ k) (fun f : C → Fin (k + 1) => ∏ i : C, i.val ^ (f i).val)
    (fun a ha => by obtain ⟨f, hf⟩ := h a ha; exact ⟨f, Finset.mem_univ _, hf⟩)
  simpa [Fintype.card_fun] using hcard

-- If every successive ratio were at least a / b, growth would be exponential.
private lemma small_ratio {M : Type} [CommGroup M] [DecidableEq M] (C : Finset M) (hC : C.Nonempty)
    {a b : ℕ} (hb : 0 < b) (hab : b < a) :
    ∃ D : Finset M, D.Nonempty ∧ (D * C).card * b < a * D.card := by
  let r : ℝ := (a : ℝ) / b
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : 1 < r := (one_lt_div hb').mpr (by exact_mod_cast hab)
  have hr' : 0 < r := zero_lt_one.trans hr
  by_contra! h
  have hg (k : ℕ) : r ^ k ≤ ((C ^ k).card : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ]
      refine (mul_le_mul_of_nonneg_left ih hr'.le).trans ?_
      unfold r
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hb').mpr
      exact_mod_cast h (C ^ k) hC.pow
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt C.card hr).eventually
      (gt_mem_nhds (inv_pos.mpr hr')))
  have hsmall := (div_lt_iff₀ (pow_pos hr' (k + 1))).mp (hk (k + 1) (Nat.le_succ _))
  rw [pow_succ', inv_mul_cancel_left₀ hr'.ne'] at hsmall
  have hbound := (hg k).trans (show ((C ^ k).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ C.card by
    exact_mod_cast count_products C k)
  exact hsmall.not_ge hbound

open scoped IsMulCommutative in
private lemma small_doubling (n : ℕ) : ∀ [DecidableEq (G n)] (S : Finset (G n)),
    S.Nonempty → ∃ T : Finset (G n), T.Nonempty ∧ (T * S).card < 2 * T.card := by
  classical
  induction n with
  | zero =>
    intro _ S _
    refine ⟨{1}, Finset.singleton_nonempty _, ?_⟩
    rw [Finset.card_singleton, mul_one]
    exact Nat.lt_succ_of_le (Finset.card_le_one.mpr fun a _ b _ =>
      (trivial_zero a).trans (trivial_zero b).symm)
  | succ n ih =>
    intro _ S hS
    let := layer_comm n
    let s := Function.surjInv (down_surj n)
    have hs (q : G n) : down n (s q) = q := Function.surjInv_eq _ _
    obtain ⟨B, hB, hsmall⟩ := ih (S.image (down n)) (hS.image _)
    let L := B * S.image (down n)
    have hL : 0 < L.card := Finset.card_pos.mpr (hB.mul (hS.image _))
    -- Record the errors incurred by lifting right multiplication through the section.
    let err (p : G n × G (n + 1)) : (down n).ker :=
      ⟨s p.1 * p.2 * (s (p.1 * down n p.2))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩
    let C := (B ×ˢ S).image err
    obtain ⟨D, hD, hratio⟩ := small_ratio C ((hB.product hS).image err) hL hsmall
    let assemble (p : (down n).ker × G n) := p.1.val * s p.2
    have inj : Function.Injective assemble := by
      rintro ⟨d, x⟩ ⟨e, y⟩ he
      change d.val * s x = e.val * s y at he
      have hxy := congrArg (down n) he
      simp only [map_mul, hs, show down n d.val = 1 from d.property,
        show down n e.val = 1 from e.property, one_mul] at hxy
      subst y
      exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
    let T := (D ×ˢ B).image assemble
    have ht : T.card = D.card * B.card := by
      unfold T
      rw [Finset.card_image_of_injOn inj.injOn, Finset.card_product]
    have sub : T * S ⊆ ((D * C) ×ˢ L).image assemble := by
      intro z hz
      obtain ⟨w, hw, a, ha, rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨⟨d, q⟩, hdq, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hd, hq⟩ := Finset.mem_product.mp hdq
      refine Finset.mem_image.mpr ⟨(d * err (q, a), q * down n a), Finset.mem_product.mpr
        ⟨Finset.mem_mul.mpr ⟨d, hd, err (q, a), Finset.mem_image_of_mem err
          (Finset.mem_product.mpr ⟨hq, ha⟩), rfl⟩,
          Finset.mem_mul.mpr ⟨q, hq, down n a, Finset.mem_image_of_mem _ ha, rfl⟩⟩, ?_⟩
      simp [assemble, err, mul_assoc]
    refine ⟨T, (hD.product hB).image _, ?_⟩
    refine ((Finset.card_le_card sub).trans Finset.card_image_le).trans_lt ?_
    rw [Finset.card_product, ht]
    rw [mul_assoc, mul_comm B.card D.card] at hratio
    exact hratio

/-! ### Left dependence in the group algebra -/

-- Restrict the translates to their common finite support, then extend the resulting
-- dependence by zero. There are two columns for every translating element.
private lemma dependence {Q : Type} [Group Q] (f : Bool → RingOf Q) (T L : Finset Q)
    (hcard : L.card < 2 * T.card)
    (hs : ∀ b (t : T) x, x ∉ L → (of ℤ Q t.val * f b).coeff x = 0) :
    ∃ a : Bool → RingOf Q, a true * f true + a false * f false = 0 ∧ ∃ b, a b ≠ 0 := by
  classical
  let v (p : Bool × T) := of ℤ Q p.2.val * f p.1
  have hdep : ¬ LinearIndependent ℤ (fun p : Bool × T => fun x : L => (v p).coeff x.val) := by
    intro h
    apply hcard.not_ge
    simpa [Fintype.card_prod, Module.finrank_pi] using h.fintype_card_le_finrank
  obtain ⟨z, hz, ⟨b, t⟩, hbt⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hsum : ∑ p, z p • v p = 0 := by
    apply MonoidAlgebra.ext
    ext x
    rw [coeff_sum, Finsupp.finsetSum_apply]
    by_cases hx : x ∈ L
    · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, coeff_smul,
        Finsupp.smul_apply, coeff_zero, Finsupp.zero_apply] using congrFun hz ⟨x, hx⟩
    · rw [coeff_zero, Finsupp.zero_apply]
      exact Finset.sum_eq_zero fun p _ => by simp only [v, coeff_smul_apply, hs _ _ _ hx, smul_zero]
  let a (i : Bool) := ∑ s : T, z (i, s) • of ℤ Q s.val
  refine ⟨a, ?_, b, ?_⟩
  · rw [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    simpa only [a, Finset.sum_mul, smul_mul_assoc, v] using hsum
  · have hat : (a b).coeff t.val = z (b, t) := by
      simp [a, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    intro h
    rw [h, coeff_zero, Finsupp.zero_apply] at hat
    exact hbt hat.symm

private lemma left_relation {n : ℕ} (r m : RingOf (G n)) (hr : r ≠ 0) :
    ∃ a b : RingOf (G n), b ≠ 0 ∧ a * r + b * m = 0 := by
  classical
  let := unique_prods n
  let S := r.coeff.support ∪ m.coeff.support
  have hS : S.Nonempty := (Finsupp.support_nonempty_iff.mpr
    (show r.coeff ≠ 0 from fun h => hr (MonoidAlgebra.ext h))).mono Finset.subset_union_left
  obtain ⟨T, _, hcard⟩ := small_doubling n S hS
  let f (b : Bool) := if b then r else m
  have hs (b) (t : T) (x) (hx : x ∉ T * S) : (of ℤ _ t.val * f b).coeff x = 0 := by
    rw [of_apply, coeff_single_mul_apply, one_mul]
    by_contra h
    apply hx
    refine Finset.mem_mul.mpr ⟨t.val, t.property, t.val⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
    have hm := Finsupp.mem_support_iff.mpr h
    cases b
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ hm
  obtain ⟨a, ha, b, hb⟩ := dependence f T (T * S) hcard hs
  change a true * r + a false * m = 0 at ha
  refine ⟨a true, a false, ?_, ha⟩
  intro h
  rw [h, zero_mul, add_zero] at ha
  cases b
  · exact hb h
  · exact hb ((mul_eq_zero.mp ha).resolve_right hr)

private lemma flow_prod {n : ℕ} {w : G (n + 1)} (hw : down n w = 1) (z : G (n + 1)) :
    flow n 0 (w * z) = flow n 0 w + flow n 0 z := by
  rw [flow_mul, hw, map_one, one_mul]

private lemma flow_conj {n : ℕ} {w : G (n + 1)} (hw : down n w = 1) (g : G (n + 1)) :
    flow n 0 (g * w * g⁻¹) = of ℤ _ (down n g) * flow n 0 w := by
  rw [flow_mul, flow_mul, map_mul, hw, mul_one, add_right_comm, ← flow_mul,
    mul_inv_cancel, flow_one, zero_add]

private lemma flow_zpow {n : ℕ} {w : G (n + 1)} (hw : down n w = 1) (k : ℤ) :
    flow n 0 (w ^ k) = k • flow n 0 w := by
  let f : (down n).ker →* Multiplicative (RingOf (G n)) :=
    { toFun := fun a => .ofAdd (flow n 0 a.val)
      map_one' := congrArg Multiplicative.ofAdd (flow_one n 0)
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (flow_prod a.property b.val) }
  have h := map_zpow f (⟨w, hw⟩ : (down n).ker) k
  exact congrArg Multiplicative.toAdd h

-- Once an endomorphism fixes the quotient, the same left coefficients act before
-- and after applying it. Realize such linear combinations by products of loops.
private lemma scale_loop {n : ℕ} {φ : G (n + 1) →* G (n + 1)}
    (hp : ∀ g, down n (φ g) = down n g) {w : G (n + 1)} (hw : down n w = 1)
    (a : RingOf (G n)) : ∃ u, down n u = 1 ∧ flow n 0 u = a * flow n 0 w ∧
      flow n 0 (φ u) = a * flow n 0 (φ w) := by
  induction a using MonoidAlgebra.induction_on with
  | of q =>
    obtain ⟨g, rfl⟩ := down_surj n q
    refine ⟨g * w * g⁻¹, by simp [hw], flow_conj hw g, ?_⟩
    rw [map_mul, map_mul, map_inv, flow_conj (map_layer φ hw), hp]
  | add a b ha hb =>
    obtain ⟨u, hu, hu₀, hu₁⟩ := ha
    obtain ⟨v, hv, hv₀, hv₁⟩ := hb
    refine ⟨u * v, by simp [hu, hv], ?_, ?_⟩
    · rw [flow_prod hu, hu₀, hv₀, add_mul]
    · rw [map_mul, flow_prod (map_layer φ hu), hu₁, hv₁, add_mul]
  | smul k a ha =>
    obtain ⟨u, hu, hu₀, hu₁⟩ := ha
    refine ⟨u ^ k, by simp [hu], ?_, ?_⟩
    · rw [flow_zpow hu, hu₀, smul_mul_assoc]
    · rw [map_zpow, flow_zpow (map_layer φ hu), hu₁, smul_mul_assoc]

private lemma fix_layer {n : ℕ} (hn : 1 ≤ n) {φ : G (n + 1) →* G (n + 1)}
    (hp : ∀ g, down n (φ g) = down n g) {r : G (n + 1)} (hr : down n r = 1)
    (hne : flow n 0 r ≠ 0) (hfix : flow n 0 (φ r) = flow n 0 r)
    {m : G (n + 1)} (hm : down n m = 1) : φ m = m := by
  let := unique_prods n
  obtain ⟨a, b, hb, hrel⟩ := left_relation _ (flow n 0 m) hne
  obtain ⟨u, hu, hu₀, hu₁⟩ := scale_loop hp hr a
  obtain ⟨v, hv, hv₀, hv₁⟩ := scale_loop hp hm b
  have he : u * v = 1 := flow_ext_first hn (by simp [hu, hv])
    (by rw [flow_prod hu, hu₀, hv₀, hrel, flow_one])
  have hf : flow n 0 (φ (u * v)) = 0 := by rw [he, map_one, flow_one]
  rw [map_mul, flow_prod (map_layer φ hu), hu₁, hv₁, hfix] at hf
  exact flow_ext_first hn (hp m) (mul_left_cancel₀ hb (add_left_cancel (hf.trans hrel.symm)))

/-! ### Encoding three loops in one -/

private lemma max_coeff {Q : Type} [Group Q] (f : RingOf Q) :
    ∃ q, ∀ x, |f.coeff x| ≤ |f.coeff q| := by
  classical
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image (insert 1 f.coeff.support)
    (fun q => |f.coeff q|) (Finset.insert_nonempty _ _)
  refine ⟨q, fun x => ?_⟩
  by_cases h : f.coeff x = 0
  · rw [h, abs_zero]
    exact abs_nonneg _
  · exact hq x (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr h))

-- At a largest discrepancy K in the high digit, the lower two digits can each
-- differ by at most 2C + K. With this base they cannot compensate even one unit.
private lemma top_digit {C K B : ℤ} (hc : 0 ≤ C) (hk : 0 ≤ K) (hb : B = 8 * (C + 1))
    (h : B ^ 2 * K ≤ (2 * C + K) + B * (2 * C + K)) : K = 0 := by
  by_contra hne
  have h1 : 1 ≤ K := by omega
  have hpos : 0 ≤ B ^ 2 - B - 1 := by nlinarith
  have h2 : B ^ 2 - B - 1 ≤ 2 * C + B * (2 * C) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos]
  subst B
  nlinarith [sq_nonneg C]

private lemma low_digits {C B a b : ℤ} (hc : 0 ≤ C) (hb : B = 8 * (C + 1))
    (ha : |a| ≤ 2 * C) (h : a + B * b = 0) : a = 0 ∧ b = 0 := by
  have hB : 0 < B := by omega
  have hd : B ∣ a := ⟨-b, by linarith⟩
  have ha' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [abs_le] at ha; omega)
  rw [ha', zero_add] at h
  exact ⟨ha', (mul_eq_zero.mp h).resolve_left hB.ne'⟩

private def encode {Q : Type} [Group Q] (B : ℤ) (x y : Q) (f : RingOf Q) : RingOf Q :=
  of ℤ _ x * f + B • (of ℤ _ y * f) + B ^ 2 • f

private lemma decode {Q : Type} [Group Q] [UniqueProds Q] {C B : ℤ} (hc : 0 ≤ C)
    (hb : B = 8 * (C + 1)) {x y x' y' : Q} {f g : RingOf Q} (hf : f ≠ 0)
    (bound : ∀ t, |f.coeff t| ≤ C) (he : encode B x y f = encode B x' y' g) :
    g = f ∧ x' = x ∧ y' = y := by
  let d (u v t : Q) := f.coeff (u⁻¹ * t) - g.coeff (v⁻¹ * t)
  have eq (t : Q) : d x x' t + B * d y y' t = B ^ 2 * (g.coeff t - f.coeff t) := by
    have h := congrArg (fun z : RingOf Q => z.coeff t) he
    simp only [encode, of_apply, coeff_add, Finsupp.add_apply, coeff_smul_apply,
      coeff_single_mul_apply, one_mul, smul_eq_mul] at h
    unfold d
    linarith
  obtain ⟨q, hq⟩ := max_coeff (g - f)
  simp only [coeff_sub, Finsupp.sub_apply] at hq
  let K := |g.coeff q - f.coeff q|
  have hdiff (u v t : Q) : |d u v t| ≤ 2 * C + K := by
    have h := abs_le.mp (hq (v⁻¹ * t))
    have h₁ := abs_le.mp (bound (u⁻¹ * t))
    have h₂ := abs_le.mp (bound (v⁻¹ * t))
    unfold d K
    rw [abs_le]
    omega
  have hB : 0 ≤ B := by omega
  have hk : K = 0 := by
    apply top_digit hc (abs_nonneg _) hb
    calc
      B ^ 2 * K = |d x x' q + B * d y y' q| := by
        rw [eq, abs_mul, abs_of_nonneg (sq_nonneg B)]
      _ ≤ |d x x' q| + |B * d y y' q| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hB]
        exact add_le_add (hdiff ..) (mul_le_mul_of_nonneg_left (hdiff ..) hB)
  have hg : g = f := by
    apply MonoidAlgebra.ext
    ext t
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hq t).trans_eq hk) (abs_nonneg _)))
  have hl (t : Q) : d x x' t = 0 ∧ d y y' t = 0 := by
    refine low_digits hc hb (by simpa only [hk, add_zero] using hdiff x x' t) ?_
    rw [eq, hg, sub_self, mul_zero]
  have same (u v : Q) (h : ∀ t, d u v t = 0) : v = u := by
    apply of_injective (R := ℤ)
    apply mul_right_cancel₀ hf
    apply MonoidAlgebra.ext
    ext t
    have ht := sub_eq_zero.mp (h t)
    simpa only [of_apply, coeff_single_mul_apply, one_mul, hg] using ht.symm
  exact ⟨hg, same _ _ (fun t => (hl t).1), same _ _ (fun t => (hl t).2)⟩

private def marker {E : Type} [Group E] (B : ℤ) (x y r : E) : E :=
  x * r * x⁻¹ * (y * r * y⁻¹) ^ B * r ^ (B ^ 2)

private lemma marker_flow {n : ℕ} (B : ℤ) (x y : G (n + 1)) {r : G (n + 1)}
    (hr : down n r = 1) : flow n 0 (marker B x y r) =
      encode B (down n x) (down n y) (flow n 0 r) := by
  have hx : down n (x * r * x⁻¹) = 1 := by simp [hr]
  have hy : down n (y * r * y⁻¹) = 1 := by simp [hr]
  have hxy : down n (x * r * x⁻¹ * (y * r * y⁻¹) ^ B) = 1 := by
    rw [map_mul, hx, map_zpow, hy, one_zpow, one_mul]
  rw [marker, flow_prod hxy, flow_prod hx, flow_zpow hy, flow_zpow hr, flow_conj hr,
    flow_conj hr, encode]

private lemma test_of_loop {n : ℕ} (hn : 1 ≤ n) (r : G (n + 1))
    (hr : down n r = 1) (hne : r ≠ 1) : ∃ u : G (n + 1), IsTestElement u := by
  let := unique_prods n
  have hf : flow n 0 r ≠ 0 := fun h => hne (flow_ext_first hn (hr.trans (map_one _).symm)
    (h.trans (flow_one n 0).symm))
  obtain ⟨q, hq⟩ := max_coeff (flow n 0 r)
  let B := 8 * (|(flow n 0 r).coeff q| + 1)
  let x := gen (n + 1) 0
  let y := gen (n + 1) 1
  refine ⟨marker B x y r, ?_⟩
  intro φ hφ
  have h : marker B x y r = marker B (φ x) (φ y) (φ r) := by
    simpa only [marker, map_mul, map_zpow, map_inv] using hφ.symm
  have he := congrArg (flow n 0) h
  rw [marker_flow B x y hr, marker_flow B _ _ (map_layer φ hr)] at he
  obtain ⟨hfix, hx, hy⟩ := decode (abs_nonneg _) rfl hf hq he
  have hp (g) : down n (φ g) = down n g := by
    have hh : ((down n).comp φ).comp (proj (n + 1)) = (down n).comp (proj (n + 1)) := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · exact hx
      · exact hy
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.derivedSeries F (n + 1)) g
    exact DFunLike.congr_fun hh w
  have fix {m} (hm : down n m = 1) : φ m = m := fix_layer hn hp hr hf hfix hm
  constructor
  · intro a b hab
    have hd : down n (a * b⁻¹) = 1 := by
      rw [← hp, map_mul φ, map_inv φ, hab, mul_inv_cancel, map_one]
    exact mul_inv_eq_one.mp (by rw [← fix hd, map_mul, map_inv, hab, mul_inv_cancel])
  · intro z
    have hd : down n ((φ z)⁻¹ * z) = 1 := by rw [map_mul, map_inv, hp, inv_mul_cancel]
    exact ⟨z * ((φ z)⁻¹ * z), by rw [map_mul, fix hd, mul_inv_cancel_left]⟩

-- The images of the generators commute in G₁ but not in G₂.
private lemma first_layer : ¬ Function.Injective (down 1) := by
  intro hinj
  have hc : ⁅gen 1 0, gen 1 1⁆ = 1 := by
    rw [gen, gen, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have h : gen 2 0 * gen 2 1 = gen 2 1 * gen 2 0 := by
    apply hinj
    rw [map_mul, map_mul]
    exact commutatorElement_eq_one_iff_mul_comm.mp hc
  have he := congrArg (flow 1 0) h
  rw [flow_mul, flow_mul, flow_gen, flow_gen] at he
  apply gen_ne_one (n := 1) le_rfl
  simp [-of_apply] at he
  exact he.symm

private lemma test_of_equiv {E Q : Type} [Group E] [Group Q] (e : E ≃* Q)
    (h : ∃ u : Q, IsTestElement u) : ∃ u : E, IsTestElement u := by
  obtain ⟨u, hu⟩ := h
  refine ⟨e.symm u, fun φ hφ => ?_⟩
  let ψ := e.toMonoidHom.comp (φ.comp e.symm.toMonoidHom)
  have hψ := hu ψ (by change e (φ (e.symm u)) = u; rw [hφ, e.apply_symm_apply])
  simpa [Function.comp_def, ψ] using e.symm.bijective.comp (hψ.comp e.bijective)

private lemma exists_test (n : ℕ) (hn : 1 ≤ n) : ∃ u : G (n + 1), IsTestElement u := by
  have noninj (k : ℕ) (hk : 1 ≤ k) (h : ¬ Function.Injective (down k)) :
      ∃ u : G (k + 1), IsTestElement u := by
    rw [← MonoidHom.ker_eq_bot_iff] at h
    obtain ⟨r, hr, hne⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left h
    exact test_of_loop hk r hr hne
  induction n, hn using Nat.le_induction with
  | base => exact noninj 1 le_rfl first_layer
  | succ k hk ih =>
    by_cases h : Function.Injective (down (k + 1))
    · exact test_of_equiv (MulEquiv.ofBijective _ ⟨h, down_surj _⟩) ih
    · exact noninj _ (Nat.le_succ_of_le hk) h

end

/--
Resolved true (Timoshenko): for every `d > 2` the
free soluble group `F₂/F₂⁽ᵈ⁾` of rank `2` and derived length `d` has a test element. Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 14.88 (B. Fine, V. Shpilrain);
resolution: E. I. Timoshenko, Computing test rank for a free solvable group, Algebra and Logic 45
(2006), no. 4, 254-260, main result (the test rank of a non-abelian free solvable group of finite
rank is one less than its rank, so F₂/F₂⁽ᵈ⁾ has test elements for every d > 2), as recorded in V.
Shpilrain's list of open problems in combinatorial group theory, problem (S9); Kourovka Archive,
Problem 14.88, https://shpilrain.ccny.cuny.edu/gworld/problems/Back2.html.
-/
theorem freeSolubleRankTwoHasTestElement_holds : freeSolubleRankTwoHasTestElement := by
  intro d hd
  obtain _ | n := d
  · omega
  exact exists_test n (by omega)

end MathlibExt.GroupTheory.FreeSolubleTestElementKourovka14Problem88Wanted
