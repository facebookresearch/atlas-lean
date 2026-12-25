/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.RelativeTwisting
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Elements of a free group which no automorphism inverts

A free group of finite rank at least two contains elements which no automorphism sends to their
inverse, and they can be chosen positive and filling (`FreeGroup.exists_chiral_isFilling`). Let `w`
be an element which no automorphism inverts. If `w` commutes with its image under an automorphism,
then this image is `w` (`FreeGroup.map_eq_self_of_commute`), and no image of `w` under an
automorphism commutes with a free generator (`FreeGroup.not_commute_of_chiral`).
-/

namespace FreeGroup

/-! ### The group of order 63 -/

/-- The semidirect product of `ZMod 7` by `ZMod 9`, where the generator acts by doubling. -/
@[ext]
private structure Q63 where
  a : ZMod 7
  t : ZMod 9
deriving DecidableEq

namespace Q63

private def act (t : ZMod 9) : ZMod 7 := 2 ^ t.val

private theorem act_add : ∀ s t, act (s + t) = act s * act t := by decide

private theorem act_zero : act 0 = 1 := by decide

private instance instMul : Mul Q63 := ⟨fun p q => ⟨p.a + act p.t * q.a, p.t + q.t⟩⟩

private instance instOne : One Q63 := ⟨⟨0, 0⟩⟩

private instance instInv : Inv Q63 := ⟨fun p => ⟨-(act (-p.t) * p.a), -p.t⟩⟩

private theorem mul_a (p q : Q63) : (p * q).a = p.a + act p.t * q.a := rfl
private theorem mul_t (p q : Q63) : (p * q).t = p.t + q.t := rfl
private theorem one_a : (1 : Q63).a = 0 := rfl
private theorem one_t : (1 : Q63).t = 0 := rfl
private theorem inv_a (p : Q63) : p⁻¹.a = -(act (-p.t) * p.a) := rfl
private theorem inv_t (p : Q63) : p⁻¹.t = -p.t := rfl

private instance instGroup : Group Q63 :=
  Group.ofLeftAxioms
    (by
      intro p q r
      ext
      · simp only [mul_a, mul_t, act_add]
        ring
      · simp only [mul_t]
        ring)
    (by
      intro p
      ext
      · simp only [mul_a, one_a, one_t, act_zero]
        ring
      · simp only [mul_t, one_t]
        ring)
    (by
      intro p
      ext
      · simp only [mul_a, inv_a, inv_t, one_a]
        ring
      · simp only [mul_t, inv_t, one_t]
        ring)

private def equivProd : Q63 ≃ ZMod 7 × ZMod 9 where
  toFun p := (p.a, p.t)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintype : Fintype Q63 := Fintype.ofEquiv _ equivProd.symm

private theorem card_eq : Fintype.card Q63 = 63 := by
  rw [Fintype.card_congr equivProd]
  simp [ZMod.card]

private theorem pow_eq_one {K : ℕ} (hK : 63 ∣ K) (p : Q63) : p ^ K = 1 := by
  obtain ⟨k, rfl⟩ := hK
  have h : p ^ 63 = 1 := by
    have := pow_card_eq_one (x := p)
    rwa [card_eq] at this
  rw [pow_mul, h, one_pow]

/-- The commutator used in the chiral word. -/
private def comm (x y : Q63) : Q63 := x * y * x⁻¹ * y⁻¹

/-- The value of the chiral word. -/
private def val (x y : Q63) : Q63 :=
  x * x * x * (x⁻¹ * comm x y * x) * ((comm x y)⁻¹ * (comm x y)⁻¹)

private theorem act_mul_act_neg : ∀ t, act t * act (-t) = 1 := by decide

private theorem comm_t (x y : Q63) : (comm x y).t = 0 := by
  simp only [comm, mul_t, inv_t]
  ring

private theorem comm_a (x y : Q63) :
    (comm x y).a = x.a + act x.t * y.a - act y.t * x.a - y.a := by
  have h1 := act_mul_act_neg x.t
  have h2 := act_mul_act_neg y.t
  simp only [comm, mul_a, mul_t, inv_a, inv_t, act_add]
  linear_combination (-act y.t * x.a - y.a * act y.t * act (-y.t)) * h1 - y.a * h2

private theorem val_t (x y : Q63) : (val x y).t = 3 * x.t := by
  simp only [val, mul_t, inv_t, comm_t]
  ring

private theorem val_a (x y : Q63) : (val x y).a =
    x.a * (1 + act x.t + act x.t * act x.t) +
      act x.t * act x.t * act x.t * ((act (-x.t) - 2) * (comm x y).a) := by
  have h1 := act_mul_act_neg x.t
  simp only [val, mul_a, mul_t, inv_a, inv_t, act_add, comm_t, neg_zero, act_zero]
  linear_combination (-2 * act x.t * act x.t * act x.t * (comm x y).a) * h1

/-- The central element of order three, which no automorphism inverts. -/
private def z : Q63 := ⟨0, 3⟩

private theorem val_eq_inv {x y : Q63} (h : 3 * x.t = 6) : val x y = z⁻¹ := by
  have key : ∀ t : ZMod 9, 3 * t = 6 → 1 + act t + act t * act t = 0 ∧ act (-t) - 2 = 0 := by
    decide
  obtain ⟨h1, h2⟩ := key x.t h
  ext
  · rw [val_a, h1, h2, inv_a]
    simp [z]
  · rw [val_t, h, inv_t]
    decide

private theorem of_val_eq {x y : Q63} (h : val x y = z) : 3 * x.t = 3 := by
  rw [← val_t x y, h]
  rfl

end Q63

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A positive word on two letters whose value at `(x, y)` in a group of exponent dividing 63 is
`x ^ 3 * x⁻¹ * ⁅x, y⁆ * x * ⁅x, y⁆⁻¹ * ⁅x, y⁆⁻¹`. -/
private def chiral₀ (i j : α) : FreeGroup α :=
  of i * of i * of i * (of i ^ 62 * (of i * of j * of i ^ 62 * of j ^ 62) * of i) *
    ((of i * of j * of i ^ 62 * of j ^ 62) ^ 62 * (of i * of j * of i ^ 62 * of j ^ 62) ^ 62)

omit [Fintype α] [DecidableEq α] in
private theorem chiral₀_positive (i j : α) : chiral₀ i j ∈ positiveWords α := by
  have hi := of_mem_positiveWords i
  have hj := of_mem_positiveWords j
  have hc : of i * of j * of i ^ 62 * of j ^ 62 ∈ positiveWords α :=
    mul_mem (mul_mem (mul_mem hi hj) (pow_mem hi _)) (pow_mem hj _)
  exact mul_mem (mul_mem (mul_mem (mul_mem hi hi) hi) (mul_mem (mul_mem (pow_mem hi _) hc) hi))
    (mul_mem (pow_mem hc _) (pow_mem hc _))

omit [Fintype α] [DecidableEq α] in
private theorem lift_chiral₀ (g : α → Q63) (i j : α) :
    lift g (chiral₀ i j) = Q63.val (g i) (g j) := by
  have hp : ∀ p : Q63, p ^ 62 = p⁻¹ := by
    intro p
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact Q63.pow_eq_one dvd_rfl p
  simp only [chiral₀, _root_.map_mul, _root_.map_pow, lift_apply_of, hp]
  rfl

omit [DecidableEq α] in
/-- **Chirality.** No automorphism inverts the filling words built from the chiral word. -/
private theorem map_ne_inv {i j : α} (hij : i ≠ j) {K : ℕ} (hK : 63 ∣ K)
    (h : MulAut (FreeGroup α)) :
    h (fillingWord (chiral₀ i j) K) ≠ (fillingWord (chiral₀ i j) K)⁻¹ := by
  classical
  intro hinv
  set w := fillingWord (chiral₀ i j) K with hw
  have hval : ∀ g : α → Q63, lift g w = Q63.val (g i) (g j) := fun g => by
    rw [hw, map_fillingWord _ _ (Q63.pow_eq_one hK), lift_chiral₀]
  -- precomposition with the automorphism, on tuples
  let T : (α → Q63) → (α → Q63) := fun g k => lift g (h (of k))
  have hT : ∀ g x, lift (T g) x = lift g (h x) := by
    intro g x
    have : lift (T g) = (lift g).comp h.toMonoidHom := by
      refine FreeGroup.ext_hom _ _ fun k => ?_
      rw [lift_apply_of]
      rfl
    rw [this]
    rfl
  have hTinj : Function.Injective T := by
    intro g g' hgg
    funext k
    have h1 := hT g (h⁻¹ (of k))
    have h2 := hT g' (h⁻¹ (of k))
    rw [hgg, h2] at h1
    simpa using h1.symm
  let Sm : Finset (α → Q63) := Finset.univ.filter fun g => Q63.val (g i) (g j) = Q63.z⁻¹
  let Sp : Finset (α → Q63) := Finset.univ.filter fun g => Q63.val (g i) (g j) = Q63.z
  let A : Finset (α → Q63) := Finset.univ.filter fun g => 3 * (g i).t = 6
  let B : Finset (α → Q63) := Finset.univ.filter fun g => 3 * (g i).t = 3
  have c1 : Sm.card ≤ Sp.card := by
    refine Finset.card_le_card_of_injOn T (fun g hg => ?_) hTinj.injOn
    have hg' : Q63.val (g i) (g j) = Q63.z⁻¹ := by simpa [Sm] using hg
    have : Q63.val (T g i) (T g j) = Q63.z := by
      rw [← hval, hT, hinv, _root_.map_inv, hval, hg', inv_inv]
    simpa [Sp] using this
  have c2 : A.card ≤ Sm.card := by
    refine Finset.card_le_card fun g hg => ?_
    have hg' : 3 * (g i).t = 6 := by simpa [A] using hg
    simpa [Sm] using Q63.val_eq_inv hg'
  have c3 : Sp.card < B.card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun g hg => ?_).2 ?_)
    · have hg' : Q63.val (g i) (g j) = Q63.z := by simpa [Sp] using hg
      simpa [B] using Q63.of_val_eq hg'
    · refine ⟨fun k => if k = i then ⟨0, 1⟩ else ⟨1, 0⟩, ?_, ?_⟩
      · simp [B]
      · have : Q63.val ⟨0, 1⟩ ⟨1, 0⟩ ≠ Q63.z := by decide
        simpa [Sp, hij.symm] using this
  have c4 : B.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn
      (fun g => Function.update g i ⟨(g i).a, -(g i).t⟩) (fun g hg => ?_) ?_
    · have hg' : 3 * (g i).t = 3 := by simpa [B] using hg
      have : 3 * -(g i).t = 6 := by
        rw [mul_neg, hg']
        decide
      simpa [A] using this
    · intro g _ g' _ hgg
      funext k
      by_cases hk : k = i
      · subst hk
        have h1 := congrFun hgg k
        simp only [Function.update_self, Q63.mk.injEq, neg_inj] at h1
        exact Q63.ext h1.1 h1.2
      · have h1 := congrFun hgg k
        simpa [hk] using h1
  omega

/-- **An element which no automorphism inverts.** Let $F$ be the free group on a finite set $X$ with
at least two elements. There is an element $w \in F$ which is a product of elements of $X$, which no
automorphism of $F$ sends to $w^{-1}$, and which is filling: for every injective endomorphism
$\varphi$ of $F$ there is $u \in F$ with
$\sum_{x \in X} |u\varphi(x)u^{-1}| \le |\varphi(w)^2| - |\varphi(w)|$, where $|\cdot|$ is the
length of reduced words. -/
public theorem exists_chiral_isFilling [Nontrivial α] :
    ∃ w : FreeGroup α, w ∈ positiveWords α ∧ IsFilling w ∧
      ∀ h : MulAut (FreeGroup α), h w ≠ w⁻¹ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  refine ⟨fillingWord (chiral₀ i j) (63 * Fintype.card α),
    fillingWord_mem_positiveWords (chiral₀_positive i j) _,
    isFilling_fillingWord (chiral₀_positive i j) (by omega), map_ne_inv hij (dvd_mul_right _ _)⟩

/-! ### The orbit of a chiral element -/

section Orbit

variable {β : Type*} {w : FreeGroup β}

private theorem ne_one_of_chiral (hw : ∀ h : MulAut (FreeGroup β), h w ≠ w⁻¹) : w ≠ 1 := by
  rintro rfl
  exact hw 1 (by simp)

/-- **Commuting images of an element which no automorphism inverts.** Let $w$ be an element of a
free group $F$ which no automorphism of $F$ sends to $w^{-1}$. If $\gamma$ is an automorphism of $F$
and $w$ commutes with $\gamma(w)$, then $\gamma(w) = w$. -/
public theorem map_eq_self_of_commute (hw : ∀ h : MulAut (FreeGroup β), h w ≠ w⁻¹)
    {γ : MulAut (FreeGroup β)} (hc : Commute w (γ w)) : γ w = w := by
  have hw1 := ne_one_of_chiral hw
  have hγ1 : γ w ≠ 1 := fun h => hw1 (γ.injective (h.trans (_root_.map_one γ).symm))
  obtain ⟨⟨r, hr⟩, hgen⟩ := IsFreeGroup.isCyclic_centralizer hw1
  have hgen' : ∀ x, Commute x w → ∃ m : ℤ, x = r ^ m := by
    intro x hx
    obtain ⟨m, hm⟩ := hgen ⟨x, Subgroup.mem_centralizer_singleton_iff.2 hx.eq⟩
    exact ⟨m, by simpa using (congrArg Subtype.val hm).symm⟩
  have hrw : Commute r w := Subgroup.mem_centralizer_singleton_iff.1 hr
  obtain ⟨a, ha⟩ := hgen' w (Commute.refl w)
  -- the automorphism preserves the centraliser of `w`
  have h1 : Commute (γ r) w := by
    have : Commute (γ r) (γ w) := hrw.map γ
    exact IsFreeGroup.commute_trans this hc.symm hγ1
  have h2 : Commute (γ⁻¹ r) w := by
    have h3 : Commute (γ⁻¹ w) w := by
      have := hc.map γ⁻¹
      simpa using this
    have h4 : Commute (γ⁻¹ r) (γ⁻¹ w) := hrw.map γ⁻¹
    have h5 : γ⁻¹ w ≠ 1 := fun h => hw1 (γ⁻¹.injective (h.trans (_root_.map_one γ⁻¹).symm))
    exact IsFreeGroup.commute_trans h4 h3 h5
  obtain ⟨c, hc'⟩ := hgen' _ h1
  obtain ⟨d, hd⟩ := hgen' _ h2
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact hw1 (by simpa using ha)
  have h3 : r ^ (c * d) = r ^ (1 : ℤ) := by
    have h4 : γ (γ⁻¹ r) = r := by simp
    rw [hd, map_zpow, hc', ← zpow_mul] at h4
    rw [h4, zpow_one]
  have hcd : c * d = 1 := IsMulTorsionFree.zpow_right_injective hr1 h3
  have hγw : γ w = (r ^ c) ^ a := by
    conv_lhs => rw [ha]
    rw [map_zpow, hc']
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hcd with rfl | rfl
  · rw [hγw, zpow_one, ← ha]
  · exfalso
    apply hw γ
    rw [hγw, zpow_neg_one, inv_zpow, ← ha]

public theorem exists_mulAut_inv (i : β) : ∃ σ : MulAut (FreeGroup β), σ (of i) = (of i)⁻¹ := by
  classical
  let f : FreeGroup β →* FreeGroup β := lift fun k => if k = i then (of i)⁻¹ else of k
  have hf : f.comp f = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    by_cases hk : k = i
    · simp [f, hk]
    · simp [f, hk]
  refine ⟨{ toFun := f, invFun := f, left_inv := fun x => DFunLike.congr_fun hf x,
            right_inv := fun x => DFunLike.congr_fun hf x, map_mul' := _root_.map_mul f }, ?_⟩
  change f (of i) = _
  simp [f]

/-- **Elements which no automorphism inverts and free generators.** Let $w$ be an element of a free
group $F$ which no automorphism of $F$ sends to $w^{-1}$. If $\gamma$ is an automorphism of $F$,
then $\gamma(w)$ commutes with none of the free generators of $F$. -/
public theorem not_commute_of_chiral (hw : ∀ h : MulAut (FreeGroup β), h w ≠ w⁻¹)
    (γ : MulAut (FreeGroup β)) (i : β) : ¬ Commute (γ w) (of i) := by
  intro hc
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (commute_of_iff.1 hc.symm)
  obtain ⟨σ, h1⟩ := exists_mulAut_inv i
  have hσ : σ (γ w) = (γ w)⁻¹ := by rw [← hm, map_zpow, h1, inv_zpow]
  apply hw (γ⁻¹ * σ * γ)
  rw [MulAut.mul_apply, MulAut.mul_apply, hσ, _root_.map_inv]
  simp

end Orbit

end FreeGroup
