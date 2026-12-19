/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Equiv.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Absorbing direct summands of torsion-free abelian groups

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 17.21 (G. M.
Bergman). UnsolvedMath record UM-00701323 (`KOU-17.21`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Torsion-free: `n • a = 0` with `n ≠ 0` forces `a = 0`. Direct sums are products `A × B × C`, groups
are taken in `Type`; one target per part.

Take `G` to be the group of bounded sequences in the real subring `ℤ[√2]`. Splitting off the first
coordinate gives `G ≃+ G × ℤ × ℤ`. To rule out `G ≃+ G × ℤ`, we show each additive endomorphism
commutes with multiplication by `√2` on sequences vanishing on a sufficiently long initial segment.
Two diagonal arguments give boundedness on a ball in such a tail. Multiplication by `√2 - 1` then
contracts the input but amplifies any failure of commutation. An isomorphism splitting off one `ℤ`
would induce an integer endomorphism squaring to twice the identity in odd rank, which is impossible
by taking determinants.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TorsionFreeAbelianDirectSumCancellationKourovka17Problem21Wanted

/-- **Torsion-free abelian group.** An abelian group $A$, written additively, is torsion-free when
for every natural number $n \ne 0$ and every $a \in A$, $n a = 0$ implies $a = 0$. -/
def IsTorsionFreeAddGroup (A : Type*) [AddCommGroup A] : Prop :=
  ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0

/-- **Bergman's absorption question (Kourovka 17.21(a)).** The statement that for all torsion-free
abelian groups $A$, $B$, $C$, if $A \cong A \oplus B \oplus C$ then $A \cong A \oplus B$. -/
def torsionFreeAbsorbsDirectSummand : Prop :=
  ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C],
    IsTorsionFreeAddGroup A → IsTorsionFreeAddGroup B → IsTorsionFreeAddGroup C →
      Nonempty (A ≃+ A × B × C) → Nonempty (A ≃+ A × B)

/-- **Bergman's absorption question for isomorphic summands (Kourovka 17.21(b)).** The statement
that for all torsion-free abelian groups $A$, $B$, $C$ with $B \cong C$, if
$A \cong A \oplus B \oplus C$ then $A \cong A \oplus B$. -/
def torsionFreeAbsorbsDirectSummandOfIso : Prop :=
  ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C],
    IsTorsionFreeAddGroup A → IsTorsionFreeAddGroup B → IsTorsionFreeAddGroup C →
      Nonempty (B ≃+ C) → Nonempty (A ≃+ A × B × C) → Nonempty (A ≃+ A × B)

noncomputable section

private abbrev L := ℤ × ℤ

private def realValue : L →+ ℝ where
  toFun x := x.1 + Real.sqrt 2 * x.2
  map_zero' := by simp
  map_add' x y := by simp [mul_add]; ring

private def boundedSeq : AddSubgroup (ℕ → L) where
  carrier := {x | ∃ C : ℝ, ∀ i, |realValue (x i)| ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨C, hx⟩ ⟨D, hy⟩
    exact ⟨C + D, fun i ↦ (map_add realValue _ _ ▸ abs_add_le _ _).trans (add_le_add (hx i) (hy i))⟩
  neg_mem' := by
    rintro x ⟨C, hx⟩
    exact ⟨C, fun i ↦ by simpa using hx i⟩

private abbrev G := ↥boundedSeq

private def tail (x : G) : G := ⟨fun i ↦ x.val (i + 1), by
  obtain ⟨C, h⟩ := x.property
  exact ⟨C, fun i ↦ h (i + 1)⟩⟩

private def prepend (a : L) (x : G) : G := ⟨Nat.rec a (fun i _ ↦ x.val i), by
  obtain ⟨C, h⟩ := x.property
  refine ⟨max |realValue a| C, ?_⟩
  rintro (_ | i)
  · exact le_max_left _ _
  · exact (h i).trans (le_max_right _ _)⟩

private def splitHead : G ≃+ G × ℤ × ℤ where
  toFun x := (tail x, x.val 0)
  invFun p := prepend p.2 p.1
  left_inv x := Subtype.ext (funext fun i ↦ by cases i <;> rfl)
  right_inv p := by rfl
  map_add' _ _ := rfl

private theorem intTF : IsTorsionFreeAddGroup ℤ := by
  intro n a hn ha
  simpa [nsmul_eq_mul, hn] using ha

private theorem seqTF : IsTorsionFreeAddGroup G := by
  intro n a hn ha
  apply Subtype.ext
  funext i
  exact Prod.ext (intTF n _ hn (congrArg (fun x : G ↦ (x.val i).1) ha))
    (intTF n _ hn (congrArg (fun x : G ↦ (x.val i).2) ha))

private theorem refuteOfNoSingle (h : ¬ Nonempty (G ≃+ G × ℤ)) :
    ¬ torsionFreeAbsorbsDirectSummandOfIso := fun hyp ↦
  h (hyp G ℤ ℤ seqTF intTF intTF ⟨AddEquiv.refl ℤ⟩ ⟨splitHead⟩)

private theorem refuteGeneral (h : ¬ torsionFreeAbsorbsDirectSummandOfIso) :
    ¬ torsionFreeAbsorbsDirectSummand := fun hyp ↦
  h fun A B C _ _ _ hA hB hC _ ↦ hyp A B C hA hB hC

private def Small (n : ℕ) (ε : ℝ) (x : G) : Prop :=
  (∀ i < n, x.val i = 0) ∧ ∀ i, |realValue (x.val i)| ≤ ε

private def Agree (k : ℕ) (x y : ℕ → L) : Prop := ∀ i,
  (x i).1 ≡ (y i).1 [ZMOD (2 ^ k)] ∧ (x i).2 ≡ (y i).2 [ZMOD (2 ^ k)]

private theorem agreeHom (h : G →+ ℤ) (k : ℕ) (x y : G) (he : Agree k x.val y.val) :
    h x ≡ h y [ZMOD (2 ^ k)] := by
  choose a ha using fun i ↦ (he i).1.dvd
  choose b hb using fun i ↦ (he i).2.dvd
  let q : ℕ → L := fun i ↦ (a i, b i)
  have eqn (i : ℕ) : y.val i - x.val i = (2 ^ k : ℤ) • q i := Prod.ext (ha i) (hb i)
  obtain ⟨C, hC⟩ := (y - x).property
  have hq : q ∈ boundedSeq := by
    refine ⟨C / (2 : ℝ) ^ k, fun i ↦ (le_div_iff₀ (by positivity)).2 ?_⟩
    have hv := hC i
    change |realValue (y.val i - x.val i)| ≤ C at hv
    rw [eqn i, map_zsmul, zsmul_eq_mul, abs_mul] at hv
    simpa [abs_of_nonneg, mul_comm] using hv
  have hdiff : y - x = (2 ^ k : ℤ) • (⟨q, hq⟩ : G) := Subtype.ext (funext eqn)
  exact Int.modEq_of_dvd ⟨h ⟨q, hq⟩, by simpa using congrArg h hdiff⟩

private theorem sepTwo (a b : ℤ) (hne : a ≠ b) : ∃ k : ℕ, ¬ a ≡ b [ZMOD (2 ^ k)] := by
  let n := (b - a).natAbs
  refine ⟨n, fun he ↦ ?_⟩
  have hle := Int.natAbs_le_of_dvd_ne_zero he.dvd (sub_ne_zero.mpr hne.symm)
  exact Nat.not_le_of_lt Nat.lt_two_pow_self (by simpa [n, Int.natAbs_pow] using hle)

-- An integer-valued functional vanishes on a small ball of some tail. If it did not,
-- build one bounded sequence whose image omits the nth integer modulo a power of two.
private theorem smallKernel (h : G →+ ℤ) : ∃ n ε, 0 < ε ∧ ∀ x, Small n ε x → h x = 0 := by
  classical
  by_contra! bad
  let e := Equiv.intEquivNat.symm
  let t (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have step (n : ℕ) (s : G × ℕ) : ∃ v : G × ℕ, s.2 ≤ v.2 ∧ Agree s.2 s.1.val v.1.val ∧
      (∀ i < n, v.1.val i = s.1.val i) ∧
      (∀ i, |realValue (v.1.val i)| ≤ |realValue (s.1.val i)| + (t n - t (n + 1))) ∧
      ¬ h v.1 ≡ e n [ZMOD (2 ^ v.2)] := by
    let p : ℤ := 2 ^ s.2
    have hp : (0 : ℝ) < p := by dsimp [p]; positivity
    have ht : 0 < t n - t (n + 1) := by
      dsimp [t]; rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]
    obtain ⟨x, hx, hx'⟩ := bad n ((t n - t (n + 1)) / p) (div_pos ht hp)
    let c : ℤ := if h s.1 = e n then p else 0
    let y := s.1 + c • x
    have hy : h y ≠ e n := by
      by_cases hs : h s.1 = e n
      · simpa [y, c, hs, p, zsmul_eq_mul] using hx'
      · simp [y, c, hs]
    obtain ⟨k, hk⟩ := sepTwo _ _ hy
    refine ⟨(y, max s.2 k), le_max_left _ _, ?_, ?_, ?_, fun he ↦
      hk (he.of_dvd (pow_dvd_pow _ (le_max_right _ _)))⟩
    · intro i
      constructor <;> apply Int.modEq_of_dvd
      · change p ∣ (s.1.val i).1 + c * (x.val i).1 - (s.1.val i).1
        by_cases hs : h s.1 = e n <;> simp [c, hs]
      · change p ∣ (s.1.val i).2 + c * (x.val i).2 - (s.1.val i).2
        by_cases hs : h s.1 = e n <;> simp [c, hs]
    · intro i hi
      change s.1.val i + c • x.val i = s.1.val i
      simp [hx.1 i hi]
    · intro i
      change |realValue (s.1.val i + c • x.val i)| ≤ _
      rw [map_add]
      apply (abs_add_le _ _).trans
      apply add_le_add le_rfl
      rw [map_zsmul, zsmul_eq_mul, abs_mul]
      by_cases hs : h s.1 = e n
      · simpa [c, hs, abs_of_pos hp, mul_comm] using (le_div_iff₀ hp).1 (hx.2 i)
      · simp [c, hs, ht.le]
  choose next inc congr stable bound avoid using step
  let S : ℕ → G × ℕ := Nat.rec (0, 0) next
  have mono : Monotone fun n ↦ (S n).2 := monotone_nat_of_le_succ fun n ↦ inc n (S n)
  have hc (i j : ℕ) (hij : i ≤ j) : Agree (S i).2 (S i).1.val (S j).1.val := by
    induction j, hij using Nat.le_induction with
    | base => intro l; exact ⟨.rfl, .rfl⟩
    | succ j hij ih =>
      intro l
      have hd := pow_dvd_pow (2 : ℤ) (mono hij)
      exact ⟨(ih l).1.trans (((congr j (S j) l).1).of_dvd hd),
        (ih l).2.trans (((congr j (S j) l).2).of_dvd hd)⟩
  have hb (n i : ℕ) : |realValue ((S n).1.val i)| ≤ 1 - t n := by
    induction n with
    | zero => simp [S, t]
    | succ n ih => exact (bound n (S n) i).trans (by linarith)
  let g (i : ℕ) := (S (i + 1)).1.val i
  have hs (i j : ℕ) (hj : i + 1 ≤ j) : (S j).1.val i = g i := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (stable j (S j) i hj).trans ih
  have hg : g ∈ boundedSeq := ⟨1, fun i ↦ (hb (i + 1) i).trans (sub_le_self _ (by
    dsimp [t]; positivity))⟩
  let z : G := ⟨g, hg⟩
  obtain ⟨n, hn⟩ := e.surjective (h z)
  apply avoid n (S n)
  rw [hn]
  apply agreeHom h
  intro i
  have hi := hc (n + 1) _ (le_max_left (n + 1) (i + 1)) i
  rw [hs i _ (le_max_right (n + 1) (i + 1))] at hi
  exact hi

private def coord₁ (i : ℕ) : G →+ ℤ where
  toFun x := (x.val i).1
  map_zero' := rfl
  map_add' _ _ := rfl

private def coord₂ (i : ℕ) : G →+ ℤ where
  toFun x := (x.val i).2
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem smallCoord (f : G →+ G) (i : ℕ) :
    ∃ n ε, 0 < ε ∧ ∀ x, Small n ε x → (f x).val i = 0 := by
  obtain ⟨n, ε, hε, h⟩ := smallKernel ((coord₁ i).comp f)
  obtain ⟨m, δ, hδ, k⟩ := smallKernel ((coord₂ i).comp f)
  exact ⟨max n m, min ε δ, lt_min hε hδ, fun x hx ↦ Prod.ext
    (h x ⟨fun j hj ↦ hx.1 _ (hj.trans_le (le_max_left _ _)),
      fun j ↦ (hx.2 j).trans (min_le_left _ _)⟩)
    (k x ⟨fun j hj ↦ hx.1 _ (hj.trans_le (le_max_right _ _)),
      fun j ↦ (hx.2 j).trans (min_le_right _ _)⟩)⟩

private structure BallState where
  x : G
  d : ℕ
  r : ℝ
  pos : 0 < r

-- A nested-balls argument upgrades continuity of the individual integer coordinates
-- to a single bound for all output coordinates on one ball in a tail.
private theorem boundedOnBall (f : G →+ G) :
    ∃ n ε C, 0 < ε ∧ ∀ x, Small n ε x → ∀ i, |realValue ((f x).val i)| ≤ C := by
  classical
  by_contra! bad
  have step (n : ℕ) (s : BallState) : ∃ v : BallState,
      s.d + 1 ≤ v.d ∧ Small s.d (s.r - v.r) (v.x - s.x) ∧
      ∀ z, Small v.d v.r z → ∃ i, (n : ℝ) < |realValue ((f (v.x + z)).val i)| := by
    obtain ⟨C, hC⟩ := (f s.x).property
    obtain ⟨a, ha, i, hi⟩ := bad s.d (s.r / 2) (n + C) (half_pos s.pos)
    obtain ⟨d, ε, hε, he⟩ := smallCoord f i
    refine ⟨⟨s.x + a, max (s.d + 1) d, min (s.r / 2) ε, lt_min (half_pos s.pos) hε⟩,
      le_max_left _ _, ?_, ?_⟩
    · simp only [add_sub_cancel_left]
      exact ⟨ha.1, fun j ↦ (ha.2 j).trans (by linarith [min_le_left (s.r / 2) ε])⟩
    · intro z hz
      have hz' := he z ⟨fun j hj ↦ hz.1 _ (hj.trans_le (le_max_right _ _)),
        fun j ↦ (hz.2 j).trans (min_le_right _ _)⟩
      refine ⟨i, ?_⟩
      change (n : ℝ) < |realValue ((f ((s.x + a) + z)).val i)|
      simp only [map_add, AddSubgroup.coe_add, Pi.add_apply, hz', add_zero]
      have hh := abs_sub_le (realValue ((f s.x).val i) + realValue ((f a).val i)) 0
        (realValue ((f s.x).val i))
      simp only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] at hh
      linarith [hC i]
  choose next grow small force using step
  let S : ℕ → BallState := Nat.rec ⟨0, 0, 1, zero_lt_one⟩ next
  have incr : StrictMono fun n ↦ (S n).d := strictMono_nat_of_lt_succ fun n ↦ grow n (S n)
  have near (a b : ℕ) (hab : a ≤ b) : Small (S a).d ((S a).r - (S b).r) ((S b).x - (S a).x) := by
    induction b, hab using Nat.le_induction with
    | base => simp [Small]
    | succ b hab ih =>
      obtain ⟨hs, hn⟩ := small b (S b)
      constructor
      · intro i hi
        have h₁ := ih.1 i hi
        have h₂ := hs i (hi.trans_le (incr.monotone hab))
        change (S (b + 1)).x.val i - (S a).x.val i = 0
        exact sub_eq_zero.mpr ((sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₁))
      · intro i
        have h₁ := ih.2 i
        have h₂ := hn i
        change |realValue ((S (b + 1)).x.val i - (S b).x.val i)| ≤ _ at h₂
        change |realValue ((S b).x.val i - (S a).x.val i)| ≤ _ at h₁
        change |realValue ((S (b + 1)).x.val i - (S a).x.val i)| ≤ _
        rw [map_sub] at h₁ h₂ ⊢
        exact (abs_sub_le _ (realValue ((S b).x.val i)) _).trans (by linarith)
  let g (i : ℕ) := (S (i + 1)).x.val i
  have stable (i j : ℕ) (hj : i + 1 ≤ j) : (S j).x.val i = g i :=
    sub_eq_zero.mp ((near _ _ hj).1 i (lt_of_lt_of_le (Nat.lt_succ_self i) (incr.id_le _)))
  have hg : g ∈ boundedSeq := by
    refine ⟨1, fun i ↦ ?_⟩
    have hi := (near 0 (i + 1) (Nat.zero_le _)).2 i
    change |realValue (g i - 0)| ≤ 1 - (S (i + 1)).r at hi
    simpa using hi.trans (sub_le_self _ (S (i + 1)).pos.le)
  let y : G := ⟨g, hg⟩
  have lim (n : ℕ) : Small (S n).d (S n).r (y - (S n).x) := by
    constructor
    · intro i hi
      let j := max n (i + 1)
      have h := (near n j (le_max_left _ _)).1 i hi
      change (S j).x.val i - (S n).x.val i = 0 at h
      rwa [stable i j (le_max_right _ _)] at h
    · intro i
      let j := max n (i + 1)
      have h := (near n j (le_max_left _ _)).2 i
      change |realValue ((S j).x.val i - (S n).x.val i)| ≤ _ at h
      rw [stable i j (le_max_right _ _)] at h
      exact h.trans (sub_le_self _ (S j).pos.le)
  obtain ⟨C, hC⟩ := (f y).property
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨i, hi⟩ := force n (S n) (y - (S (n + 1)).x) (lim (n + 1))
  change (n : ℝ) < |realValue ((f ((S (n + 1)).x + (y - (S (n + 1)).x))).val i)| at hi
  simp only [add_sub_cancel] at hi
  linarith [hC i]

private def rootMap : L →+ L where
  toFun x := (2 * x.2, x.1)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

private theorem valRoot (a : L) : realValue (rootMap a) = Real.sqrt 2 * realValue a := by
  change (↑(2 * a.2) : ℝ) + Real.sqrt 2 * ↑a.1 = _ * (↑a.1 + Real.sqrt 2 * ↑a.2)
  push_cast
  linear_combination -(a.2 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private def J : G →+ G where
  toFun x := ⟨fun i ↦ rootMap (x.val i), by
    obtain ⟨C, h⟩ := x.property
    exact ⟨Real.sqrt 2 * C, fun i ↦ by
      rw [valRoot, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h i) (Real.sqrt_nonneg _)⟩⟩
  map_zero' := Subtype.ext (funext fun _ ↦ rootMap.map_zero)
  map_add' x y := Subtype.ext (funext fun i ↦ rootMap.map_add (x.val i) (y.val i))

private theorem J_square (x : G) : J (J x) = (2 : ℤ) • x := by
  apply Subtype.ext
  funext i
  exact Prod.ext (by change 2 * (x.val i).1 = (2 : ℤ) • (x.val i).1; simp)
    (by change 2 * (x.val i).2 = (2 : ℤ) • (x.val i).2; simp)

private theorem realValue_inj : Function.Injective realValue := by
  apply (injective_iff_map_eq_zero realValue).2
  rintro ⟨a, b⟩ h
  change (a : ℝ) + Real.sqrt 2 * b = 0 at h
  by_cases hb : b = 0
  · subst b
    simp_all
  · exfalso
    apply irrational_sqrt_two.ne_rat ((-a : ℚ) / b)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hb)).2
    linarith

private def observation (i : ℕ) : G →+ ℝ where
  toFun x := realValue (x.val i)
  map_zero' := realValue.map_zero
  map_add' _ _ := realValue.map_add _ _

private theorem obsJ (i : ℕ) (x : G) : observation i (J x) = Real.sqrt 2 * observation i x :=
  valRoot _

private def U : G →+ G := J - AddMonoidHom.id G

private theorem obsU (i : ℕ) (x : G) :
    observation i (U x) = (Real.sqrt 2 - 1) * observation i x := by
  change observation i (J x - x) = _
  rw [map_sub, obsJ]; ring

private def ZeroBefore (n : ℕ) (x : G) : Prop := ∀ i < n, x.val i = 0

private theorem beforeJ {n : ℕ} {x : G} (h : ZeroBefore n x) : ZeroBefore n (J x) :=
  fun i hi ↦ show rootMap (x.val i) = 0 by rw [h i hi, map_zero]

-- Multiplication by √2−1 contracts the real embedding but expands its conjugate.
-- Boundedness on a ball rules out a conjugate term in any coordinate on that tail.
private theorem commuteOnTail (f : G →+ G) :
    ∃ n, ∀ x, ZeroBefore n x → f (J x) = J (f x) := by
  obtain ⟨n, ε, C, hε, hb⟩ := boundedOnBall f
  refine ⟨n, fun x hx ↦ Subtype.ext (funext fun i ↦ realValue_inj ?_)⟩
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : 1 < s := by nlinarith
  have hs₂ : s < 2 := by nlinarith
  let l := (observation i).comp f
  let D (y : G) := l (J y) - s * l y
  suffices he : D x = 0 by
    change l (J x) = observation i (J (f x))
    rw [obsJ]; exact sub_eq_zero.mp he
  by_contra hD
  let v : ℕ → G := Nat.rec x (fun _ y ↦ U y)
  have bz (k : ℕ) : ZeroBefore n (v k) := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      intro j hj
      change (J (v k)).val j - (v k).val j = 0
      rw [beforeJ ih j hj, ih j hj, sub_zero]
  have hv (k j : ℕ) : observation j (v k) = (s - 1) ^ k * observation j x := by
    induction k with
    | zero => simp [v]
    | succ k ih => change observation j (U (v k)) = _; rw [obsU, ih, pow_succ]; dsimp [s]; ring
  have hd (y : G) : D (U y) = -(1 + s) * D y := by
    change l (J (J y - y)) - s * l (J y - y) = -(1 + s) * (l (J y) - s * l y)
    rw [map_sub J, J_square, map_sub, map_zsmul, zsmul_eq_mul, map_sub]
    push_cast
    linear_combination -(l y) * hs
  have hdv (k : ℕ) : |D (v k)| = (1 + s) ^ k * |D x| := by
    induction k with
    | zero => simp [v]
    | succ k ih =>
      change |D (U (v k))| = _
      rw [hd, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 + s), ih, pow_succ]; ring
  obtain ⟨K, hK⟩ := x.property
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ s - 1)
    (by linarith : s - 1 < 1)
  have ev (k : ℕ) (j : ℕ) : |observation j (v k)| ≤ (s - 1) ^ k * K := by
    rw [hv, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_left (hK j) (pow_nonneg (by linarith) _)
  have near₁ : ∀ᶠ k in Filter.atTop, (s - 1) ^ k * K < ε :=
    (dec.mul_const K).eventually_lt_const (by simpa using hε)
  have near₂ : ∀ᶠ k in Filter.atTop, s * ((s - 1) ^ k * K) < ε :=
    ((dec.mul_const K).const_mul s).eventually_lt_const (by simpa using hε)
  have far := ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + s)).atTop_mul_const
    (abs_pos.mpr hD)).eventually_gt_atTop (C + s * C)
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := (near₁.and (near₂.and far)).exists
  have h₁ := hb (v k) ⟨bz k, fun j ↦ (ev k j).trans hk₁.le⟩ i
  have h₂ := hb (J (v k)) ⟨beforeJ (bz k), fun j ↦ by
    change |observation j (J (v k))| ≤ _
    rw [obsJ, abs_mul, abs_of_nonneg hs₀]
    exact (mul_le_mul_of_nonneg_left (ev k j) hs₀).trans hk₂.le⟩ i
  change |l (v k)| ≤ C at h₁
  change |l (J (v k))| ≤ C at h₂
  rw [← hdv] at hk₃
  have hh := abs_sub_le (l (J (v k))) 0 (s * l (v k))
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hs₀] at hh
  exact hk₃.not_ge (hh.trans (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hs₀)))

private abbrev HeadSpace (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ) × ℤ

private def headProjection (n : ℕ) : G × ℤ →+ HeadSpace n where
  toFun p := (fun i ↦ (p.1.val i.val).1, fun i ↦ (p.1.val i.val).2, p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem headProjection_surj (n : ℕ) : Function.Surjective (headProjection n) := by
  classical
  rintro ⟨a, b, z⟩
  let coeff (i : Fin n) : L := (a i, b i)
  let seq (i : ℕ) := if h : i < n then coeff ⟨i, h⟩ else 0
  have hs : seq ∈ boundedSeq := by
    refine ⟨∑ i, |realValue (coeff i)|, fun i ↦ ?_⟩
    by_cases hi : i < n
    · simp only [seq, dite_eq_left hi]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (realValue (coeff j))) (Finset.mem_univ _)
    · simp only [seq, dite_eq_right hi, map_zero, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨(⟨seq, hs⟩, z), ?_⟩
  exact Prod.ext (funext fun i ↦ by simp [headProjection, seq, coeff])
    (Prod.ext (funext fun i ↦ by simp [headProjection, seq, coeff]) rfl)

-- Descend multiplication by √2 along a surjection whose kernel it preserves.
private theorem descendRoot {V : Type} [AddCommGroup V] (p : G →+ V) (hp : Function.Surjective p)
    (hk : ∀ x, p x = 0 → p (J x) = 0) : ∃ j : V →+ V, ∀ v, j (j v) = (2 : ℤ) • v := by
  classical
  choose sec hsec using fun v ↦ hp v
  have respects {x y : G} (h : p x = p y) : p (J x) = p (J y) := by
    have hz := hk (x - y) (by simp [h])
    simpa [sub_eq_zero] using hz
  let g (v : V) := p (J (sec v))
  have hg (x : G) : g (p x) = p (J x) := respects (hsec _)
  let j : V →+ V := {
    toFun := g
    map_zero' := by simpa using hg 0
    map_add' := by
      intro a b
      obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      rw [← map_add, hg, hg, hg, map_add, map_add] }
  refine ⟨j, fun v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hp v
  calc
    g (g (p x)) = g (p (J x)) := congrArg g (hg x)
    _ = p (J (J x)) := hg (J x)
    _ = (2 : ℤ) • p x := by rw [J_square, map_zsmul]

private theorem noOddRoot (n : ℕ) (j : HeadSpace n →+ HeadSpace n)
    (hj : ∀ v, j (j v) = (2 : ℤ) • v) : False := by
  let T := j.toIntLinearMap
  have hT : T * T = (2 : ℤ) • (1 : Module.End ℤ (HeadSpace n)) :=
    LinearMap.ext hj
  have hd : Module.finrank ℤ (HeadSpace n) = 2 * n + 1 := by
    simp [HeadSpace, Module.finrank_prod, two_mul, add_assoc]
  have detEq := congrArg (fun m : Module.End ℤ (HeadSpace n) ↦ LinearMap.det m) hT
  have hsq : (LinearMap.det T) ^ 2 = (2 : ℤ) ^ (2 * n + 1) := by
    simpa only [pow_two, map_mul, LinearMap.det_smul, hd, map_one, mul_one] using detEq
  have hnat : (LinearMap.det T).natAbs ^ 2 = 2 ^ (2 * n + 1) := by
    simpa [Int.natAbs_pow] using congrArg Int.natAbs hsq
  have he := congrArg (fun m : ℕ ↦ m.factorization 2) hnat
  simp [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization, smul_eq_mul] at he
  omega

private theorem noSingle : ¬ Nonempty (G ≃+ G × ℤ) := by
  rintro ⟨e⟩
  let f : G →+ G := e.symm.toAddMonoidHom.comp (AddMonoidHom.inl G ℤ)
  obtain ⟨n, commute⟩ := commuteOnTail f
  let p := (headProjection n).comp e.toAddMonoidHom
  have hp (x : G) (z : ℤ) : p (e.symm (x, z)) = headProjection n (x, z) := by simp [p]
  have stable (y : G) (hy : p y = 0) : p (J y) = 0 := by
    obtain ⟨⟨x, z⟩, rfl⟩ := e.symm.surjective y
    rw [hp] at hy
    have hz : z = 0 := congrArg (fun v : HeadSpace n ↦ v.2.2) hy
    subst z
    have hx : ZeroBefore n x := by
      intro k hk
      exact Prod.ext (congrArg (fun v : HeadSpace n ↦ v.1 ⟨k, hk⟩) hy)
        (congrArg (fun v : HeadSpace n ↦ v.2.1 ⟨k, hk⟩) hy)
    change p (J (f x)) = 0
    rw [← commute x hx]
    change p (e.symm (J x, 0)) = 0
    rw [hp]
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst (beforeJ hx i.val i.isLt))
      (Prod.ext (funext fun i ↦ congrArg Prod.snd (beforeJ hx i.val i.isLt)) rfl)
  obtain ⟨j, hj⟩ := descendRoot p ((headProjection_surj n).comp e.surjective) stable
  exact noOddRoot n j hj

/--
**Failure of direct-summand absorption with isomorphic summands.** There exist torsion-free abelian
groups $A$, $B$, $C$ with $B \cong C$ and $A \cong A \oplus B \oplus C$ but
$A \not\cong A \oplus B$; thus the answer to Kourovka Problem 17.21(b) is negative.

The Kourovka Archive answers 17.21(b) negatively as well ("even in case b)", Corner 1964; Bergman,
letter of 2011).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 17.21 (G. M. Bergman); resolution: A. L. S. Corner, in Proc. Colloq. Abelian Groups (Tihany,
1963), Budapest, 1964, 43-48; G. M. Bergman, letter of 20 February 2011, as recorded in the Kourovka
Archive, Kourovka Archive, Problem 17.21 (No, not necessarily, even in case b); see Corner (1964);
Bergman also has an example with B and C of rank 1).
-/
public theorem torsionFreeAbsorbsDirectSummandOfIso_refuted :
    ¬ torsionFreeAbsorbsDirectSummandOfIso := refuteOfNoSingle noSingle

/--
**Failure of direct-summand absorption for torsion-free abelian groups.** There exist torsion-free
abelian groups $A$, $B$, $C$ with $A \cong A \oplus B \oplus C$ but $A \not\cong A \oplus B$; thus
the answer to Kourovka Problem 17.21(a) is negative.

The Kourovka Archive answers 17.21 "No, not necessarily, even in case b)", citing Corner (1964)
and Bergman (letter of 2011, an example with $B$ and $C$ of rank 1).

Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 17.21 (G. M. Bergman); resolution: A.
L. S. Corner, in Proc. Colloq. Abelian Groups (Tihany, 1963), Budapest, 1964, 43-48; G. M. Bergman,
letter of 20 February 2011, as recorded in the Kourovka Archive, Kourovka Archive, Problem 17.21
(No, not necessarily, even in case b); see Corner (1964); Bergman also has an example with B and C
of rank 1).
-/
public theorem torsionFreeAbsorbsDirectSummand_refuted : ¬ torsionFreeAbsorbsDirectSummand :=
  refuteGeneral torsionFreeAbsorbsDirectSummandOfIso_refuted

end

end MathlibExt.GroupTheory.TorsionFreeAbelianDirectSumCancellationKourovka17Problem21Wanted
