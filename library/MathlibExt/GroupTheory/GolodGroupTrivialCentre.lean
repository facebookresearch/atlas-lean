/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Unitization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Choose

/-!
# A Golod group with trivial centre

Over the two-element field impose one relation of order at least `i + 2` for every
`i : ℕ`, killing a power of the `i`th element of the augmentation ideal. We prove the
needed growth bound directly by splitting off the last letter of each monomial. Then
pass to a quotient maximal subject to retaining words of all lengths. No nonzero central
nilpotent survives in this quotient: its principal ideal would be nilpotent too.

The statement is adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record UM-00700793, `KOU-11.101`), CC BY 4.0 (not read; unverified). The unitization
model carries over the attribution to the OpenConjectures entry for Kourovka 9.76
(not read; unverified). The proof is derived here.
-/

noncomputable section

namespace MathlibExt.GroupTheory.Golod

open Module
open scoped Pointwise

private abbrev K := ZMod 2
private abbrev V := Fin 3
private abbrev F := FreeAlgebra K V
private abbrev X : V → F := FreeAlgebra.ι K
private abbrev ε : F →ₐ[K] K := FreeAlgebra.algebraMapInv
private abbrev I : Ideal F := RingHom.ker ε

private lemma eps_X (i : V) : ε (X i) = 0 := FreeAlgebra.lift_ι_apply (fun _ => 0) i

/- The upper-right entry of this triangular representation strips a final `X i`. -/
private def act (i : V) : F →ₐ[K] Module.End K (F × K) :=
  FreeAlgebra.lift K fun j =>
    ((LinearMap.mulLeft K (X j)).coprod (LinearMap.toSpanSingleton K F
      (if j = i then 1 else 0))).prod 0

private def D (i : V) : F →ₗ[K] F :=
  (LinearMap.fst K F K) ∘ₗ (LinearMap.applyₗ (R := K) (0, 1)) ∘ₗ (act i).toLinearMap

private lemma act_X (i j : V) (b : F) (c : K) :
    act i (X j) (b, c) = (X j * b + c • (if j = i then 1 else 0 : F), 0) := by
  unfold act X
  rw [FreeAlgebra.lift_ι_apply]
  rfl

private lemma D_X (i j : V) : D i (X j) = if j = i then 1 else 0 := by
  change (act i (X j) (0, 1)).1 = _
  simp [act_X]

private lemma D_scalar (i : V) (r : K) : D i (algebraMap K F r) = 0 := by
  change (act i (algebraMap K F r) (0, 1)).1 = _
  simp [Algebra.algebraMap_eq_smul_one]

private lemma act_apply (i : V) (a b : F) (c : K) :
    act i a (b, c) = (a * b + c • D i a, ε a * c) := by
  induction a using FreeAlgebra.induction K V generalizing b c with
  | grade0 r =>
    rw [D_scalar, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]
    simp
  | grade1 j => simp [act_X, D_X, eps_X]
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha', add_mul, smul_add, Prod.mk_add_mk]
    rw [add_add_add_comm]
  | mul a a' ha ha' =>
    have h : D i (a * a') = a * D i a' + ε a' • D i a := by
      change (act i (a * a') (0, 1)).1 = _
      simp [ha, ha']
    simp only [map_mul, mul_apply_eq_comp, ha', ha, h, mul_add, smul_add, mul_smul_comm,
      mul_assoc, add_assoc, mul_smul, smul_comm (ε a') c]

private lemma D_mul (i : V) (a b : F) : D i (a * b) = a * D i b + ε b • D i a := by
  change (act i (a * b) (0, 1)).1 = _
  simp [act_apply]

private lemma expand (a : F) : (∑ i, D i a * X i) + algebraMap K F (ε a) = a := by
  induction a using FreeAlgebra.induction K V with
  | grade0 r => simp [D_scalar]
  | grade1 j => simp [D_X, eps_X, ite_mul]
  | add a b ha hb =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [add_add_add_comm, ha, hb]
  | mul a b ha hb =>
    simp only [D_mul, add_mul, smul_mul_assoc, mul_assoc, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.mul_sum, map_mul]
    rw [← Algebra.commutes (ε b), ← Algebra.smul_def, add_assoc,
      ← smul_add, ha, Algebra.smul_def, Algebra.commutes, ← mul_add, hb]

private lemma I_eq : I = Ideal.span (Set.range X) := by
  refine le_antisymm (fun a ha => ?_) (Ideal.span_le.mpr ?_)
  · have h := expand a
    rw [RingHom.mem_ker.mp ha, map_zero, add_zero] at h
    rw [← h]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (eps_X i)

private lemma I_pow (n : ℕ) : I ^ n = Ideal.span (Set.range X ^ n) := by
  induction n with
  | zero => simp [Submodule.pow_zero]
  | succ n ih =>
    let _ : (Ideal.span (Set.range X)).IsTwoSided := I_eq ▸ inferInstanceAs I.IsTwoSided
    rw [Ideal.IsTwoSided.pow_succ, ih, I_eq, Ideal.span_mul_span, pow_succ']

private lemma I_compact (n : ℕ) : IsCompactElement (I ^ n) := by
  rw [I_pow, ← Submodule.fg_iff_compact]
  apply Submodule.fg_span
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul (Set.finite_range _)

private lemma enumeration : ∃ f : ℕ → I, Function.Surjective f := by
  have : Countable F := Cardinal.mk_le_aleph0_iff.mp <|
    (FreeAlgebra.cardinalMk_le_max K V).trans <|
      sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl
  exact exists_surjective_nat I

variable (f : ℕ → I)

private def rel (j : ℕ) : F := (f j : F) ^ (j + 2)

private def J : Ideal F := Ideal.span {x | ∃ j b, x = rel f j * b}

private lemma rel_mem (j : ℕ) : rel f j ∈ J f :=
  Ideal.subset_span ⟨j, 1, (mul_one _).symm⟩

private instance instTwoSidedJ : (J f).IsTwoSided where
  mul_mem_of_left := by
    intro x b hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, a, rfl⟩ := h
      exact Ideal.subset_span ⟨j, a * b, mul_assoc _ _ _⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact (J f).smul_mem _ hx

private abbrev cut (n : ℕ) : Ideal F := J f ⊔ I ^ n
private abbrev Q (n : ℕ) := F ⧸ cut f n
private def q (n : ℕ) : F →ₗ[K] Q f n := (cut f n).mkQ.restrictScalars K

private lemma q_zero (n : ℕ) (a : F) : q f n a = 0 ↔ a ∈ cut f n :=
  Submodule.Quotient.mk_eq_zero (cut f n)

private lemma section_exists (n : ℕ) : ∃ g : Q f n →ₗ[K] F, q f n ∘ₗ g = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr
    (Submodule.mkQ_surjective (cut f n)))

private def rep (n : ℕ) := (section_exists f n).choose

private lemma q_rep (n : ℕ) (a : Q f n) : q f n (rep f n a) = a :=
  DFunLike.congr_fun (section_exists f n).choose_spec a

private def splitLast (n : ℕ) : F →ₗ[K] K × (V → Q f n) :=
  ε.toLinearMap.prod (LinearMap.pi fun i => q f n ∘ₗ D i)

private lemma split_surj (n : ℕ) : Function.Surjective (splitLast f n) := by
  rintro ⟨c, v⟩
  refine ⟨(∑ i, rep f n (v i) * X i) + algebraMap K F c, Prod.ext ?_ ?_⟩
  · change ε _ = c
    simp [eps_X]
  · funext j
    change q f n (D j _) = v j
    simp [D_scalar, D_mul, eps_X, D_X, mul_ite, q_rep]

private lemma split_kernel (n : ℕ) (x : F) (hx : splitLast f n x = 0) : q f (n + 1) x = 0 := by
  have hx₀ : ε x = 0 := congrArg Prod.fst hx
  have h := expand x
  rw [hx₀, map_zero, add_zero] at h
  rw [q_zero, ← h]
  refine sum_mem fun i _ => ?_
  have hi : q f n (D i x) = 0 := congrFun (congrArg Prod.snd hx) i
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp ((q_zero f n _).mp hi)
  rw [← he, add_mul]
  refine Submodule.add_mem_sup ((J f).mul_mem_right _ ha) ?_
  rw [Submodule.pow_succ]
  exact Ideal.mul_mem_mul hb (RingHom.mem_ker.mpr (eps_X i))

private instance instFiniteQ (n : ℕ) : Module.Finite K (Q f n) := by
  induction n with
  | zero =>
    have h : Subsingleton (Q f 0) := subsingleton_of_forall_eq 0 fun a => by
      rw [← q_rep f 0 a, q_zero]
      simp [cut, Submodule.pow_zero]
    exact Module.Finite.of_finite
  | succ n ih =>
    apply Module.Finite.of_injective (splitLast f n ∘ₗ rep f (n + 1))
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    exact (q_rep _ _ a).symm.trans (split_kernel f n _ ha)

/- The kernel of the presentation, seen after splitting. The power cutoff disappears;
for a relation only its left multiplier modulo `J + I^(n-1-j)` can matter. -/
private lemma split_pow (n : ℕ) {x : F} (hx : x ∈ I ^ (n + 1)) : splitLast f n x = 0 := by
  rw [Submodule.pow_succ] at hx
  refine Submodule.mul_induction_on hx ?_ (fun a b ha hb => by rw [map_add, ha, hb, zero_add])
  intro a ha b hb
  have hb' : ε b = 0 := RingHom.mem_ker.mp hb
  refine Prod.ext ?_ ?_
  · change ε (a * b) = 0
    rw [map_mul, hb', mul_zero]
  · funext i
    change q f n (D i (a * b)) = 0
    rw [D_mul, hb', zero_smul, add_zero, q_zero]
    exact Submodule.mem_sup_right ((I ^ n : Ideal F).mul_mem_right _ ha)

private lemma split_right (n : ℕ) {x : F} (hx : x ∈ J f) (b : F) :
    splitLast f n (x * b) = ε b • splitLast f n x := by
  refine Prod.ext ?_ ?_
  · change ε (x * b) = ε b * ε x
    rw [map_mul, mul_comm]
  · funext i
    change q f n (D i (x * b)) = ε b • q f n (D i x)
    have h : q f n (x * D i b) = 0 := (q_zero f n _).mpr
      (Submodule.mem_sup_left ((J f).mul_mem_right _ hx))
    rw [D_mul, map_add, h, zero_add, map_smul]

private lemma split_rel_zero (n j : ℕ) (a : F) (ha : a ∈ cut f (n - 1 - j)) :
    splitLast f n (a * rel f j) = 0 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_mul, map_add, split_right f n hx]
  have hr : rel f j ∈ I ^ (j + 2) := Ideal.pow_mem_pow (f j).property _
  have he : ε (rel f j) = 0 := RingHom.mem_ker.mp (Ideal.pow_le_self (by omega) hr)
  rw [← map_smul, he, zero_smul, map_zero, zero_add]
  apply split_pow
  apply Ideal.pow_le_pow_right (show n + 1 ≤ n - 1 - j + (j + 2) by omega)
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul hy hr

private abbrev Errors (n : ℕ) := (j : Fin n) → Q f (n - 1 - j.val)

private def corrections (n : ℕ) : Errors f n →ₗ[K] K × (V → Q f n) :=
  ∑ j : Fin n, splitLast f n ∘ₗ LinearMap.mulRight K (rel f j) ∘ₗ
    rep f (n - 1 - j.val) ∘ₗ LinearMap.proj j

private lemma correction_mem (n j : ℕ) (a : F) :
    splitLast f n (a * rel f j) ∈ LinearMap.range (corrections f n) := by
  by_cases hj : j < n
  · let i : Fin n := ⟨j, hj⟩
    let m := n - 1 - j
    refine ⟨Pi.single i (q f m a), ?_⟩
    rw [corrections, LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
        LinearMap.mulRight_apply]
      change splitLast f n (rep f m (q f m a) * rel f j) = _
      rw [← sub_eq_zero, ← map_sub, ← sub_mul]
      apply split_rel_zero
      rw [← q_zero, map_sub, q_rep, sub_self]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  · rw [split_rel_zero f n j a]
    · exact zero_mem _
    · simp [cut, show n - 1 - j = 0 by omega, Submodule.pow_zero]

private lemma split_rel (n : ℕ) {x : F} (hx : x ∈ J f) (a : F) :
    splitLast f n (a * x) ∈ LinearMap.range (corrections f n) := by
  induction hx using Submodule.span_induction generalizing a with
  | mem x h =>
    obtain ⟨j, b, rfl⟩ := h
    rw [← mul_assoc, split_right f n ((J f).mul_mem_left a (rel_mem f j))]
    exact Submodule.smul_mem _ _ (correction_mem f n j a)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add]; exact add_mem (hx a) (hy a)
  | smul b x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx _

private def cover (n : ℕ) : Q f (n + 1) × Errors f n →ₗ[K] K × (V → Q f n) :=
  (splitLast f n ∘ₗ rep f (n + 1)).coprod (corrections f n)

private lemma cover_surj (n : ℕ) : Function.Surjective (cover f n) := by
  intro v
  obtain ⟨a, rfl⟩ := split_surj f n v
  let b := q f (n + 1) a
  have h : a - rep f (n + 1) b ∈ cut f (n + 1) := by
    rw [← q_zero, map_sub, q_rep, sub_self]
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp h
  have hm := split_rel f n hx 1
  rw [one_mul] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨(b, c), ?_⟩
  change splitLast f n (rep f (n + 1) b) + corrections f n c = _
  rw [hc, ← add_zero (splitLast f n x), ← split_pow f n hy, ← map_add, he, map_sub,
    add_sub_cancel]

/- Write `d n = dim K (F / (J + I^n))`. Splitting gives the constant term and three
last-letter components modulo `J + I^n`. The representatives in degree `n + 1`, together
with at most `d (n - 1 - j)` corrections per relation `j < n`, cover all four components.
The resulting inequality forces strict growth, so the quotients cannot stabilize. -/
private abbrev dimQ (n : ℕ) := finrank K (Q f n)

private lemma growth (n : ℕ) :
    1 + 3 * dimQ f n ≤ dimQ f (n + 1) + ∑ j ∈ Finset.range n, dimQ f j := by
  have h := LinearMap.finrank_le_finrank_of_surjective (cover_surj f n)
  rw [finrank_prod, finrank_prod, finrank_pi_fintype, finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun j => dimQ f (n - 1 - j)), Finset.sum_range_reflect] at h
  simpa [dimQ, V] using h

private lemma growth_aux (n : ℕ) : (∑ j ∈ Finset.range n, dimQ f j) ≤ dimQ f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; have := growth f n; omega

private lemma survives (n : ℕ) : ¬ I ^ n ≤ J f := by
  intro h
  have step : dimQ f n < dimQ f (n + 1) := by
    have := growth f n
    have := growth_aux f n
    omega
  have eq : cut f n = cut f (n + 1) := by
    rw [cut, cut, sup_eq_left.mpr h, sup_eq_left.mpr ((Ideal.pow_le_pow_right
      (Nat.le_succ n)).trans h)]
  exact step.ne (congrArg (fun L : Ideal F => finrank K (F ⧸ L)) eq)

/- Taking a maximal quotient in which no power of the augmentation ideal vanishes. -/
private def good (P : Ideal F) : Prop := P.IsTwoSided ∧ ∀ n : ℕ, ¬ I ^ n ≤ P

private lemma maximal_good : ∃ P : Ideal F, J f ≤ P ∧ Maximal good P := by
  refine zorn_le_nonempty₀ {P : Ideal F | good P} ?_ (J f) ⟨inferInstance, survives f⟩
  intro c hc chain P hP
  have ne : c.Nonempty := ⟨P, hP⟩
  refine ⟨sSup c, ⟨⟨?_⟩, ?_⟩, fun _ ha => le_sSup ha⟩
  · intro x b hx
    rw [Submodule.mem_sSup_of_directed ne chain.directedOn] at hx ⊢
    obtain ⟨L, hL, hx⟩ := hx
    exact ⟨L, hL, (hc hL).1.mul_mem_of_left b hx⟩
  · intro n hn
    obtain ⟨L, hL, h⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp
      (I_compact n) c ne chain.directedOn hn
    exact (hc hL).2 n h

variable (P : Ideal F) [P.IsTwoSided]

private abbrev proj := Ideal.Quotient.mkₐ K P

private lemma proj_zero (a : F) : proj P a = 0 ↔ a ∈ P := Ideal.Quotient.eq_zero_iff_mem

private lemma power_comap (L : Ideal (F ⧸ P)) {n : ℕ} (hn : I ^ n ≤ L.comap (proj P))
    (m : ℕ) : I ^ (n * m) ≤ (L ^ m).comap (proj P) := by
  induction m with
  | zero => simp [Submodule.pow_zero]
  | succ m ih =>
    rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add, Submodule.pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    change proj P (a * b) ∈ L ^ m * L
    rw [map_mul]
    exact Ideal.mul_mem_mul (ih ha) (hn hb)

private lemma central_nil (hP : Maximal good P) (z : F ⧸ P) (hz : IsNilpotent z)
    (hc : ∀ i, Commute z (proj P (X i))) : z = 0 := by
  have hcomm (x : F ⧸ P) : Commute z x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K P x
    induction a using FreeAlgebra.induction K V with
    | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r z).symm
    | grade1 i => exact hc i
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  let L := Ideal.span {z}
  have : L.IsTwoSided := by
    constructor
    intro x b hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨a * b, by rw [mul_assoc, mul_assoc, (hcomm b).eq]⟩
  have hg : good (L.comap (proj P)) := by
    refine ⟨inferInstance, ?_⟩
    intro n hn
    obtain ⟨m, hm⟩ := hz
    have h := power_comap P L hn m
    have hL : L ^ m = ⊥ := (Ideal.span_singleton_pow z m).trans
      (Ideal.span_singleton_eq_bot.mpr hm)
    rw [hL] at h
    exact hP.prop.2 (n * m) fun a ha => (proj_zero P _).mp (Ideal.mem_bot.mp (h ha))
  have le : P ≤ L.comap (proj P) := by
    intro a ha
    change proj P a ∈ L
    rw [(proj_zero P a).mpr ha]
    exact zero_mem _
  obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective K P z
  change proj P a = z at ha
  rw [← ha, proj_zero]
  apply hP.2 hg le
  change proj P a ∈ L
  rw [ha]
  exact Ideal.subset_span (Set.mem_singleton _)

/- The non-unital algebra generated inside the quotient, and its canonical generators. -/
private abbrev N := NonUnitalAlgebra.adjoin K (Set.range fun i => proj P (X i))

private def Y (i : V) : N P :=
  ⟨proj P (X i), NonUnitalAlgebra.subset_adjoin K ⟨i, rfl⟩⟩

private lemma generated {A : Type} [Ring A] [Algebra K A] (x : V → A)
    (S : NonUnitalSubalgebra K A) (y : V → S) (hy : ∀ i, (y i : A) = x i)
    (hS : NonUnitalAlgebra.adjoin K (Set.range x) = S) :
    NonUnitalAlgebra.adjoin K (Set.range y) = ⊤ := by
  let e : S →ₙₐ[K] A := NonUnitalSubalgebraClass.subtype S
  have he : e ∘ y = x := funext hy
  apply NonUnitalSubalgebra.map_injective (f := e) Subtype.coe_injective
  rw [NonUnitalAlgHom.map_adjoin, NonUnitalAlgebra.map_top, ← Set.range_comp, he, hS]
  exact (NonUnitalSubalgebra.range_val S).symm

private lemma lift_mem {x : F ⧸ P} (hx : x ∈ N P) : ∃ a ∈ I, proj P a = x := by
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨X i, RingHom.mem_ker.mpr (eps_X i), rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, I.mul_mem_left a hb, map_mul _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨r • a, (I.restrictScalars K).smul_mem r ha, map_smul _ _ _⟩

private lemma nil (hf : Function.Surjective f) (h : J f ≤ P) (x : N P) :
    IsNilpotent (x : F ⧸ P) := by
  obtain ⟨a, ha, he⟩ := lift_mem P x.property
  obtain ⟨j, hj⟩ := hf ⟨a, ha⟩
  refine ⟨j + 2, ?_⟩
  rw [← he, ← map_pow, proj_zero]
  have hrel := rel_mem f j
  rw [rel, hj] at hrel
  exact h hrel

private abbrev U := Unitization K (N P)
private abbrev evalU : U P →ₐ[K] F ⧸ P := NonUnitalSubalgebra.unitization (N P)

private lemma eval_inr (x : N P) : evalU P x = (x : F ⧸ P) := by simp [evalU]

private lemma nil_unitization (hP : good P) (hnil : ∀ x : N P, IsNilpotent (x : F ⧸ P))
    (x : N P) : IsNilpotent (x : U P) := by
  have h1 : (1 : F ⧸ P) ∉ N P := by
    intro h1
    obtain ⟨m, hm⟩ := hnil ⟨1, h1⟩
    change (1 : F ⧸ P) ^ m = 0 at hm
    rw [one_pow, ← map_one (proj P), proj_zero] at hm
    apply hP.2 0
    rw [(Ideal.eq_top_iff_one P).mpr hm]
    exact le_top
  obtain ⟨n, hn⟩ := hnil x
  refine ⟨n, NonUnitalSubalgebra.unitization_injective (N P) h1 ?_⟩
  change evalU P _ = evalU P _
  rw [map_pow, eval_inr, map_zero, hn]

private lemma products (hP : good P) (n : ℕ) :
    ∃ z : Fin n → N P, (List.ofFn fun i => (z i : U P)).prod ≠ 0 := by
  have h := hP.2 n
  rw [I_pow, Ideal.span_le, Set.not_subset] at h
  obtain ⟨w, hw, hwP⟩ := h
  obtain ⟨v, rfl⟩ := Set.mem_pow.mp hw
  have hv (i : Fin n) : ∃ j, X j = (v i : F) := (v i).property
  choose u hu using hv
  refine ⟨fun i => Y P (u i), fun he => hwP ((proj_zero P _).mp ?_)⟩
  have hm := congrArg (evalU P) he
  rw [map_list_prod, List.map_ofFn, map_zero] at hm
  rw [map_list_prod, List.map_ofFn]
  simpa only [Function.comp_def, eval_inr, Y, hu] using hm

end MathlibExt.GroupTheory.Golod

namespace MathlibExt.GroupTheory.GolodGroupTrivialCentreKourovka11Problem101Wanted

open MathlibExt.GroupTheory.Golod

@[expose] public section

/-- **Golod group (Kourovka 11.101).** Let $k$ be a field, $N$ a non-unital associative
$k$-algebra and $y_1, \dots, y_r \in N$. The Golod group of $y$ is the subgroup of the group of
units of the unitization $k \oplus N$ generated by the units that are equal to $1 + y_i$ for some
$i$. When every $1 + y_i$ is invertible (for example when $N$ is nil), this is the subgroup
$\langle 1 + y_1, \dots, 1 + y_r \rangle$ of the adjoint group $1 + N$. -/
def golodGroup (k N : Type*) [Field k] [NonUnitalRing N] [Module k N] [IsScalarTower k N N]
    [SMulCommClass k N N] {r : ℕ} (y : Fin r → N) : Subgroup (Unitization k N)ˣ :=
  Subgroup.closure {u | ∃ i, (u : Unitization k N) = 1 + (y i : Unitization k N)}

/-- Kourovka 11.101 (A. V. Timofeenko), in the strong form proved: some Golod group has trivial
centre (the problem asks for finite centre). A Golod group (9.76) is
`⟨1 + x₁ + I, …, 1 + x_r + I⟩ ≤ 1 + F/I` for `r ≥ 2`, `F` the free associative algebra without
constant term on `x₁, …, x_r` over a field of characteristic `p > 0` and `F/I` a non-nilpotent
nil-algebra; equivalently `N = F/I` is a non-unital algebra generated by `y₁, …, y_r` that is nil
but not nilpotent (some product of `n` elements is nonzero for every `n`). -/
def golodGroupWithTrivialCentre : Prop :=
  ∃ (k : Type) (_ : Field k) (p : ℕ) (_ : CharP k p), p.Prime ∧
    ∃ (N : Type) (_ : NonUnitalRing N) (_ : Module k N) (_ : IsScalarTower k N N)
      (_ : SMulCommClass k N N) (r : ℕ) (y : Fin r → N), 2 ≤ r ∧
      NonUnitalAlgebra.adjoin k (Set.range y) = ⊤ ∧
      (∀ a : N, IsNilpotent (a : Unitization k N)) ∧
      (∀ n : ℕ, ∃ z : Fin n → N, (List.ofFn fun i => (z i : Unitization k N)).prod ≠ 0) ∧
      Subgroup.center (golodGroup k N y) = ⊥

end

private lemma trivial_center (P : Ideal F) [P.IsTwoSided] (hP : Maximal good P)
    (hnil : ∀ x : N P, IsNilpotent (x : F ⧸ P)) (hU : ∀ x : N P, IsNilpotent (x : U P)) :
    Subgroup.center (golodGroup K (N P) (Y P)) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  let a : U P := g.val.val
  have hf : a.fst = 1 := by
    have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact h _ (g.val.isUnit.map (Unitization.fstHom K (N P))).ne_zero
  have hs : (a.snd : F ⧸ P) = 0 := by
    apply central_nil P hP _ (hnil a.snd)
    intro i
    have hi := (hU (Y P i)).isUnit_one_add
    let u : golodGroup K (N P) (Y P) := ⟨hi.unit, Subgroup.subset_closure ⟨i, hi.unit_spec⟩⟩
    have h := congrArg (fun v : golodGroup K (N P) (Y P) => v.val.val)
      (Subgroup.mem_center_iff.mp hg u)
    change (hi.unit : U P) * a = a * (hi.unit : U P) at h
    rw [hi.unit_spec, add_mul, mul_add, one_mul, mul_one] at h
    have hm := congrArg (fun x : U P => x.snd) (add_left_cancel h)
    simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr,
      zero_smul, zero_add, add_zero, add_right_inj] at hm
    exact congrArg Subtype.val hm.symm
  exact Subgroup.mem_bot.mpr (Subtype.ext (Units.ext (Unitization.ext hf (Subtype.ext hs))))

/--
**There is a Golod group with trivial centre.** There exist a field $k$ of prime characteristic
$p$, an integer $r \ge 2$, a non-unital associative $k$-algebra $N$ and elements
$y_1, \dots, y_r \in N$ such that $N$ is generated by $y_1, \dots, y_r$ as a non-unital
$k$-algebra, every element of $N$ is nilpotent, for every natural number $n$ some product of $n$
elements of $N$ is nonzero, and the Golod group of $y$ has trivial centre. Since a trivial centre
is finite, this answers Kourovka Problem 11.101 (A. V. Timofeenko) positively.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, Problem 11.101
(not read; unverified). Resolution credit via the
same entry: V. A. Sereda and A. I. Sozutov, Algebra and Logic 45, no. 2 (2006), 134-138
(not read; unverified).
-/
public theorem golodGroupWithTrivialCentre_holds : golodGroupWithTrivialCentre := by
  obtain ⟨f, hf⟩ := enumeration
  obtain ⟨P, h, hP⟩ := maximal_good f
  have : P.IsTwoSided := hP.prop.1
  have hn := nil f P hf h
  have hu := nil_unitization P hP.prop hn
  exact ⟨K, inferInstance, 2, inferInstance, Nat.prime_two, N P, inferInstance, inferInstance,
    inferInstance, inferInstance, 3, Y P, by decide,
    generated (fun i => proj P (X i)) (N P) (Y P) (fun _ => rfl) rfl, hu, products P hP.prop,
    trivial_center P hP hn hu⟩

end MathlibExt.GroupTheory.GolodGroupTrivialCentreKourovka11Problem101Wanted
