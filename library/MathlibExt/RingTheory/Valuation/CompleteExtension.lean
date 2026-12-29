/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Valuation.ValuationSubring
import MathlibExt.RingTheory.Valuation.ResidueField
import MathlibExt.RingTheory.Valuation.ResidueValuationSubring

/-!
# Complete valued fields from ultrapowers

Fix a nonzero element `π` of the valuation ring of a valued field. In a countably incomplete
ultrapower, the elements bounded by inverse powers of `π` form a valuation ring. In its residue
field, nested balls whose radii are the powers of `π` have a common point. If the field is
algebraically closed, so are its ultrapowers and these residue fields.
-/

noncomputable section

open Filter IsLocalRing Polynomial

universe u

/-- Germs of functions with values in an `R`-algebra form an `R`-algebra. -/
public instance Filter.Germ.instAlgebra {α R A : Type*} {l : Filter α} [CommSemiring R] [Semiring A]
    [Algebra R A] : Algebra R (l.Germ A) where
  algebraMap := (Germ.coeRingHom l).comp (algebraMap R (α → A))
  commutes' r x := Germ.inductionOn x fun f ↦ congrArg Germ.ofFun (Algebra.commutes r f)
  smul_def' r x := Germ.inductionOn x fun f ↦ congrArg Germ.ofFun (Algebra.smul_def r f)

/-- An ultrapower of an algebraically closed field is algebraically closed. -/
public theorem Filter.Germ.isAlgClosed {K I : Type*} [Field K] [IsAlgClosed K]
    {F : Ultrafilter I} : IsAlgClosed ((F : Filter I).Germ K) := by
  have := (F : Filter I).nonempty_of_neBot
  refine .of_exists_root _ fun p hp hirr ↦ ?_
  obtain ⟨q, rfl, hdeg, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := Germ.coeRingHom (F : Filter I)) (Polynomial.map_surjective _ Quot.mk_surjective p) hp
  have hroot (i : I) : ∃ x, (q.map (Pi.evalRingHom (fun _ ↦ K) i)).eval x = 0 := by
    refine IsAlgClosed.exists_root _ ?_
    rw [hq.degree_map, degree_eq_natDegree hq.ne_zero, hdeg]
    exact_mod_cast hirr.natDegree_pos.ne'
  choose x hx using hroot
  refine ⟨Germ.coeRingHom (F : Filter I) x, ?_⟩
  rw [eval_map_apply, show q.eval x = 0 from funext fun i ↦ ?_, map_zero]
  exact (eval_map_apply (Pi.evalRingHom (fun _ ↦ K) i) x).symm.trans (hx i)

namespace ValuationSubring

section Ultrapower

variable {K I : Type*} [Field K]

/-- The ultrapower of a valuation subring. -/
public def ultrapower (F : Ultrafilter I) (V : ValuationSubring K) :
    ValuationSubring ((F : Filter I).Germ K) where
  carrier := {x | x.LiftPred (· ∈ V)}
  zero_mem' := Germ.liftPred_const V.zero_mem
  one_mem' := Germ.liftPred_const V.one_mem
  add_mem' {x y} := Germ.inductionOn₂ x y fun _ _ hx hy ↦
    (Eventually.and hx hy).mono fun _ h ↦ V.add_mem _ _ h.1 h.2
  mul_mem' {x y} := Germ.inductionOn₂ x y fun _ _ hx hy ↦
    (Eventually.and hx hy).mono fun _ h ↦ V.mul_mem _ _ h.1 h.2
  neg_mem' {x} := Germ.inductionOn x fun _ hx ↦ hx.mono fun _ h ↦ V.neg_mem _ h
  mem_or_inv_mem' x := Germ.inductionOn x fun f ↦
    Ultrafilter.eventually_or.1 (.of_forall fun i ↦ V.mem_or_inv_mem (f i))

/-- The class of `f` is in the ultrapower of `V` exactly when almost all its values are in `V`. -/
public theorem coe_mem_ultrapower {F : Ultrafilter I} {V : ValuationSubring K} {f : I → K} :
    (f : (F : Filter I).Germ K) ∈ ultrapower F V ↔ ∀ᶠ i in F, f i ∈ V :=
  .rfl

end Ultrapower

private lemma countable_intersection {K I : Type*} [Zero K] {F : Filter I} {d : I → ℕ}
    (hd : Tendsto d F atTop) (P : ℕ → I → K → Prop)
    (h : ∀ n : ℕ, ∀ᶠ i in F, ∃ x, ∀ m ≤ n, P m i x) :
    ∃ x : I → K, ∀ m, ∀ᶠ i in F, P m i (x i) := by
  classical
  let S := fun i ↦ (Finset.range (d i + 1)).filter (fun n ↦ ∃ x, ∀ m ≤ n, P m i x)
  have he (i : I) : ∃ x, ∀ m ∈ S i, P m i x := by
    by_cases hi : (S i).Nonempty
    · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp ((S i).max'_mem hi)).2
      exact ⟨x, fun m hm ↦ hx m (Finset.le_max' _ m hm)⟩
    · exact ⟨0, fun m hm ↦ (hi ⟨m, hm⟩).elim⟩
  choose x hx using he
  refine ⟨x, fun m ↦ ?_⟩
  filter_upwards [h m, hd.eventually (eventually_ge_atTop m)] with i hi hm
  exact hx i m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hi⟩)

variable {K I : Type*} [Field K] {F : Ultrafilter I}

private lemma ultrapower_intersection {d : I → ℕ} (hd : Tendsto d F atTop)
    (V : ValuationSubring K) (c : K) (a : ℕ → Germ (F : Filter I) K)
    (h : ∀ m n : ℕ, m ≤ n → Germ.const (c ^ m) * (a n - a m) ∈ ultrapower F V) :
    ∃ y : Germ (F : Filter I) K, ∀ m : ℕ, Germ.const (c ^ m) * (y - a m) ∈ ultrapower F V := by
  have he (m : ℕ) : ∃ f : I → K, (f : Germ (F : Filter I) K) = a m :=
    Germ.inductionOn (a m) fun f ↦ ⟨f, rfl⟩
  choose f hf using he
  let P := fun m i x ↦ c ^ m * (x - f m i) ∈ V
  have hs (n : ℕ) : ∀ᶠ i in (F : Filter I), ∃ x, ∀ m ≤ n, P m i x := by
    have ht (m : ℕ) (hm : m ∈ Finset.range (n + 1)) : ∀ᶠ i in (F : Filter I), P m i (f n i) := by
      have e := h m n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      rw [← hf n, ← hf m] at e
      exact e
    filter_upwards [(eventually_all_finset (Finset.range (n + 1))).2 ht] with i hi
    exact ⟨f n i, fun m hm ↦ hi m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩
  obtain ⟨y, hy⟩ := countable_intersection hd P hs
  exact ⟨y, fun m ↦ by rw [← hf]; exact hy m⟩

private lemma residue_mem {V S : ValuationSubring K} (h : V ≤ S) (x : S) :
    residue S x ∈ V.residueValuationSubring S h ↔ (x : K) ∈ V := by
  constructor
  · rintro ⟨a, ha⟩
    change residue S (V.inclusion S h a) = residue S x at ha
    have hz : x - V.inclusion S h a ∈ maximalIdeal S :=
      (residue_eq_zero_iff _).mp (by rw [map_sub, ha, sub_self])
    have hx : (x : K) - a ∈ V := nonunits_subset
      (nonunits_le_nonunits.mpr h (coe_mem_nonunits_iff.mpr hz))
    simpa using AddMemClass.add_mem hx a.property
  · exact fun hx ↦ ⟨⟨x, hx⟩, rfl⟩

private lemma raise (V : ValuationSubring K) {π : K} (hπ : π ∈ V) (x : K)
    {m n : ℕ} (hm : π ^ m * x ∈ V) (hle : m ≤ n) : π ^ n * x ∈ V := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, pow_add, mul_assoc]
  exact MulMemClass.mul_mem (pow_mem hπ _) hm

private def bounded (V : ValuationSubring K) {π : K} (hπ : π ∈ V) : ValuationSubring K where
  carrier := {x | ∃ n : ℕ, π ^ n * x ∈ V}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, by rw [mul_neg]; exact NegMemClass.neg_mem hm⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, ?_⟩
    rw [mul_add]
    exact AddMemClass.add_mem (raise V hπ x hm (le_max_left _ _))
      (raise V hπ y hn (le_max_right _ _))
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact MulMemClass.mul_mem hm hn
  mem_or_inv_mem' := fun x ↦ (V.mem_or_inv_mem x).imp
    (fun h ↦ ⟨0, by simpa using h⟩) (fun h ↦ ⟨0, by simpa using h⟩)

-- In a countably incomplete ultrapower the valuation ring of elements bounded by inverse
-- powers of a fixed nonzero integral element has a complete residue field, in the sense of the
-- nested-ball property for these powers. The finer valuation descends to this residue field.
/-- In countably incomplete ultrapowers, nested balls meet in the `π`-bounded residue field. -/
public theorem exists_complete_reduction {d : I → ℕ} (hd : Tendsto d F atTop)
    (V : ValuationSubring K) (π : K) (hπ : π ∈ V) (h0 : π ≠ 0) :
    ∃ (S : ValuationSubring (Germ (F : Filter I) K)) (W : ValuationSubring (ResidueField S))
      (t : S), t.val = Germ.const π ∧ residue S t ≠ 0 ∧
      (∀ x, x ∈ S ↔ ∃ n : ℕ, Germ.LiftPred (· ∈ V) (Germ.const (π ^ n) * x)) ∧
      (∀ x : S, residue S x ∈ W ↔ Germ.LiftPred (· ∈ V) x.val) ∧
      (∀ x : ResidueField S, ∃ n : ℕ, residue S t ^ n * x ∈ W) ∧
      ∀ a : ℕ → ResidueField S, (∀ m n : ℕ, m ≤ n → (residue S t)⁻¹ ^ m * (a n - a m) ∈ W) →
        ∃ y, ∀ m : ℕ, (residue S t)⁻¹ ^ m * (y - a m) ∈ W := by
  let A := ultrapower F V
  let φ : K →+* Germ (F : Filter I) K := algebraMap _ _
  have hp : φ π ∈ A := Germ.liftPred_const hπ
  let S := bounded A hp
  have hAS : A ≤ S := fun x hx ↦ ⟨0, by simpa using hx⟩
  let t : S := ⟨φ π, hAS hp⟩
  let W := A.residueValuationSubring S hAS
  let u : S := ⟨φ (π⁻¹), 1, by
    rw [pow_one, ← map_mul, mul_inv_cancel₀ h0, map_one]
    exact one_mem _⟩
  have hu : t * u = 1 := Subtype.ext (show φ π * φ π⁻¹ = 1 by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one])
  have he : residue S t * residue S u = 1 := by rw [← map_mul, hu, map_one]
  have hei : (residue S t)⁻¹ = residue S u := inv_eq_of_mul_eq_one_right he
  refine ⟨S, W, t, rfl, left_ne_zero_of_mul_eq_one he, ?_, residue_mem hAS, ?_, ?_⟩
  · intro x
    change (∃ n : ℕ, φ π ^ n * x ∈ A) ↔ (∃ n : ℕ, φ (π ^ n) * x ∈ A)
    simp only [map_pow]
  · intro x
    obtain ⟨z, rfl⟩ := residue_surjective x
    obtain ⟨n, hn⟩ := (show ∃ n : ℕ, φ π ^ n * z.val ∈ A from z.property)
    refine ⟨n, ?_⟩
    rw [← map_pow, ← map_mul]
    exact (residue_mem hAS _).mpr hn
  · intro a ha
    choose b hb using fun i ↦ (residue_surjective (a i) : ∃ z : S, residue S z = a i)
    have hc (m n : ℕ) (h : m ≤ n) : φ (π⁻¹ ^ m) * ((b n).val - (b m).val) ∈ A := by
      have e := ha m n h
      rw [hei, ← hb n, ← hb m, ← map_pow, ← map_sub, ← map_mul] at e
      rw [map_pow]
      exact (residue_mem hAS _).mp e
    obtain ⟨y, hy⟩ := ultrapower_intersection hd V π⁻¹ (fun i ↦ b i) hc
    have hys : y ∈ S := by
      have e := hy 0
      change φ (π⁻¹ ^ 0) * (y - (b 0).val) ∈ A at e
      rw [pow_zero, map_one, one_mul] at e
      simpa using AddMemClass.add_mem (hAS e) (b 0).property
    refine ⟨residue S ⟨y, hys⟩, fun m ↦ ?_⟩
    rw [hei, ← hb m, ← map_pow, ← map_sub, ← map_mul]
    apply (residue_mem hAS _).mpr
    have e : φ (π⁻¹ ^ m) * (y - (b m).val) ∈ A := hy m
    rw [map_pow] at e
    exact e

-- For an algebraically closed valued field and a nonzero parameter in the valuation ring,
-- there is a specialization of the subring of parameter-bounded elements to an algebraically
-- closed valued field. It reflects membership in the valuation ring. The image of the parameter
-- is nonzero, its inverse powers bound every element of the target, and nested closed balls
-- of the corresponding radii have a common point.
/-- The `π`-bounded elements specialize to an algebraically closed field where balls meet. -/
public theorem exists_complete_specialization {K : Type u} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) (π : K) (hπ : π ∈ V) (h0 : π ≠ 0) :
    ∃ (R : Subring K) (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (W : ValuationSubring L)
      (f : R →+* L) (t : R), (t : K) = π ∧ f t ≠ 0 ∧
      (∀ x : K, x ∈ R ↔ ∃ n : ℕ, π ^ n * x ∈ V) ∧ (∀ x : R, f x ∈ W ↔ (x : K) ∈ V) ∧
      (∀ x : L, ∃ n : ℕ, f t ^ n * x ∈ W) ∧
      ∀ a : ℕ → L, (∀ m n : ℕ, m ≤ n → (f t)⁻¹ ^ m * (a n - a m) ∈ W) →
        ∃ y : L, ∀ m : ℕ, (f t)⁻¹ ^ m * (y - a m) ∈ W := by
  obtain ⟨S, W, t, ht, hne, hS, hW, hbd, hlim⟩ := exists_complete_reduction
    (F := hyperfilter ℕ) (tendsto_id.mono_right Nat.hyperfilter_le_atTop) V π hπ h0
  let φ : K →+* Germ (hyperfilter ℕ : Filter ℕ) K := algebraMap _ _
  let R := S.toSubring.comap φ
  have ht' : t.val = φ π := ht
  let a : R := ⟨π, show φ π ∈ S by rw [← ht']; exact t.property⟩
  let g : R →+* S := (φ.comp R.subtype).codRestrict S fun x ↦ x.property
  have he : g a = t := Subtype.ext ht.symm
  have := Germ.isAlgClosed (K := K) (F := hyperfilter ℕ)
  refine ⟨R, ResidueField S, inferInstance, S.isAlgClosed_residueField, W, (residue S).comp g,
    a, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [RingHom.comp_apply, he]
  · intro x
    refine (hS (φ x)).trans (exists_congr fun n ↦ ?_)
    exact Germ.liftPred_const_iff (l := (hyperfilter ℕ : Filter ℕ)) (p := (· ∈ V)) (x := π ^ n * x)
  · intro x
    exact (hW (g x)).trans Germ.liftPred_const_iff
  · rwa [RingHom.comp_apply, he]
  · rwa [RingHom.comp_apply, he]

end ValuationSubring
