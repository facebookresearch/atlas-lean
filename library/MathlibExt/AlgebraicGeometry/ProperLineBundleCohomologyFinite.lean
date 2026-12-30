/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi

/-!
# Finite-dimensional cohomology of line bundles on proper schemes

For a proper scheme over a field, the cohomology of a line bundle and of the structure sheaf is
finite-dimensional in degrees zero and one. No projectivity, reducedness or dimension hypothesis
is made.

Only the main theorem is public; the auxiliary declarations are private to this module.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.ChartFiniteness
open scoped Pointwise
open Submodule
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra R K]

/-- The sum of the translates `t ^ i • F` for `i ≤ n`. -/
def box (F : Submodule R K) (t : K) (n : ℕ) : Submodule R K :=
  ⨆ i : Fin (n+1), t ^ (i : ℕ) • F

/-- The sum of all the translates `t ^ n • F` by powers of `t`. -/
def half (F : Submodule R K) (t : K) : Submodule R K := ⨆ n : ℕ, t ^ n • F

variable (F : Submodule R K) (t : K)

lemma part {i n : ℕ} (hi : i ≤ n) : t ^ i • F ≤ box F t n :=
  le_iSup (fun j : Fin (n+1) => t ^ j.val • F) ⟨i, by omega⟩

lemma box_mono : Monotone (box F t) := fun _ _ h =>
  iSup_le fun i => part _ _ (Nat.le_trans (Nat.le_of_lt_succ i.isLt) h)

lemma half_eq : half F t = ⨆ n, box F t n := by
  apply le_antisymm
  · exact iSup_le fun n => (part F t le_rfl).trans (le_iSup (box F t) n)
  · exact iSup_le fun n => iSup_le fun i => le_iSup (fun j : ℕ => t ^ j • F) i.val

lemma fg_mul {F : Submodule R K} (hF : F.FG) (a : K) : (a • F).FG := by
  have e : a • F = F.map (LinearMap.mul R K a) := by
    ext x
    exact mem_smul_pointwise_iff_exists x a F
  rw [e]; exact hF.map _

lemma fg_box (hF : F.FG) (n : ℕ) : (box F t n).FG := fg_iSup _ fun _ => fg_mul hF _

lemma box_succ (n : ℕ) : box F t (n+1) = box F t n ⊔ t ^ (n+1) • F := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases h : i.val ≤ n
    · exact le_sup_of_le_left (part _ _ h)
    · have h' : i.val = n+1 := by omega
      rw [h']; exact le_sup_right
  · exact sup_le (box_mono F t (Nat.le_succ _)) (part _ _ le_rfl)

lemma box_flip (ht : t ≠ 0) (n : ℕ) {x : K} (hx : x ∈ box F t n) :
    t⁻¹ ^ n * x ∈ box F t⁻¹ n := by
  let m := LinearMap.mul R K (t⁻¹ ^ n)
  suffices box F t n ≤ (box F t⁻¹ n).comap m from this hx
  refine iSup_le fun i y hy => ?_
  obtain ⟨a, ha, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hy
  apply (part F t⁻¹ (Nat.sub_le n i.val) : t⁻¹ ^ (n-i.val) • F ≤ _)
  refine (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨a, ha, ?_⟩
  change t⁻¹ ^ (n-i.val) * a = t⁻¹ ^ n * (t ^ i.val * a)
  rw [inv_pow_sub₀ ht (Nat.le_of_lt_succ i.isLt), inv_pow, mul_assoc]

lemma half_mul {x : K} (hx : x ∈ half F t) : t * x ∈ half F t := by
  let m := LinearMap.mul R K t
  suffices half F t ≤ (half F t).comap m from this hx
  refine iSup_le fun i y hy => ?_
  obtain ⟨a, ha, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hy
  apply (le_iSup (fun j : ℕ => t ^ j • F) (i+1) : _ ≤ half F t)
  refine (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨a, ha, ?_⟩
  change t ^ (i+1) * a = t * (t ^ i * a)
  rw [pow_succ', mul_assoc]

lemma half_pow (n : ℕ) {x : K} (hx : x ∈ half F t) : t ^ n * x ∈ half F t := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', mul_assoc]; exact half_mul F t ih

lemma box_le_half (n : ℕ) : box F t n ≤ half F t :=
  iSup_le fun i => le_iSup (fun j : ℕ => t ^ j • F) i.val

lemma exists_bound {W : Submodule R K} (hW : W.FG) (hs : W ≤ half F t) :
    ∃ n, W ≤ box F t n := by
  rw [half_eq] at hs
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isCompactElement_iff_le_of_directed_sSup_le W).mp
    ((fg_iff_compact W).mp hW) (Set.range (box F t)) (Set.range_nonempty _)
    (box_mono F t).directed_le.directedOn_range hs
  exact ⟨n, hn⟩

/-- The two half-infinite sums of translates of a finitely generated module meet in a
finitely generated module. -/
lemma fg_inter [IsNoetherianRing R] (hF : F.FG) (ht : t ≠ 0) :
    (half F t ⊓ half F t⁻¹).FG := by
  obtain ⟨N, hN⟩ := exists_bound F t⁻¹ ((fg_mul hF t).of_le
    (inf_le_left : t • F ⊓ half F t⁻¹ ≤ t • F)) inf_le_right
  apply (fg_box F t hF N).of_le
  rintro x ⟨hx, hy⟩
  change x ∈ half F t at hx
  change x ∈ half F t⁻¹ at hy
  rw [half_eq, mem_iSup_of_directed _ (box_mono F t).directed_le] at hx
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x with
  | zero => exact box_mono F t (Nat.zero_le N) hn
  | succ n ih =>
    by_cases h : n < N
    · exact box_mono F t h hn
    rw [box_succ] at hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
    obtain ⟨c, hc, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hb
    have hm := (half F t⁻¹).sub_mem (half_pow F t⁻¹ n hy)
      (box_le_half F t⁻¹ n (box_flip F t ht n ha))
    have he : t⁻¹ ^ n * (a + t ^ (n+1) • c) - t⁻¹ ^ n * a = t * c := by
      rw [smul_eq_mul, mul_add, add_sub_cancel_left, pow_succ, ← mul_assoc, ← mul_assoc,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht), one_mul]
    rw [he] at hm
    have htc : t*c ∈ box F t⁻¹ n := box_mono F t⁻¹ (le_of_not_gt h) (hN
      ⟨(mem_smul_pointwise_iff_exists _ _ _).mpr ⟨c, hc, rfl⟩, hm⟩)
    have ht' := box_flip F t⁻¹ (inv_ne_zero ht) n htc
    rw [inv_inv, ← mul_assoc, ← pow_succ] at ht'
    exact ih hy ((box F t n).add_mem ha ht')

variable {k : Type} [Field k] [Algebra k K]

/-- Field elements preserving an additive lattice. -/
def stabilizer (A : Subalgebra k K) (M : Submodule A K) : Subalgebra k K where
  carrier := {z | ∀ x ∈ M, z * x ∈ M}
  one_mem' x hx := by rwa [one_mul]
  zero_mem' x _ := by rw [zero_mul]; exact M.zero_mem
  add_mem' := fun {a b} ha hb x hx => by rw [add_mul]; exact M.add_mem (ha x hx) (hb x hx)
  mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
  algebraMap_mem' a x hx := M.smul_mem (⟨_, A.algebraMap_mem a⟩ : A) hx

lemma span_transfer (A B : Subalgebra k K) (M : Submodule A K) (hB : B ≤ stabilizer A M)
    {X : Set K} (hX : X ⊆ M) : (span B X : Set K) ⊆ M := by
  intro x hx
  change x ∈ span B X at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hX h
  | zero => exact M.zero_mem
  | add a b _ _ ha hb => exact M.add_mem ha hb
  | smul a b _ hb => exact hB a.property b hb

lemma le_stabilizer (A : Subalgebra k K) (M : Submodule A K) : A ≤ stabilizer A M :=
  fun a ha _ hx => M.smul_mem (⟨a, ha⟩ : A) hx

lemma half_bound (A : Subalgebra k K) (t : K) {X G : Set K}
    (h : X ⊆ (span (A ⊔ Algebra.adjoin k {t} : Subalgebra k K) G : Set K)) :
    X ⊆ half (span A G) t := by
  apply h.trans
  apply span_transfer
  · exact sup_le (le_stabilizer _ _)
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (fun x hx => half_mul _ t hx)))
  · intro x hx
    apply (le_iSup (fun n : ℕ => t ^ n • span A G) 0 : _ ≤ half (span A G) t)
    rw [pow_zero, one_smul]; exact subset_span hx

/-- Finite generation descends from `A[t]` and `A[t⁻¹]` to `A`. -/
lemma fg_descent (A : Subalgebra k K) [IsNoetherianRing A] {t : K} (ht : t ≠ 0) (X : Set K)
    (hp : (span (A ⊔ Algebra.adjoin k {t} : Subalgebra k K) X).FG)
    (hm : (span (A ⊔ Algebra.adjoin k {t⁻¹} : Subalgebra k K) X).FG) : (span A X).FG := by
  classical
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hm
  let G : Set K := (P : Set K) ∪ (Q : Set K)
  apply (fg_inter (span A G) t (fg_span (P.finite_toSet.union Q.finite_toSet)) ht).of_le
  apply span_le.mpr
  have hp' : X ⊆ (span (A ⊔ Algebra.adjoin k {t} : Subalgebra k K) G : Set K) := by
    refine Set.Subset.trans ?_ (show (span _ (P : Set K) : Set K) ⊆ _ from
      span_mono Set.subset_union_left)
    rw [hP]; exact subset_span
  have hm' : X ⊆ (span (A ⊔ Algebra.adjoin k {t⁻¹} : Subalgebra k K) G : Set K) := by
    refine Set.Subset.trans ?_ (show (span _ (Q : Set K) : Set K) ⊆ _ from
      span_mono Set.subset_union_right)
    rw [hQ]; exact subset_span
  exact fun x hx => ⟨half_bound A t hp' hx, half_bound A t⁻¹ hm' hx⟩

/-- Elements that enter `M` after multiplication by some `d` in `A` whose inverse lies in `V`. -/
def sat (A : Subalgebra k K) (M : Submodule A K) (V : ValuationSubring K) : Submodule A K where
  carrier := {x | ∃ d : A, d.val ≠ 0 ∧ d.val⁻¹ ∈ V ∧ d.val * x ∈ M}
  zero_mem' := ⟨1, one_ne_zero, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, ha', hx⟩ ⟨b, hb, hb', hy⟩
    refine ⟨a*b, mul_ne_zero ha hb, ?_, ?_⟩
    · change (a.val*b.val)⁻¹ ∈ V
      rw [mul_inv]; exact mul_mem ha' hb'
    · change a.val*b.val*(x+y) ∈ M
      rw [mul_add, mul_comm a.val b.val, mul_assoc, mul_comm b.val a.val, mul_assoc]
      exact M.add_mem (M.smul_mem b hx) (M.smul_mem a hy)
  smul_mem' := by
    rintro a x ⟨b, hb, hb', hx⟩
    refine ⟨b, hb, hb', ?_⟩
    change b.val * (a.val * x) ∈ M
    rw [mul_left_comm]
    exact M.smul_mem a hx

/-- Membership in `M` can be tested on the valuation rings containing `A`. -/
theorem mem_of_sat (A : Subalgebra k K) (M : Submodule A K) (x : K)
    (h : ∀ V : ValuationSubring K, A.toSubring ≤ V.toSubring → x ∈ sat A M V) : x ∈ M := by
  by_contra hn
  let I : Ideal A.toSubring := {
    carrier := {a | a.val * x ∈ M}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change (a.val + b.val)*x ∈ M; rw [add_mul]; exact M.add_mem ha hb
    smul_mem' := fun a b hb => by
      change a.val*b.val*x ∈ M; rw [mul_assoc]; exact M.smul_mem (⟨a.val, a.property⟩ : A) hb }
  have hI : I ≠ ⊤ := by
    intro he
    have h1 : (1 : A.toSubring) ∈ I := he.symm ▸ (by trivial : (1 : A.toSubring) ∈ (⊤ : Ideal _))
    exact hn (by simpa using (show (1 : K)*x ∈ M from h1))
  obtain ⟨V, hV, hnV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  obtain ⟨d, hd, hi, hm⟩ := h V hV
  have : d.val ∈ V.nonunits := hnV ⟨⟨d.val, d.property⟩, hm, rfl⟩
  exact (V.mem_nonunits_iff_or.mp this).elim hd (fun h' => h' hi)

lemma sat_inv (A : Subalgebra k K) (M : Submodule A K) (V : ValuationSubring K)
    {a : K} (ha : a ∈ V) (hi : a⁻¹ ∈ A) : a ∈ stabilizer A (sat A M V) := by
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_mem _
  rintro x ⟨d, hd, hv, hm⟩
  refine ⟨d*⟨_, hi⟩, mul_ne_zero hd (inv_ne_zero ha0), ?_, ?_⟩
  · change (d.val*a⁻¹)⁻¹ ∈ V
    rw [mul_inv, inv_inv]; exact mul_mem hv ha
  · change d.val*a⁻¹*(a*x) ∈ M
    rw [mul_assoc, inv_mul_cancel_left₀ ha0]; exact hm

/-- A set contained in compatible lattices for every valuation ring containing `A` has finitely
generated `A`-span. -/
lemma bounded_aux (A : Subalgebra k K) (hA : A.FG)
    (X G : Set K) (hG : G.Finite) (D : Finset K)
    (h : ∀ V : ValuationSubring K, A.toSubring ≤ V.toSubring →
      ∃ B : Subalgebra k K, X ⊆ (span B G : Set K) ∧
        ∀ C : Subalgebra k K, A ≤ C → (∀ a ∈ D, a ∈ V → a ∈ C) →
          (∀ a : K, a ∈ V → a⁻¹ ∈ A → a ∈ C) → B ≤ C) : (span A X).FG := by
  classical
  induction D using Finset.induction_on generalizing A with
  | empty =>
    have := isNoetherianRing_of_fg hA
    refine (fg_span (R := A) hG).of_le (span_le.mpr fun x hx => mem_of_sat A _ x fun V hV => ?_)
    obtain ⟨B, hX, hB⟩ := h V hV
    apply span_transfer A B _ (hB _ (le_stabilizer _ _) (by simp) (fun _ => sat_inv _ _ _)) _
      (hX hx)
    exact fun y hy => ⟨1, one_ne_zero, by simp, by simpa using (subset_span hy : y ∈ span A G)⟩
  | @insert t D _ ih =>
    have step (R : Subalgebra k K) (hf : R.FG) (hl : A ≤ R) (hr : t ∈ R ∨ t⁻¹ ∈ R) :
        (span R X).FG := by
      apply ih R hf
      intro V hV
      obtain ⟨B, hX, hB⟩ := h V (fun _ ha => hV (hl ha))
      refine ⟨B, hX, fun C hc hd hi => hB C (hl.trans hc) ?_ (fun a hv he => hi a hv (hl he))⟩
      intro a ha hv
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hr.elim (fun ht => hc ht) (hi _ hv)
      · exact hd _ ha hv
    by_cases ht : t = 0
    · exact step A hA le_rfl (.inl (ht.symm ▸ A.zero_mem))
    have := isNoetherianRing_of_fg hA
    have mem (x : K) : x ∈ (A ⊔ Algebra.adjoin k {x} : Subalgebra k K) :=
      (le_sup_right : Algebra.adjoin k {x} ≤ (A ⊔ Algebra.adjoin k {x} : Subalgebra k K))
        (Algebra.subset_adjoin (Set.mem_singleton x))
    exact fg_descent A ht X
      (step _ (hA.sup (Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton t, rfl⟩)) le_sup_left
        (.inl (mem t)))
      (step _ (hA.sup (Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton t⁻¹, rfl⟩)) le_sup_left
        (.inr (mem t⁻¹)))

/-- A set contained, for every valuation ring over `k`, in a finitely generated module over some
chart has finite-dimensional span. -/
theorem bounded {ι : Type} [Finite ι] (A : ι → Subalgebra k K) (ha : ∀ i, (A i).FG)
    (X : Set K) (G : ι → Set K) (hg : ∀ i, (G i).Finite)
    (h : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      ∃ i, (A i).toSubring ≤ V.toSubring ∧ X ⊆ (span (A i) (G i) : Set K)) :
    (span k X).FG := by
  classical
  choose D hd hd' using fun i => Subalgebra.fg_def.mp (ha i)
  let E := Set.finite_iUnion hd
  have aux : (span (⊥ : Subalgebra k K) X).FG := by
    refine bounded_aux _ (Subalgebra.fg_def.mpr ⟨∅, Set.finite_empty, Algebra.adjoin_empty k K⟩)
      X _ (Set.finite_iUnion hg) E.toFinset ?_
    intro V hV
    obtain ⟨i, hi, hx⟩ := h V (fun c => hV ((⊥ : Subalgebra k K).algebraMap_mem c))
    refine ⟨A i, hx.trans (show (span (A i) (G i) : Set K) ⊆ _ from
      span_mono (Set.subset_iUnion G i)), fun C _ hc _ => ?_⟩
    rw [← hd']
    refine Algebra.adjoin_le (fun x h' => hc x (E.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h'⟩)) ?_)
    apply hi
    change x ∈ A i
    rw [← hd']; exact Algebra.subset_adjoin h'
  have := aux.restrictScalars (R := k)
  exact this.of_le (span_le.mpr (fun x hx => (subset_span hx : x ∈ span (⊥ : Subalgebra k K) X)))

section Weak
variable {ι T : Type} [Finite ι]

/-- The subalgebra generated by `A` and `x`. -/
def plus (A : Subalgebra k K) (x : K) := A ⊔ Algebra.adjoin k {x}

lemma plus_fg {A : Subalgebra k K} (h : A.FG) (x : K) : (plus A x).FG :=
  h.sup (Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton x, rfl⟩)

lemma plus_le (A : Subalgebra k K) (x : K) : A ≤ plus A x := le_sup_left

lemma plus_mem (A : Subalgebra k K) (x : K) : x ∈ plus A x :=
  (le_sup_right : Algebra.adjoin k {x} ≤ plus A x) (Algebra.subset_adjoin (Set.mem_singleton x))

lemma enlarge {A B : Subalgebra k K} (h : A ≤ B) {X : Set K} :
    (span A X : Set K) ⊆ (span B X : Set K) := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact span_transfer A A ((span B X).restrictScalars A) (le_stabilizer _ _)
    (fun x hx => (subset_span hx : x ∈ span B X))

lemma enlarge_fg {A B : Subalgebra k K} (h : A ≤ B) [IsNoetherianRing B] {X : Set K}
    (hf : (span A X).FG) : (span B X).FG := by
  obtain ⟨G, hG⟩ := hf
  exact (fg_span G.finite_toSet).of_le (span_le.mpr (Set.Subset.trans
    (by rw [hG]; exact subset_span) (enlarge h (X := (G : Set K)))))

lemma relative_bounded (A : ι → Subalgebra k K) (ha : ∀ i, (A i).FG)
    (h : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      ∃ i, (A i).toSubring ≤ V.toSubring)
    (R : Subalgebra k K) (hr : R.FG) (X : Set K)
    (hx : ∀ i, (span (R ⊔ A i : Subalgebra k K) X).FG) : (span R X).FG := by
  classical
  choose D hd hd' using fun i => Subalgebra.fg_def.mp (ha i)
  let E := Set.finite_iUnion hd
  choose G hg using hx
  apply bounded_aux R hr X _ (Set.finite_iUnion fun i => (G i).finite_toSet) E.toFinset
  intro V hV
  obtain ⟨i, hi⟩ := h V (fun c => hV (R.algebraMap_mem c))
  refine ⟨R ⊔ A i, ?_, fun C hC hc _ => sup_le hC ?_⟩
  · exact Set.Subset.trans (by rw [hg]; exact subset_span)
      (show (span (R ⊔ A i : Subalgebra k K) (G i : Set K) : Set K) ⊆ _ from
        span_mono (Set.subset_iUnion (fun i => (G i : Set K)) i))
  · rw [← hd']
    refine Algebra.adjoin_le (fun x h' => hc x (E.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h'⟩)) ?_)
    apply hi
    change x ∈ A i
    rw [← hd']; exact Algebra.subset_adjoin h'

/-- An element of the `R[t, t⁻¹]`-span of `G` is a sum of elements of the `R[t]`- and
`R[t⁻¹]`-spans. -/
lemma laurent (R : Subalgebra k K) (t : K) (ht : t ≠ 0) (G : Set K) (x : K)
    (hx : x ∈ span (plus R t ⊔ plus R t⁻¹ : Subalgebra k K) G) :
    ∃ a ∈ span (plus R t) G, ∃ b ∈ span (plus R t⁻¹) G, a+b=x := by
  let L := span R {z | ∃ n : ℤ, ∃ g ∈ G, t ^ n * g = z}
  have mul (j : ℤ) : t ^ j ∈ stabilizer R L := by
    intro y hy
    change y ∈ span R _ at hy
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨n, g, hg, rfl⟩ := h
      exact subset_span ⟨j+n, g, hg, by rw [zpow_add₀ ht, mul_assoc]⟩
    | zero => simp
    | add => rw [mul_add]; exact L.add_mem (by assumption) (by assumption)
    | smul c a _ h => rw [mul_smul_comm]; exact L.smul_mem c h
  have sub : plus R t ⊔ plus R t⁻¹ ≤ stabilizer R L := by
    apply sup_le
    · exact sup_le (le_stabilizer _ _) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (by simpa using mul 1)))
    · exact sup_le (le_stabilizer _ _) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (by simpa using mul (-1))))
  have hh : x ∈ L := span_transfer R _ _ sub
    (fun g hg => subset_span ⟨0, g, hg, by simp⟩) hx
  unfold L at hh
  clear hx
  induction hh using Submodule.span_induction with
  | mem x h =>
    obtain ⟨n, g, hg, rfl⟩ := h
    cases n with
    | ofNat n =>
      refine ⟨_, ?_, 0, zero_mem _, add_zero _⟩
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact (span (plus R t) G).smul_mem (⟨_, pow_mem (plus_mem R t) n⟩ : plus R t) (subset_span hg)
    | negSucc n =>
      refine ⟨0, zero_mem _, _, ?_, zero_add _⟩
      rw [zpow_negSucc, ← inv_pow]
      exact (span (plus R t⁻¹) G).smul_mem (⟨_, pow_mem (plus_mem R t⁻¹) (n+1)⟩ : plus R t⁻¹)
        (subset_span hg)
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, add_zero _⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h1
    obtain ⟨c, hc, d, hd, rfl⟩ := h2
    exact ⟨a+c, add_mem ha hc, b+d, add_mem hb hd, add_add_add_comm _ _ _ _⟩
  | smul r x _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨r.val*a, (span (plus R t) G).smul_mem (⟨_, plus_le R t r.property⟩ : plus R t) ha,
      r.val*b, (span (plus R t⁻¹) G).smul_mem (⟨_, plus_le R t⁻¹ r.property⟩ : plus R t⁻¹) hb,
      (mul_add r.val a b).symm⟩

lemma sum_fg (R : Subalgebra k K) [IsNoetherianRing R] (x y : T → K)
    (hx : (span R (Set.range x)).FG) (hy : (span R (Set.range y)).FG) :
    (span R (Set.range fun a => x a - y a)).FG := by
  apply (hx.sup hy).of_le
  apply span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact sub_mem (Submodule.mem_sup_left (subset_span (Set.mem_range_self a)))
    (Submodule.mem_sup_right (subset_span (Set.mem_range_self a)))

/-- One family `c` makes every `x i - c` bounded over `R` and the chart `A i`. -/
def Solved (A : ι → Subalgebra k K) (R : Subalgebra k K) (x : ι → T → K) : Prop :=
  ∃ c : T → K, ∀ i, (span (R ⊔ A i : Subalgebra k K) (Set.range fun l => x i l - c l)).FG

variable (A : ι → Subalgebra k K) (ha : ∀ i, (A i).FG)
  (h : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      ∃ i, (A i).toSubring ≤ V.toSubring)
  (R : Subalgebra k K) (hr : R.FG) (x : ι → T → K)

include ha h hr in
/-- Simultaneous primitives over `R[t]` and `R[t⁻¹]` give simultaneous primitives over `R`. -/
theorem solve_descent {t : K} (ht : t ≠ 0) (hp : Solved A (plus R t) x)
    (hm : Solved A (plus R t⁻¹) x) : Solved A R x := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨m, hm⟩ := hm
  let B := plus R t ⊔ plus R t⁻¹
  have hb : B.FG := (plus_fg hr t).sup (plus_fg hr t⁻¹)
  have hg : (span B (Set.range fun a => p a - m a)).FG := by
    apply relative_bounded A ha h B hb
    intro i
    have := isNoetherianRing_of_fg (hb.sup (ha i))
    have e : (fun a => p a - m a) = (fun a => x i a - m a - (x i a - p a)) := by
      funext a; abel
    rw [e]
    exact sum_fg _ (fun a => x i a - m a) (fun a => x i a - p a)
      (enlarge_fg (sup_le_sup_right le_sup_right _) (hm i))
      (enlarge_fg (sup_le_sup_right le_sup_left _) (hp i))
  obtain ⟨G, hG⟩ := hg
  have hh (a : T) : p a - m a ∈ span B (G : Set K) := by
    rw [hG]; exact subset_span (Set.mem_range_self a)
  choose b hb' c hc e using fun a => laurent R t ht G _ (hh a)
  refine ⟨fun a => p a - b a, fun i => ?_⟩
  have := isNoetherianRing_of_fg (hr.sup (ha i))
  apply fg_descent _ ht
  · rw [show R ⊔ A i ⊔ Algebra.adjoin k {t} = plus R t ⊔ A i from sup_right_comm ..]
    let S := plus R t ⊔ A i
    have := isNoetherianRing_of_fg ((plus_fg hr t).sup (ha i))
    apply ((hp i).sup (fg_span (R := S) G.finite_toSet)).of_le
    apply span_le.mpr
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [← sub_add]
    exact add_mem (Submodule.mem_sup_left (subset_span (Set.mem_range_self a)))
      (Submodule.mem_sup_right (enlarge (le_sup_left : plus R t ≤ S) (hb' a)))
  · rw [show R ⊔ A i ⊔ Algebra.adjoin k {t⁻¹} = plus R t⁻¹ ⊔ A i from sup_right_comm ..]
    let S := plus R t⁻¹ ⊔ A i
    have := isNoetherianRing_of_fg ((plus_fg hr t⁻¹).sup (ha i))
    apply ((hm i).sup (fg_span (R := S) G.finite_toSet)).of_le
    apply span_le.mpr
    rintro _ ⟨a, rfl⟩
    have eq : p a - b a = m a + c a := by
      have h' := e a
      rw [eq_sub_iff_add_eq] at h'
      rw [← h']; abel
    dsimp only
    rw [eq, ← sub_sub]
    exact sub_mem (Submodule.mem_sup_left (subset_span (Set.mem_range_self a)))
      (Submodule.mem_sup_right (enlarge (le_sup_left : plus R t⁻¹ ≤ S) (hc a)))

lemma common_denominator (V : ValuationSubring K) (M : ι → Submodule R K)
    (y : ι → K) (hy : ∀ i, y i ∈ sat R (M i) V) :
    ∃ d : R, d.val ≠ 0 ∧ d.val⁻¹ ∈ V ∧ ∀ i, d.val * y i ∈ M i := by
  classical
  let _ := Fintype.ofFinite ι
  choose a ha' hb' hc' using hy
  have ev : (∏ i, a i).val = ∏ i, (a i).val := map_prod R.val _ _
  refine ⟨∏ i, a i, ?_, ?_, ?_⟩
  · rw [ev]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => ha' i)
  · rw [ev, ← Finset.prod_inv_distrib]
    exact prod_mem (fun i _ => hb' i)
  · intro i
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (M i).smul_mem _ (hc' i)

/-- A common translation into all the `M i` exists if one exists at every valuation ring
containing `R`. -/
lemma glue_values (M : ι → Submodule R K) (y : ι → K)
    (H : ∀ V : ValuationSubring K, R.toSubring ≤ V.toSubring →
      ∃ c : K, ∀ i, y i - c ∈ sat R (M i) V) : ∃ c : K, ∀ i, y i - c ∈ M i := by
  let I : Ideal R.toSubring := {
    carrier := {a | ∃ c : K, ∀ i, a.val * y i - c ∈ M i}
    zero_mem' := ⟨0, fun i => by simp⟩
    add_mem' := by
      rintro a b ⟨c, hc⟩ ⟨d, hd⟩
      refine ⟨c+d, fun i => ?_⟩
      change (a.val+b.val)*y i - (c+d) ∈ M i
      rw [add_mul, add_sub_add_comm]; exact (M i).add_mem (hc i) (hd i)
    smul_mem' := by
      rintro a b ⟨c, hc⟩
      refine ⟨a.val*c, fun i => ?_⟩
      change a.val*b.val*y i - a.val*c ∈ M i
      rw [mul_assoc, ← mul_sub]
      exact (M i).smul_mem (⟨_, a.property⟩ : R) (hc i) }
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨V, hV, hv⟩ := Ideal.image_subset_nonunits_valuationSubring I hn
    obtain ⟨c, hc⟩ := H V hV
    obtain ⟨d, hd, hd', hm⟩ := common_denominator R V M (fun i => y i - c) hc
    have hmem : (⟨d.val, d.property⟩ : R.toSubring) ∈ I :=
      ⟨d.val*c, fun i => by change d.val*y i - d.val*c ∈ M i; rw [← mul_sub]; exact hm i⟩
    have hu : d.val ∈ V.nonunits := hv ⟨_, hmem, rfl⟩
    exact (V.mem_nonunits_iff_or.mp hu).elim hd (fun h' => h' hd')
  have hone : (1 : R.toSubring) ∈ I := by rw [hI]; trivial
  obtain ⟨c, hc⟩ := hone
  exact ⟨c, fun i => by simpa using (show (1:K) * y i - c ∈ M i from hc i)⟩

/-- The span of `G` over the chart `A i` and `R`, as an `R`-module. -/
def based (i : ι) (G : Set K) : Submodule R K where
  carrier := span (R ⊔ A i : Subalgebra k K) G
  zero_mem' := zero_mem _
  add_mem' := fun ha hb => add_mem ha hb
  smul_mem' := fun a _ hx => (span (R ⊔ A i : Subalgebra k K) G).smul_mem
    (⟨a.val, (le_sup_left : R ≤ R ⊔ A i) a.property⟩ : ↥(R ⊔ A i)) hx

omit [Finite ι] in
lemma sat_stable (G : Set K) (i : ι) (V : ValuationSubring K) :
    R ⊔ A i ≤ stabilizer R (sat R (based A R i G) V) := by
  rintro b hb y ⟨d, hd, hv, hm⟩
  refine ⟨d, hd, hv, ?_⟩
  rw [mul_left_comm]
  exact (span (R ⊔ A i : Subalgebra k K) G).smul_mem (⟨b, hb⟩ : ↥(R ⊔ A i)) hm

include ha h hr in
lemma solve_aux (H : ∀ i j, (span (A i ⊔ A j : Subalgebra k K)
      (Set.range fun l => x i l - x j l)).FG)
    (D : Finset K)
    (det : ∀ i (V : ValuationSubring K), (A i).toSubring ≤ V.toSubring →
      ∀ C : Subalgebra k K, R ≤ C → (∀ a ∈ D, a ∈ V → a ∈ C) →
        (∀ a : K, a ∈ V → a⁻¹ ∈ R → a ∈ C) → A i ≤ C) : Solved A R x := by
  classical
  induction D using Finset.induction_on generalizing R with
  | empty =>
    choose G hG using H
    let E := ⋃ i, ⋃ j, (G i j : Set K)
    have he : E.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => (G i j).finite_toSet
    have aux (l : T) : ∃ c : K, ∀ i, x i l - c ∈ based A R i E := by
      apply glue_values R _ (fun i => x i l)
      intro V hV
      obtain ⟨j, hj⟩ := h V (fun c => hV (R.algebraMap_mem c))
      refine ⟨x j l, fun i => ?_⟩
      have hi := sat_stable A R E i V
      have hj' := det j V hj _ (le_sup_left.trans hi) (by simp) (fun a => sat_inv _ _ _)
      have hx : x i l - x j l ∈ span (A i ⊔ A j : Subalgebra k K) (G i j : Set K) := by
        rw [hG]; exact subset_span (Set.mem_range_self l)
      refine span_transfer R _ _ (sup_le (le_sup_right.trans hi) hj') ?_ hx
      intro y hy
      have hy' : y ∈ based A R i E := subset_span (Set.mem_iUnion.mpr
        ⟨i, Set.mem_iUnion.mpr ⟨j, hy⟩⟩)
      exact ⟨1, one_ne_zero, by simp, by simpa using hy'⟩
    choose c hc using aux
    refine ⟨c, fun i => ?_⟩
    have := isNoetherianRing_of_fg (hr.sup (ha i))
    exact (fg_span he).of_le (span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hc l i))
  | @insert t D _ ih =>
    have step (S : Subalgebra k K) (hf : S.FG) (hl : R ≤ S) (hs : t ∈ S ∨ t⁻¹ ∈ S) :
        Solved A S x := by
      apply ih S hf
      intro i V hV C hC hd hi
      refine det i V hV C (hl.trans hC) ?_ (fun a hv he => hi a hv (hl he))
      intro a hx hv
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hs.elim (fun ht => hC ht) (hi _ hv)
      · exact hd _ hx hv
    by_cases ht : t = 0
    · exact step R hr le_rfl (.inl (ht.symm ▸ R.zero_mem))
    exact solve_descent A ha h R hr x ht
      (step _ (plus_fg hr t) (plus_le R t) (.inl (plus_mem R t)))
      (step _ (plus_fg hr t⁻¹) (plus_le R t⁻¹) (.inr (plus_mem R t⁻¹)))

include ha h in
/-- Families whose pairwise differences are bounded on overlaps are bounded on every chart after
subtracting one common family. -/
theorem solve (H : ∀ i j, (span (A i ⊔ A j : Subalgebra k K)
      (Set.range fun l => x i l - x j l)).FG) :
    ∃ c : T → K, ∀ i, (span (A i) (Set.range fun l => x i l - c l)).FG := by
  classical
  choose D hd hd' using fun i => Subalgebra.fg_def.mp (ha i)
  let E := Set.finite_iUnion hd
  have hs : Solved A ⊥ x := by
    apply solve_aux A ha h _ (Subalgebra.fg_def.mpr ⟨∅, Set.finite_empty, Algebra.adjoin_empty k K⟩)
      x H E.toFinset
    intro i V hi C _ hc _
    rw [← hd']
    refine Algebra.adjoin_le (fun y h' => hc y (E.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h'⟩)) ?_)
    apply hi
    change y ∈ A i
    rw [← hd']; exact Algebra.subset_adjoin h'
  obtain ⟨c, hc⟩ := hs
  refine ⟨c, fun i => ?_⟩
  have := isNoetherianRing_of_fg (ha i)
  exact enlarge_fg (sup_le bot_le le_rfl) (hc i)

end Weak
end MathlibExt.AlgebraicGeometry.ChartFiniteness

namespace MathlibExt.AlgebraicGeometry.ChartFiniteness
open Submodule
variable {k A M : Type} [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] [IsNoetherian A M]

omit [IsNoetherian A M] in
/-- To bound the image of a space modulo `J` it suffices to bound its trace on cyclic prime
submodules of the further quotients. -/
theorem fg_mod (N : Submodule k M) (J F : Submodule A M) (hf : F.FG)
    (hN : ∀ x ∈ N, x ∈ F)
    (h : ∀ (P : Submodule A M), J ≤ P → ∀ (p : Ideal A) [p.IsPrime]
      (u : (A ⧸ p) →ₗ[A] (M ⧸ P)), Function.Injective u →
      ((N.map (P.mkQ.restrictScalars k)).comap (u.restrictScalars k)).FG) :
    (N.map (J.mkQ.restrictScalars k)).FG := by
  classical
  by_contra hn
  let bad := {P : Submodule A M | J ≤ P ∧ ¬ (N.map (P.mkQ.restrictScalars k)).FG}
  have hb : J ∈ bad := ⟨le_rfl, hn⟩
  have : Module.Finite A F := Module.Finite.iff_fg.mpr hf
  obtain ⟨_, ⟨P, ⟨hJP, hP⟩, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A F)
      ((fun P : Submodule A M => P.comap F.subtype) '' bad) ⟨_, J, hb, rfl⟩
  let W := F.map P.mkQ
  have hne : Nontrivial W := by
    by_contra! hW
    apply hP
    have eq : N.map (P.mkQ.restrictScalars k) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg Subtype.val (Subsingleton.elim (⟨P.mkQ x, x, hN x hx, rfl⟩ : W) 0)
    rw [eq]; exact fg_bot
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty A W
  obtain ⟨hpr, u', hu'⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p W).mp hp
  let u := W.subtype.comp u'
  have hu : Function.Injective u := Subtype.val_injective.comp hu'
  let Q := u.range.comap P.mkQ
  have hPQ : P ≤ Q := by
    intro x hx
    change P.mkQ x ∈ u.range
    rw [show P.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]; exact zero_mem _
  have hlt : P.comap F.subtype < Q.comap F.subtype := by
    refine lt_of_le_not_ge (comap_mono hPQ) fun e => ?_
    obtain ⟨y, hyF, hy⟩ := (u' 1).property
    have hyQ : y ∈ Q := show P.mkQ y ∈ u.range from ⟨1, hy.symm⟩
    have hyP : y ∈ P := e (show (⟨y, hyF⟩ : F) ∈ Q.comap F.subtype from hyQ)
    have h0 : P.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hyP
    exact one_ne_zero (hu (hy.symm.trans (h0.trans (map_zero _).symm)))
  have hQ : (N.map (Q.mkQ.restrictScalars k)).FG := by
    by_contra hq; exact hmax _ ⟨Q, ⟨hJP.trans hPQ, hq⟩, rfl⟩ hlt
  let v := P.mapQ Q LinearMap.id (show P ≤ Q.comap LinearMap.id from hPQ)
  apply hP
  apply fg_of_fg_map_of_fg_inf_ker (v.restrictScalars k)
  · rw [← Submodule.map_comp]
    exact hQ
  · have he : LinearMap.ker v = u.range := by
      unfold v
      rw [ker_mapQ]; exact map_comap_eq_of_surjective P.mkQ_surjective u.range
    have hfg := (h P hJP p u hu).map (u.restrictScalars k)
    rw [map_comap_eq, inf_comm] at hfg
    rw [LinearMap.ker_restrictScalars, he]
    exact hfg

/-- To bound a space inside a finite module over a noetherian algebra it suffices to bound
its trace on cyclic prime submodules of quotients. -/
theorem fg_test (N : Submodule k M)
    (h : ∀ (P : Submodule A M) (p : Ideal A) [p.IsPrime]
      (u : (A ⧸ p) →ₗ[A] (M ⧸ P)), Function.Injective u →
      ((N.map (P.mkQ.restrictScalars k)).comap (u.restrictScalars k)).FG) : N.FG := by
  refine fg_of_fg_map_injective ((⊥ : Submodule A M).mkQ.restrictScalars k) ?_
    (fg_mod N ⊥ ⊤ (IsNoetherian.noetherian _) (fun _ _ => mem_top) fun P _ => h P)
  exact LinearMap.ker_eq_bot.mp (by rw [LinearMap.ker_restrictScalars, ker_mkQ]; rfl)

omit [IsNoetherianRing A] in
/-- A relation in a span contains only finitely many inputs. -/
theorem finite_generators {T : Type} (v : T → M) :
    ∃ s : Finset T, ∀ i, v i ∈ span A (v '' (s : Set T)) := by
  classical
  let F (s : Finset T) := span A (v '' (s : Set T))
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A M)
    (Set.range F) (Set.range_nonempty _)
  refine ⟨s, fun i => ?_⟩
  have hle : F s ≤ F (insert i s) := span_mono (Set.image_mono (Finset.coe_subset.mpr
    (Finset.subset_insert _ _)))
  have he : F (insert i s) ≤ F s := by
    by_contra hn
    exact hs _ (Set.mem_range_self (insert i s)) (lt_of_le_not_ge hle hn)
  exact he (subset_span (Set.mem_image_of_mem v (show i ∈ (↑(insert i s) : Set T) from
    Finset.mem_insert_self _ _)))

end MathlibExt.AlgebraicGeometry.ChartFiniteness

namespace MathlibExt.AlgebraicGeometry.ChartFiniteness
open _root_.AlgebraicGeometry CategoryTheory Opposite IsLocalRing
variable {Y : Scheme.{0}} {A B : Y.Opens} {k K : Type} [Field k] [Field K]

/-- The value at a point `p` of a section over an open containing `p`. -/
abbrev obs {R : Type} [CommRing R] (p : Spec (.of R) ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ A) :
    Γ(Y, A) ⟶ CommRingCat.of R := p.appLE A ⊤ h ≫ (Scheme.ΓSpecIso _).hom

lemma obs_res {R : Type} [CommRing R] (p : Spec (.of R) ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ A)
    (e : A ≤ B) (h' : ⊤ ≤ p ⁻¹ᵁ B) : Y.presheaf.map (homOfLE e).op ≫ obs p h = obs p h' := by
  unfold obs
  rw [Scheme.Hom.map_appLE_assoc]

lemma obs_spec {R : Type} [CommRing R] (p : Spec (.of R) ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ A)
    (a : IsAffineOpen A) : Spec.map (obs p h) ≫ a.fromSpec = p := by
  unfold obs
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec p a (isAffineOpen_top _),
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

lemma obs_change {R S : Type} [CommRing R] [CommRing S] (p : Spec (.of R) ⟶ Y)
    (h : ⊤ ≤ p ⁻¹ᵁ A) (a : IsAffineOpen A) (g : R →+* S)
    (q : Spec (.of S) ⟶ Y) (w : Spec.map (CommRingCat.ofHom g) ≫ p = q)
    (h' : ⊤ ≤ q ⁻¹ᵁ A) : obs q h' = obs p h ≫ CommRingCat.ofHom g := by
  apply Spec.map_injective
  rw [← cancel_mono a.fromSpec, obs_spec _ _ a, Spec.map_comp, Category.assoc, obs_spec _ _ a, w]

/-- The point of an affine open with a given evaluation homomorphism. -/
def point (a : IsAffineOpen A) (g : Γ(Y, A) →+* K) := Spec.map (CommRingCat.ofHom g) ≫ a.fromSpec

lemma point_mem (a : IsAffineOpen A) (g : Γ(Y, A) →+* K) : ⊤ ≤ point a g ⁻¹ᵁ A := by
  simp [point]

lemma obs_point (a : IsAffineOpen A) (g : Γ(Y, A) →+* K) :
    obs (point a g) (point_mem a g) = CommRingCat.ofHom g := by
  apply Spec.map_injective
  rw [← cancel_mono a.fromSpec, obs_spec _ _ a]
  rfl

lemma obs_ne_zero (p : Spec (.of K) ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ A) (t : Γ(Y, A))
    (hx : p (closedPoint K) ∈ Y.basicOpen t) : (obs p h).hom t ≠ 0 := by
  have he : obs p h = Y.presheaf.germ A _ (h (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens)
      from trivial)) ≫ Scheme.stalkClosedPointTo p := by
    exact (Scheme.germ_stalkClosedPointTo p A (h (show closedPoint K ∈
      (⊤ : (Spec (.of K)).Opens) from trivial))).symm
  rw [he]
  have hu := (Y.mem_basicOpen t _ (Y.basicOpen_le t hx)).mp hx
  exact (hu.map (Scheme.stalkClosedPointTo p).hom).ne_zero

variable (f : Y ⟶ Spec (.of k))
/-- The structure homomorphism from `k` to the sections over `A`. -/
abbrev scalar (A : Y.Opens) : k →+* Γ(Y, A) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ A (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom

lemma obs_over (p : Spec (.of K) ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ A) :
    Spec.map (CommRingCat.ofHom ((obs p h).hom.comp (scalar f A))) = p ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso _).inv ≫ f.appLE _ _ _ ≫ p.appLE _ _ _ ≫
    (Scheme.ΓSpecIso _).hom) = _
  rw [Scheme.Hom.appLE_comp_appLE_assoc, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
    ← IsAffineOpen.fromSpec_top]
  exact obs_spec (p ≫ f) (by simp) (isAffineOpen_top _)

/-- Over a proper scheme every valuation ring of a point is centred on some point of the scheme. -/
lemma obs_val [IsProper f] (p : Spec (.of K) ⟶ Y) (g : k →+* K)
    (hp : Spec.map (CommRingCat.ofHom g) = p ≫ f) (V : ValuationSubring K)
    (hv : ∀ c : k, g c ∈ V) : ∃ x : Y, ∀ (A : Y.Opens), IsAffineOpen A → x ∈ A →
      ∃ h : ⊤ ≤ p ⁻¹ᵁ A, ∀ t, (obs p h).hom t ∈ V := by
  have H : ValuativeCriterion.Existence f := by
    have h := (show UniversallyClosed f from inferInstance)
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let b := Spec.map (CommRingCat.ofHom (g.codRestrict V hv))
  let S : ValuativeCommSq f := {
    R := V
    K := K
    i₁ := p
    i₂ := b
    commSq := ⟨by rw [← hp]; unfold b; rw [← Spec.map_comp]; rfl⟩ }
  have := H S
  let q : Spec (.of V) ⟶ Y := S.commSq.lift
  have w : Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ q = p := S.commSq.fac_left
  refine ⟨q (closedPoint V), fun A a hx => ?_⟩
  have hq : ⊤ ≤ q ⁻¹ᵁ A := (Scheme.preimage_eq_top_of_closedPoint_mem q hx).ge
  have h : ⊤ ≤ p ⁻¹ᵁ A := by
    rw [← w]; exact fun x _ => hq (show _ ∈ (⊤ : (Spec (.of V)).Opens) from trivial)
  refine ⟨h, fun t => ?_⟩
  rw [obs_change q hq a (algebraMap V K) p w h]
  exact ((obs q hq).hom t).property

open Scheme.Modules Submodule

/-- Restriction of sections of a module to a smaller open. -/
abbrev rr (M : Y.Modules) {D : Y.Opens} (h : D ≤ A) : Γ(M, A) →+ Γ(M, D) :=
  (M.presheaf.map (homOfLE h).op).hom
/-- Restriction of functions to a smaller open. -/
abbrev ro {D : Y.Opens} (h : D ≤ A) : Γ(Y, A) →+* Γ(Y, D) :=
  (Y.presheaf.map (homOfLE h).op).hom

lemma rr_comp (M : Y.Modules) {D : Y.Opens} (i : A ≤ B) (j : D ≤ A) (y : Γ(M, B)) :
    rr M j (rr M i y) = rr M (j.trans i) y :=
  ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE i).op (homOfLE j).op).symm y

lemma rr_smul (M : Y.Modules) (i : A ≤ B) (a : Γ(Y, B)) (y : Γ(M, B)) :
    rr M i (a • y) = ro i a • rr M i y := M.map_smul _ _ _

lemma frame_noeth (M : Y.Modules) {s : Γ(M, A)} (hs : IsFrameOn s A)
    [IsNoetherianRing Γ(Y, A)] : IsNoetherian Γ(Y, A) Γ(M, A) := by
  let l := LinearMap.toSpanSingleton Γ(Y, A) Γ(M, A) (rr M le_rfl s)
  exact isNoetherian_of_surjective l (LinearMap.range_eq_top.mpr (hs le_rfl le_rfl).2)

lemma frame_kill (M : Y.Modules) (ha : IsAffineOpen A) {s : Γ(M, A)} (hs : IsFrameOn s A)
    (g : Γ(Y, A)) {y : Γ(M, A)} (hy : rr M (Y.basicOpen_le g) y = 0) :
    ∃ n : ℕ, g ^ n • y = 0 := by
  have := ha.isLocalization_basicOpen g
  obtain ⟨a, ha'⟩ := (hs le_rfl le_rfl).2 y
  change a • rr M le_rfl s = y at ha'
  rw [← ha', rr_smul, rr_comp] at hy
  have h0 : algebraMap Γ(Y, A) Γ(Y, Y.basicOpen g) a = 0 := by
    apply (hs (Y.basicOpen_le g) (Y.basicOpen_le g)).1
    exact hy.trans (zero_smul _ _).symm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).mp h0
  refine ⟨n, ?_⟩
  change g ^ n * a = 0 at hn
  rw [← ha', ← mul_smul, hn, zero_smul]

lemma finite_type_scalar [IsProper f] (ha : IsAffineOpen A) : (scalar f A).FiniteType := by
  apply RingHom.finiteType_respectsIso.2
    (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
  exact f.finiteType_appLE (isAffineOpen_top _) ha _

lemma noeth [IsProper f] (ha : IsAffineOpen A) : IsNoetherianRing Γ(Y, A) := by
  let _ := (scalar f A).toAlgebra
  have : Algebra.FiniteType k Γ(Y, A) := RingHom.finiteType_algebraMap.mp (finite_type_scalar f ha)
  exact Algebra.FiniteType.isNoetherianRing k _

lemma eval_res {D : Y.Opens} (p : Spec (.of K) ⟶ Y) (hd : ⊤ ≤ p ⁻¹ᵁ D)
    (h : ⊤ ≤ p ⁻¹ᵁ A) (e : D ≤ A) (a : Γ(Y, A)) :
    (obs p hd).hom (ro e a) = (obs p h).hom a :=
  ConcreteCategory.congr_hom (obs_res p hd e h) a

/-- Membership of values in `N` transfers from sections on `B` to a cyclic subquotient on `A`. -/
lemma transport (M : Y.Modules) (ha : IsAffineOpen A) {s : Γ(M, A)} (hs : IsFrameOn s A)
    (P : Submodule Γ(Y, A) Γ(M, A)) (I : Ideal Γ(Y, A))
    (u : (Γ(Y, A) ⧸ I) →ₗ[Γ(Y, A)] (Γ(M, A) ⧸ P)) (hu : Function.Injective u)
    (j : (Γ(Y, A) ⧸ I) →+* K) (p : Spec (.of K) ⟶ Y) (hA : ⊤ ≤ p ⁻¹ᵁ A)
    (hB : ⊤ ≤ p ⁻¹ᵁ B) (hj : ∀ a, (obs p hA).hom a = j (Ideal.Quotient.mk I a))
    {T : Type} (v : T → Γ(M, ⊤)) (d : T → Γ(Y, A) ⧸ I)
    (hd : ∀ t, P.mkQ (rr M le_top (v t)) = u (d t))
    {C : Subring K} (hc : ∀ b, (obs p hB).hom b ∈ C)
    (N : AddSubgroup K) (hn : ∀ a ∈ C, ∀ x ∈ N, a*x ∈ N)
    (E : Set T) (he : ∀ i ∈ E, j (d i) ∈ N) (t : T)
    (ht : rr M (le_top : B ≤ ⊤) (v t) ∈ span Γ(Y, B) ((fun l => rr M le_top (v l)) '' E)) :
    j (d t) ∈ N := by
  let x := p (closedPoint K)
  have xa : x ∈ A := hA (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
  have xb : x ∈ B := hB (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
  obtain ⟨g, gb, xg⟩ := ha.exists_basicOpen_le (V := B) ⟨x, xb⟩ xa
  let ga := Y.basicOpen_le g
  let e := (obs p hA).hom
  have gn : e g ≠ 0 := obs_ne_zero p hA g xg
  have hD : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen g := (Scheme.preimage_eq_top_of_closedPoint_mem p xg).ge
  have := ha.isLocalization_basicOpen g
  have sm (a : Γ(Y, A)) (b : Γ(Y, A) ⧸ I) : j (a • b) = e a * j b := by
    rw [hj a, ← map_mul]; rfl
  have aux (y : Γ(M, B)) (hy : y ∈ span Γ(Y, B) ((fun l => rr M le_top (v l)) '' E)) :
      ∃ (a : Γ(Y, A)) (z : Γ(M, A)) (b : Γ(Y, A) ⧸ I),
        e a ≠ 0 ∧ rr M ga z = ro ga a • rr M gb y ∧ P.mkQ z = u b ∧ j b / e a ∈ N := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l, hl, rfl⟩ := h
      exact ⟨1, rr M le_top (v l), d l, by simp, by rw [map_one, one_smul, rr_comp, rr_comp], hd l,
        by simpa using he l hl⟩
    | zero => exact ⟨1, 0, 0, by simp, by simp, by simp, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨a, z, b, na, hz, hb, hn'⟩ := h
      obtain ⟨a', z', b', na', hz', hb', hn''⟩ := h'
      refine ⟨a*a', a' • z + a • z', a' • b + a • b',
        by rw [map_mul]; exact mul_ne_zero na na', ?_, ?_, ?_⟩
      · rw [map_add, rr_smul, rr_smul, hz, hz', map_mul, map_add, smul_add, ← mul_smul, ← mul_smul,
          mul_comm (ro ga a')]
      · rw [map_add, LinearMap.map_smul, LinearMap.map_smul, hb, hb', map_add,
          LinearMap.map_smul, LinearMap.map_smul]
      · rw [map_add, sm, sm, map_mul, show (e a' * j b + e a * j b') / (e a * e a') =
            j b / e a + j b' / e a' by field_simp]
        exact N.add_mem hn' hn''
    | smul c y _ h =>
      obtain ⟨a, z, b, na, hz, hb, hn'⟩ := h
      obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) (ro gb c)
      change ro gb c * ro ga (g ^ n) = ro ga r at hr
      have er : e r = (obs p hB).hom c * e (g ^ n) := by
        have hh := congrArg (obs p hD).hom hr
        rw [map_mul, eval_res p hD hB, eval_res p hD hA, eval_res p hD hA] at hh
        exact hh.symm
      refine ⟨g ^ n * a, r • z, r • b,
        by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ gn) na, ?_, ?_, ?_⟩
      · rw [rr_smul, hz, rr_smul, map_mul, ← hr, ← mul_smul, ← mul_smul]
        congr 1; ring
      · rw [LinearMap.map_smul, hb, LinearMap.map_smul]
      · rw [sm, er, map_mul, map_pow, show ((obs p hB).hom c * e g ^ n * j b) / (e g ^ n * e a) =
            (obs p hB).hom c * (j b / e a) by field_simp]
        exact hn _ (hc _) _ hn'
  obtain ⟨a, z, b, na, hz, hb, hn'⟩ := aux _ ht
  obtain ⟨n, hn0⟩ := frame_kill M ha hs g (y := z - a • rr M le_top (v t))
    (by rw [map_sub, hz, rr_smul, rr_comp, rr_comp, sub_self])
  have hh := congrArg P.mkQ hn0
  rw [LinearMap.map_smul, map_sub, LinearMap.map_smul, hb, hd, ← LinearMap.map_smul u,
    ← map_sub u, ← LinearMap.map_smul u, map_zero] at hh
  have hq := congrArg j (hu (hh.trans (map_zero u).symm))
  rw [sm, map_sub, sm, map_zero, map_pow] at hq
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ gn))
  rw [heq, mul_comm, mul_div_cancel_right₀ _ na] at hn'
  exact hn'

lemma chart_algebra [IsProper f] [Algebra k K] (p : Spec (.of K) ⟶ Y)
    (hp : Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ≫ f)
    (a : IsAffineOpen A) (h : ⊤ ≤ p ⁻¹ᵁ A) :
    ∃ C : Subalgebra k K, C.FG ∧ ∀ x : K, x ∈ C ↔ ∃ b, (obs p h).hom b = x := by
  let _ := (scalar f A).toAlgebra
  have hft : Algebra.FiniteType k Γ(Y, A) :=
    RingHom.finiteType_algebraMap.mp (finite_type_scalar f a)
  let e : Γ(Y, A) →ₐ[k] K := {
    __ := (obs p h).hom
    commutes' := fun b => ConcreteCategory.congr_hom
      (Spec.map_injective ((obs_over f p h).trans hp.symm)) b }
  exact ⟨e.range, by rw [← Algebra.map_top]; exact hft.out.map e, fun _ => Iff.rfl⟩

variable {ι : Type} [Finite ι] (M : Y.Modules) (U : ι → Y.Opens)

open CategoryTheory.Limits hiding span
lemma separated [IsProper f] : Y.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from f]
  infer_instance

lemma extend_point (p : Spec (.of K) ⟶ Y) (hA : ⊤ ≤ p ⁻¹ᵁ A) (ha : IsAffineOpen A)
    (V : ValuationSubring K) (hV : ∀ b, (obs p hA).hom b ∈ V) :
    ∃ q : Spec (.of V) ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ q = p ∧
       ⊤ ≤ q ⁻¹ᵁ A := by
  let u := (obs p hA).hom.codRestrict V hV
  refine ⟨Spec.map (CommRingCat.ofHom u) ≫ ha.fromSpec, ?_, by simp⟩
  rw [← Category.assoc, ← Spec.map_comp]; exact obs_spec p hA ha

lemma same_extension [Y.IsSeparated] (V : ValuationSubring K) {a b : Spec (.of V) ⟶ Y}
    (h : Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ b) : a = b := by
  let S : ValuativeCommSq (terminal.from Y) := {
    R := V
    K := K
    i₁ := Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ a
    i₂ := terminal.from _
    commSq := ⟨terminal.hom_ext _ _⟩ }
  have : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l : S.commSq.LiftStruct := ⟨a, rfl, terminal.hom_ext _ _⟩
  let r : S.commSq.LiftStruct := ⟨b, h.symm, terminal.hom_ext _ _⟩
  exact congrArg (fun s : S.commSq.LiftStruct => s.l) (Subsingleton.elim l r)

lemma common_valuation [Y.IsSeparated] (p : Spec (.of K) ⟶ Y)
    (hA : ⊤ ≤ p ⁻¹ᵁ A) (hB : ⊤ ≤ p ⁻¹ᵁ B) (hAB : ⊤ ≤ p ⁻¹ᵁ (A ⊓ B))
    (ha : IsAffineOpen A) (hb : IsAffineOpen B) (V : ValuationSubring K)
    (vA : ∀ b, (obs p hA).hom b ∈ V) (vB : ∀ b, (obs p hB).hom b ∈ V) :
    ∀ b, (obs p hAB).hom b ∈ V := by
  obtain ⟨a, wa, ea⟩ := extend_point p hA ha V vA
  obtain ⟨b, wb, eb⟩ := extend_point p hB hb V vB
  have h := same_extension V (wa.trans wb.symm)
  subst b
  have e : ⊤ ≤ a ⁻¹ᵁ (A ⊓ B) := by rw [Scheme.Hom.preimage_inf]; exact le_inf ea eb
  intro r
  rw [obs_change a e (ha.inf hb) (algebraMap V K) p wa hAB]
  exact ((obs a e).hom r).property

lemma integral_of_val [Algebra k K] (C : Subalgebra k K) {x : K}
    (h : ∀ V : ValuationSubring K, C.toSubring ≤ V.toSubring → x ∈ V) : IsIntegral C x := by
  have he : Subring.closure (C.toSubring : Set K) = C.toSubring := Subring.closure_eq _
  have hi := iInf_valuationSubring_superset (s := (C.toSubring : Set K))
  rw [he] at hi
  have hx : x ∈ (integralClosure C.toSubring K).toSubring := by
    rw [← hi, Subring.mem_iInf]
    exact fun V => h V.val V.property
  exact hx

/-- The values at `p` of the functions on `A ⊓ B` lie in a finite algebra over any subalgebra
containing the values of the functions on `A` and on `B`. -/
lemma overlap_finite [IsProper f] [Algebra k K] (p : Spec (.of K) ⟶ Y)
    (hp : Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ≫ f)
    (hA : ⊤ ≤ p ⁻¹ᵁ A) (hB : ⊤ ≤ p ⁻¹ᵁ B) (hAB : ⊤ ≤ p ⁻¹ᵁ (A ⊓ B))
    (ha : IsAffineOpen A) (hb : IsAffineOpen B)
    (C : Subalgebra k K) (ca : ∀ b, (obs p hA).hom b ∈ C) (cb : ∀ b, (obs p hB).hom b ∈ C) :
    ∃ D : Subalgebra C K, D.toSubmodule.FG ∧ ∀ b, (obs p hAB).hom b ∈ D := by
  have := separated f
  obtain ⟨E, he, hE⟩ := chart_algebra f p hp (ha.inf hb) hAB
  obtain ⟨s, hs, hse⟩ := Subalgebra.fg_def.mp he
  have hi (x : K) (hxs : x ∈ s) : IsIntegral C x := by
    have hx : x ∈ E := hse ▸ (Algebra.subset_adjoin hxs : x ∈ Algebra.adjoin k s)
    obtain ⟨b, rfl⟩ := (hE x).mp hx
    apply integral_of_val
    intro V hV
    exact common_valuation p hA hB hAB ha hb V (fun c => hV (ca c)) (fun c => hV (cb c)) b
  refine ⟨Algebra.adjoin C s, fg_adjoin_of_finite hs hi, fun b => ?_⟩
  have hx := (hE _).mpr ⟨b, rfl⟩
  rw [← hse] at hx
  exact Algebra.adjoin_le (S := (Algebra.adjoin C s).restrictScalars k) Algebra.subset_adjoin hx

lemma both {p : Spec (.of K) ⟶ Y} (ha : ⊤ ≤ p ⁻¹ᵁ A) (hb : ⊤ ≤ p ⁻¹ᵁ B) :
    ⊤ ≤ p ⁻¹ᵁ (A ⊓ B) := by rw [Scheme.Hom.preimage_inf]; exact le_inf ha hb

/-- The set `X` lies in a finitely generated module over the functions near `p`. -/
def localFG (p : Spec (.of K) ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ A) (X : Set K) :=
  ∃ G : Set K, G.Finite ∧ X ⊆ (span (obs p h).hom.range G : Set K)

lemma small_overlap [IsProper f] [Algebra k K] (p : Spec (.of K) ⟶ Y)
    (hp : Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ≫ f)
    (hA : ⊤ ≤ p ⁻¹ᵁ A) (hB : ⊤ ≤ p ⁻¹ᵁ B) (ha : IsAffineOpen A) (hb : IsAffineOpen B)
    (C : Subalgebra k K) (hf : C.FG)
    (ca : ∀ b, (obs p hA).hom b ∈ C) (cb : ∀ b, (obs p hB).hom b ∈ C)
    (X : Set K) (hx : localFG p (both hA hB) X) : (span C X).FG := by
  have := isNoetherianRing_of_fg hf
  obtain ⟨D, hd, hD⟩ := overlap_finite f p hp hA hB (both hA hB) ha hb C ca cb
  obtain ⟨G, hg, hx⟩ := hx
  let L := D.toSubmodule * span C G
  refine (hd.mul (fg_span hg)).of_le (span_le.mpr fun x h => ?_)
  suffices aux : ∀ y ∈ span (obs p (both hA hB)).hom.range G, y ∈ L from aux x (hx h)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    have : (1:K) * y ∈ D.toSubmodule * span C G :=
      Submodule.mul_mem_mul (M := D.toSubmodule) (N := span C G) D.one_mem (subset_span h)
    rw [one_mul] at this; exact this
  | zero => exact L.zero_mem
  | add y z _ _ a b => exact L.add_mem a b
  | smul c y _ h =>
    obtain ⟨b, hb⟩ := c.property
    have hc : c.val ∈ D.toSubmodule := hb ▸ hD b
    change c.val * y ∈ L
    have aux : D.toSubmodule * L ≤ L := by
      unfold L
      rw [← mul_assoc]
      have hDD : D.toSubmodule * D.toSubmodule ≤ D.toSubmodule :=
        Submodule.mul_le.mpr fun x hx y hy => D.mul_mem hx hy
      gcongr
    exact aux (Submodule.mul_mem_mul hc h)

/-- A uniformly chart-bounded 1-coboundary of rational functions admits primitives bounded
on all the charts at the same time. -/
theorem rational_bounds [IsProper f] [Algebra k K] (p : Spec (.of K) ⟶ Y)
    (hp : Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ≫ f)
    (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i)) {T : Type}
    (x : ι → T → K) (H : ∀ i j (a : ⊤ ≤ p ⁻¹ᵁ U i) (b : ⊤ ≤ p ⁻¹ᵁ U j),
      localFG p (both a b) (Set.range fun l => x i l - x j l)) :
    ∃ c : T → K, ∀ i (a : ⊤ ≤ p ⁻¹ᵁ U i), localFG p a (Set.range fun l => x i l - c l) := by
  classical
  let J := {i : ι // ⊤ ≤ p ⁻¹ᵁ U i}
  choose C hc hc' using fun i : J => chart_algebra f p hp (ha i.val) i.property
  have cover (V : ValuationSubring K) (hV : ∀ b : k, algebraMap k K b ∈ V) :
      ∃ i, (C i).toSubring ≤ V.toSubring := by
    obtain ⟨y, hy⟩ := obs_val f p (algebraMap k K) hp V hV
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU (show y ∈ (⊤ : Y.Opens) from trivial))
    obtain ⟨a, hv⟩ := hy (U i) (ha i) hi
    refine ⟨⟨i, a⟩, fun z hz => ?_⟩
    obtain ⟨b, rfl⟩ := (hc' ⟨i, a⟩ z).mp hz
    exact hv b
  have sizes (i j : J) : (span (C i ⊔ C j : Subalgebra k K)
      (Set.range fun l => x i.val l - x j.val l)).FG := by
    refine small_overlap f p hp i.property j.property (ha i.val) (ha j.val) _ ((hc i).sup (hc j))
        (fun b => ?_) (fun b => ?_) _ (H i.val j.val i.property j.property)
    · exact (le_sup_left : C i ≤ C i ⊔ C j) ((hc' i _).mpr ⟨b, rfl⟩)
    · exact (le_sup_right : C j ≤ C i ⊔ C j) ((hc' j _).mpr ⟨b, rfl⟩)
  obtain ⟨c, hc0⟩ := solve C hc cover (fun i => x i.val) sizes
  refine ⟨c, fun i a => ?_⟩
  let l : J := ⟨i, a⟩
  obtain ⟨G, hG⟩ := hc0 l
  refine ⟨G, G.finite_toSet, fun z hz => ?_⟩
  have he : (obs p a).hom.range = (C l).toSubring := Subring.ext fun y => (hc' l y).symm
  rw [he]
  change z ∈ span (C l) (G : Set K)
  rw [hG]; exact subset_span hz

/-- The values of global sections in a cyclic subquotient on `A` have finite-dimensional span. -/
lemma finite_trace [IsProper f] (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(M, U i), IsFrameOn s (U i))
    (a : IsAffineOpen A) {s : Γ(M, A)} (hs : IsFrameOn s A)
    (P : Submodule Γ(Y, A) Γ(M, A)) (I : Ideal Γ(Y, A))
    (u : (Γ(Y, A) ⧸ I) →ₗ[Γ(Y, A)] (Γ(M, A) ⧸ P)) (hu : Function.Injective u)
    [Algebra k K] (j : (Γ(Y, A) ⧸ I) →+* K)
    (hj : ∀ b, j (Ideal.Quotient.mk I (scalar f A b)) = algebraMap k K b)
    {T : Type} (v : T → Γ(M, ⊤)) (d : T → Γ(Y, A) ⧸ I)
    (hd : ∀ t, P.mkQ (rr M le_top (v t)) = u (d t)) :
    (span k (Set.range fun t => j (d t))).FG := by
  classical
  let g := j.comp (Ideal.Quotient.mk I)
  let p := point a g
  have hA : ⊤ ≤ p ⁻¹ᵁ A := point_mem a g
  have ho : ∀ b, (obs p hA).hom b = j (Ideal.Quotient.mk I b) :=
    fun b => ConcreteCategory.congr_hom (obs_point a g) b
  have hp : Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ≫ f := by
    have hh : (obs p hA).hom.comp (scalar f A) = algebraMap k K :=
      RingHom.ext fun b => (ho _).trans (hj b)
    exact hh ▸ obs_over f p hA
  let J := {i : ι // ⊤ ≤ p ⁻¹ᵁ U i}
  choose C hc hc' using fun i : J => chart_algebra f p hp (ha i.val) i.property
  have gen (i : J) : ∃ D : Finset T, ∀ t, rr M (le_top : U i.val ≤ ⊤) (v t) ∈
      span Γ(Y, U i.val) ((fun l => rr M le_top (v l)) '' (D : Set T)) := by
    have := noeth f (ha i.val)
    obtain ⟨s', hs'⟩ := ht i.val
    have := frame_noeth M hs'
    exact finite_generators (A := Γ(Y, U i.val)) (fun t => rr M le_top (v t))
  choose D hD using gen
  let G (i : J) := (fun l => j (d l)) '' (D i : Set T)
  apply bounded C hc _ G (fun i => (D i).finite_toSet.image _)
  intro V hV
  obtain ⟨x, hx⟩ := obs_val f p (algebraMap k K) hp V hV
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU (show x ∈ (⊤ : Y.Opens) from trivial))
  obtain ⟨h, hv⟩ := hx (U i) (ha i) hi
  let l : J := ⟨i, h⟩
  refine ⟨l, fun y hy => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := (hc' l y).mp hy
    exact hv b
  · rintro _ ⟨t, rfl⟩
    let N := span (C l) (G l)
    exact transport M a hs P I u hu j p hA h ho v d hd (C := (C l).toSubring)
      (fun b => (hc' l _).mpr ⟨b, rfl⟩) N.toAddSubgroup (fun z hz _ hy =>
        N.smul_mem (⟨z, hz⟩ : C l) hy) (D l : Set T)
      (fun q hq => subset_span (Set.mem_image_of_mem (fun r => j (d r)) hq)) t (hD l t)

open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- The sections over `A` as a `k`-vector space. -/
abbrev secRes (A : Y.Opens) : ModuleCat k :=
  (ModuleCat.restrictScalars (scalar f A)).obj (M.val.obj (.op A))

/-- Restriction of global sections to `A`, as a `k`-linear map. -/
def restrictLin (A : Y.Opens) : (sectionsFunctor f).obj M →ₗ[k] secRes f M A where
  toFun := fun x => rr M le_top x
  map_add' := map_add _
  map_smul' := fun c x => rr_smul M le_top (globalScalarMap f c) x

/-- The restrictions of the global sections to `U i` form a finite-dimensional space. -/
lemma finite_restriction [IsProper f] (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(M, U i), IsFrameOn s (U i)) (i : ι) :
    (LinearMap.range (restrictLin f M (U i))).FG := by
  let A := U i
  let _ := (scalar f A).toAlgebra
  let _ : Module k Γ(M, A) := Module.compHom Γ(M, A) (scalar f A)
  have : IsScalarTower k Γ(Y, A) Γ(M, A) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have := noeth f (ha i)
  obtain ⟨s, hs⟩ := ht i
  have := frame_noeth M hs
  let N : Submodule k Γ(M, A) := LinearMap.range (restrictLin f M A)
  apply fg_test (A := Γ(Y, A)) N
  intro P I hp u hu
  let W := (N.map (P.mkQ.restrictScalars k)).comap (u.restrictScalars k)
  let K := FractionRing (Γ(Y, A) ⧸ I)
  let j := IsScalarTower.toAlgHom k (Γ(Y, A) ⧸ I) K
  have aux (b : W) : ∃ v : Γ(M, ⊤), P.mkQ (rr M le_top v) = u b.val := by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := b.property
    exact ⟨v, hv⟩
  choose v hv using aux
  have hb := finite_trace f M U hU ha ht (ha i) hs P I u hu j.toRingHom
    (fun c => j.commutes c) v (fun b : W => b.val) hv
  refine fg_of_fg_map_injective j.toLinearMap (IsFractionRing.injective (Γ(Y, A) ⧸ I) K) ?_
  refine hb.of_le ?_
  rintro _ ⟨b, hb', rfl⟩
  exact subset_span ⟨⟨b, hb'⟩, rfl⟩

lemma finite_global [IsProper f] (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(M, U i), IsFrameOn s (U i)) :
    FiniteDimensional k ((sectionsFunctor f).obj M) := by
  classical
  let T (i : ι) := restrictLin f M (U i)
  have hf (i : ι) : Module.Finite k (T i).range :=
    Module.Finite.iff_fg.mpr (finite_restriction f M U hU ha ht i)
  let l := LinearMap.pi fun i => (T i).rangeRestrict
  apply Module.Finite.of_injective l
  intro x y he
  apply TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab Y.carrier)
    U ⊤ (fun _ => homOfLE le_top) hU
  exact fun i => congrArg Subtype.val (congrFun he i)

/-- The degree-zero cohomology of a module framed on a finite affine cover is
finite-dimensional. -/
theorem finite_h0 [IsProper f] (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(M, U i), IsFrameOn s (U i)) :
    FiniteDimensional k (cohomology f M 0) := by
  have := finite_global f M U hU ha ht
  let e := ((sectionsFunctor f).rightDerivedZeroIsoSelf.app M).toLinearEquiv
  exact Module.Finite.of_injective e.toLinearMap e.injective

variable {H : Type} [Field H] (q : Spec (.of H) ⟶ Y) (hq : ⊤ ≤ q ⁻¹ᵁ A)

lemma finite_subset [IsProper f] [Algebra k H]
    (h : Spec.map (CommRingCat.ofHom (algebraMap k H)) = q ≫ f)
    (ha : IsAffineOpen A) {T : Type} (z : T → H) (hz : localFG q hq (Set.range z)) :
    ∃ s : Finset T, ∀ i, z i ∈ span (obs q hq).hom.range (z '' (s : Set T)) := by
  classical
  obtain ⟨C, hc, hC⟩ := chart_algebra f q h ha hq
  have he : (obs q hq).hom.range = C.toSubring := Subring.ext fun y => (hC y).symm
  obtain ⟨G, hg, hz⟩ := hz
  rw [he] at hz ⊢
  let F := span C G
  have := isNoetherianRing_of_fg hc
  have hf : Module.Finite C F := Module.Finite.iff_fg.mpr (fg_span hg)
  let v : T → F := fun i => ⟨z i, hz (Set.mem_range_self _)⟩
  obtain ⟨s, hs⟩ := finite_generators (A := C) v
  refine ⟨s, fun i => ?_⟩
  have hh := Submodule.mem_map_of_mem (f := F.subtype) (hs i)
  rw [Submodule.map_span, Set.image_image] at hh
  exact hh

/-- Specialization of a rational relation through a subquotient, after clearing denominators. -/
lemma transport_mod (ha : IsAffineOpen A) [Module Γ(Y, A) H]
    (hact : ∀ (a : Γ(Y, A)) (x : H), a • x = (obs q hq).hom a * x)
    (P : Submodule Γ(Y, A) H) (I : Ideal Γ(Y, A))
    (u : (Γ(Y, A) ⧸ I) →ₗ[Γ(Y, A)] (H ⧸ P)) (hu : Function.Injective u)
    (j : (Γ(Y, A) ⧸ I) →+* K) (p : Spec (.of K) ⟶ Y) (hA : ⊤ ≤ p ⁻¹ᵁ A)
    (hB : ⊤ ≤ p ⁻¹ᵁ B) (hj : ∀ a, (obs p hA).hom a = j (Ideal.Quotient.mk I a))
    (g : Γ(Y, A)) (gb : Y.basicOpen g ≤ B) (gp : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen g)
    (gq : ⊤ ≤ q ⁻¹ᵁ Y.basicOpen g) (qb : ⊤ ≤ q ⁻¹ᵁ B)
    {T : Type} (v z : T → H) (d : T → Γ(Y, A) ⧸ I)
    (hd : ∀ t, P.mkQ (v t) = u (d t)) (hv : ∀ t, ∃ n : ℕ, g^n • (v t - z t) ∈ P)
    {C : Subring K} (hc : ∀ b, (obs p hB).hom b ∈ C)
    (N : AddSubgroup K) (hn : ∀ a ∈ C, ∀ x ∈ N, a*x ∈ N)
    (E : Set T) (he : ∀ i ∈ E, j (d i) ∈ N) (t : T)
    (ht : z t ∈ span (obs q qb).hom.range (z '' E)) : j (d t) ∈ N := by
  let e := (obs p hA).hom
  have gn : e g ≠ 0 := obs_ne_zero p hA g
    (gp (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial))
  have := ha.isLocalization_basicOpen g
  have sm (a : Γ(Y, A)) (b : Γ(Y, A) ⧸ I) : j (a • b) = e a * j b := by
    rw [hj a, ← map_mul]; rfl
  have eq (l : T) : ∃ n : ℕ, g^n • P.mkQ (z l) = u (g^n • d l) := by
    obtain ⟨n, hn⟩ := hv l
    have hh : P.mkQ (g^n • (v l - z l)) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hn
    rw [LinearMap.map_smul, map_sub, smul_sub, hd, sub_eq_zero] at hh
    exact ⟨n, hh.symm.trans (LinearMap.map_smul u _ _).symm⟩
  have aux (y : H) (hy : y ∈ span (obs q qb).hom.range (z '' E)) :
      ∃ (a : Γ(Y, A)) (b : Γ(Y, A) ⧸ I), e a ≠ 0 ∧ a • P.mkQ y = u b ∧ j b / e a ∈ N := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l, hl, rfl⟩ := h
      obtain ⟨n, hn0⟩ := eq l
      refine ⟨g^n, g^n • d l, by rw [map_pow]; exact pow_ne_zero _ gn, hn0, ?_⟩
      rw [sm, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ gn)]
      exact he l hl
    | zero => exact ⟨1, 0, by simp, by simp, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨a, b, na, hb, hn'⟩ := h
      obtain ⟨a', b', na', hb', hn''⟩ := h'
      refine ⟨a*a', a' • b + a • b', by rw [map_mul]; exact mul_ne_zero na na', ?_, ?_⟩
      · rw [map_add, smul_add, mul_smul, mul_smul, smul_comm a a' (P.mkQ y), hb, hb', map_add,
          LinearMap.map_smul, LinearMap.map_smul]
      · rw [map_add, sm, sm, map_mul, show (e a' * j b + e a * j b') / (e a * e a') =
            j b / e a + j b' / e a' by field_simp]
        exact N.add_mem hn' hn''
    | smul c y _ h =>
      obtain ⟨a, b, na, hb, hn'⟩ := h
      obtain ⟨w, hw⟩ := c.property
      obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) (ro gb w)
      change ro gb w * ro (Y.basicOpen_le g) (g ^ n) = ro (Y.basicOpen_le g) r at hr
      have er : e r = (obs p hB).hom w * e (g ^ n) := by
        have hh := congrArg (obs p gp).hom hr
        rw [map_mul, eval_res p gp hB, eval_res p gp hA, eval_res p gp hA] at hh
        exact hh.symm
      have er' : (obs q hq).hom r = c.val * (obs q hq).hom (g ^ n) := by
        have hh := congrArg (obs q gq).hom hr
        rw [map_mul, eval_res q gq qb, eval_res q gq hq, eval_res q gq hq, hw] at hh
        exact hh.symm
      have heq : g ^ n • (c • y) = r • y := by
        change g ^ n • (c.val*y) = r • y
        rw [hact, hact, er', mul_assoc, mul_left_comm]
      refine ⟨g ^ n * a, r • b,
        by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ gn) na, ?_, ?_⟩
      · rw [mul_comm, mul_smul, ← LinearMap.map_smul, heq, LinearMap.map_smul, smul_comm,
          hb, LinearMap.map_smul]
      · rw [sm, er, map_mul, map_pow, show ((obs p hB).hom w * e g ^ n * j b) / (e g ^ n * e a) =
            (obs p hB).hom w * (j b / e a) by field_simp]
        exact hn _ (hc _) _ hn'
  obtain ⟨a, b, na, hb, hn'⟩ := aux _ ht
  obtain ⟨n, heq⟩ := eq t
  have e' : a • (g^n • d t) = g^n • b := by
    apply hu
    rw [LinearMap.map_smul, ← heq, smul_comm, hb, LinearMap.map_smul]
  have e'' := congrArg j e'
  rw [sm, sm, sm, map_pow, mul_left_comm] at e''
  rw [← mul_left_cancel₀ (pow_ne_zero _ gn) e'', mul_div_cancel_left₀ _ na] at hn'
  exact hn'

lemma obs_basic (p : Spec (.of K) ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ A) (a : Γ(Y, A)) :
    p (closedPoint K) ∈ Y.basicOpen a ↔ (obs p h).hom a ≠ 0 := by
  have eh : obs p h = Y.presheaf.germ A _ (h (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens)
      from trivial)) ≫ Scheme.stalkClosedPointTo p :=
    (Scheme.germ_stalkClosedPointTo p A (h (show closedPoint K ∈
      (⊤ : (Spec (.of K)).Opens) from trivial))).symm
  rw [Y.mem_basicOpen _ _ (h (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)), eh]
  exact (isUnit_map_iff (Scheme.stalkClosedPointTo p).hom _).symm.trans isUnit_iff_ne_zero

lemma obs_algebra [Algebra k H]
    (h : Spec.map (CommRingCat.ofHom (algebraMap k H)) = q ≫ f)
    (c : k) : (obs q hq).hom (scalar f A c) = algebraMap k H c :=
  ConcreteCategory.congr_hom (Spec.map_injective ((obs_over f q hq).trans h.symm)) c

lemma power_congruent [Algebra k H] {T : Type} (x y : T → H)
    (J : Submodule k H) (hj : ∀ a z, z ∈ J → (obs q hq).hom a * z ∈ J)
    (g : Γ(Y, A)) (hc : ∀ t, ∃ n : ℕ, (obs q hq).hom (g^n) * (x t - y t) ∈ J)
    {z : H} (hz : z ∈ span k (Set.range x)) : ∃ w ∈ span k (Set.range y),
      ∃ n : ℕ, (obs q hq).hom (g^n) * (z-w) ∈ J := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨t, rfl⟩ := h
    exact ⟨y t, subset_span (Set.mem_range_self t), hc t⟩
  | zero => exact ⟨0, zero_mem _, 0, by simp⟩
  | add z z' _ _ h h' =>
    obtain ⟨w, hw, n, hn⟩ := h
    obtain ⟨w', hw', n', hn'⟩ := h'
    refine ⟨w+w', add_mem hw hw', n+n', ?_⟩
    rw [add_sub_add_comm, pow_add, map_mul, mul_add, mul_assoc, mul_assoc,
      mul_left_comm ((obs q hq).hom (g^n)) _ (z-w)]
    exact add_mem (hj _ _ hn) (hj _ _ hn')
  | smul c z _ h =>
    obtain ⟨w, hw, n, hn⟩ := h
    exact ⟨c • w, Submodule.smul_mem _ _ hw, n,
      by rw [← smul_sub, mul_smul_comm]; exact J.smul_mem _ hn⟩

lemma ker_cover {R : Type} [CommRing R] [Module R H] (act : R →+* H)
    (he : ∀ a : R, ∀ z : H, a • z = act a * z)
    (P : Submodule R H) (I : Ideal R) [I.IsPrime]
    (u : (R ⧸ I) →ₗ[R] (H ⧸ P)) (hu : Function.Injective u)
    (a : R) (ha : act a = 0) : Ideal.Quotient.mk I a = 0 := by
  have hz : ∀ b : H ⧸ P, a • b = 0 := by
    intro b
    obtain ⟨z, rfl⟩ := P.mkQ_surjective b
    rw [← LinearMap.map_smul, he, ha, zero_mul, map_zero]
  apply hu
  rw [map_zero, show Ideal.Quotient.mk I a = a • (1 : R ⧸ I) from (mul_one _).symm,
    LinearMap.map_smul, hz]

/-- The values in a cyclic subquotient of a family bounded on every chart have finite-dimensional
span. -/
lemma trace_mod [IsProper f] [Algebra k H] [Module Γ(Y, A) H]
    (hact : ∀ (a : Γ(Y, A)) (x : H), a • x = (obs q hq).hom a * x)
    (hOver : Spec.map (CommRingCat.ofHom (algebraMap k H)) = q ≫ f)
    (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i)) (a : IsAffineOpen A)
    (P : Submodule Γ(Y, A) H) (I : Ideal Γ(Y, A)) [I.IsPrime]
    (u : (Γ(Y, A) ⧸ I) →ₗ[Γ(Y, A)] (H ⧸ P)) (hu : Function.Injective u)
    [Algebra k K] (j : (Γ(Y, A) ⧸ I) →+* K)
    (hj : ∀ b, j (Ideal.Quotient.mk I (scalar f A b)) = algebraMap k K b)
    {T : Type} (v : T → H) (d : T → Γ(Y, A) ⧸ I) (hd : ∀ t, P.mkQ (v t) = u (d t))
    (X : ι → Set H) (hX : ∀ i (h : ⊤ ≤ q ⁻¹ᵁ U i), localFG q h (X i))
    (hc : ∀ i (g : Γ(Y, A)), Y.basicOpen g ≤ U i → ⊤ ≤ q ⁻¹ᵁ Y.basicOpen g →
      ∀ t, ∃ z ∈ X i, ∃ n : ℕ, g ^ n • (v t - z) ∈ P) :
    (span k (Set.range fun t => j (d t))).FG := by
  classical
  let p := point a (j.comp (Ideal.Quotient.mk I))
  have hA : ⊤ ≤ p ⁻¹ᵁ A := point_mem _ _
  have ho : ∀ b, (obs p hA).hom b = j (Ideal.Quotient.mk I b) :=
    fun b => ConcreteCategory.congr_hom (obs_point a _) b
  have hp : Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ≫ f := by
    have hh : (obs p hA).hom.comp (scalar f A) = algebraMap k K :=
      RingHom.ext fun b => (ho _).trans (hj b)
    exact hh ▸ obs_over f p hA
  let J := {i : ι // ⊤ ≤ p ⁻¹ᵁ U i}
  choose C hC hC' using fun i : J => chart_algebra f p hp (ha i.val) i.property
  have gen (i : J) : ∃ s : Finset T, ∀ t,
      j (d t) ∈ span (C i) ((fun l => j (d l)) '' (s : Set T)) := by
    let r := p (closedPoint K)
    have hr : r ∈ A := hA (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
    have hr' : r ∈ U i.val :=
      i.property (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
    obtain ⟨g, gb, hg⟩ := a.exists_basicOpen_le (V := U i.val) ⟨r, hr'⟩ hr
    have gp := (Scheme.preimage_eq_top_of_closedPoint_mem p hg).ge
    have hng : (obs q hq).hom g ≠ 0 := by
      intro h0
      apply obs_ne_zero p hA g hg
      rw [ho, ker_cover _ hact P I u hu g h0, map_zero]
    have gq := (Scheme.preimage_eq_top_of_closedPoint_mem q ((obs_basic q hq g).mpr hng)).ge
    have qb : ⊤ ≤ q ⁻¹ᵁ U i.val := fun y hy => gb (gq hy)
    choose z hz hv using hc i.val g gb gq
    obtain ⟨G, hG, hG'⟩ := hX i.val qb
    obtain ⟨s, hs⟩ := finite_subset f q qb hOver (ha i.val) z
      ⟨G, hG, Set.Subset.trans (Set.range_subset_iff.mpr hz) hG'⟩
    refine ⟨s, fun t => ?_⟩
    let N := span (C i) ((fun l => j (d l)) '' (s : Set T))
    exact transport_mod q hq a hact P I u hu j p hA i.property ho g gb gp gq qb v z d hd hv
      (C := (C i).toSubring) (fun b => (hC' i _).mpr ⟨b, rfl⟩) N.toAddSubgroup
      (fun b hb _ hy => N.smul_mem (⟨b, hb⟩ : C i) hy) (s : Set T)
      (fun l hl => subset_span (Set.mem_image_of_mem _ hl)) t (hs t)
  choose E hE using gen
  apply bounded C hC _ (fun i => (fun l => j (d l)) '' (E i : Set T))
    (fun i => (E i).finite_toSet.image _)
  intro V hV
  obtain ⟨x, hx⟩ := obs_val f p (algebraMap k K) hp V hV
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU (show x ∈ (⊤ : Y.Opens) from trivial))
  obtain ⟨h, hv⟩ := hx (U i) (ha i) hi
  let l : J := ⟨i, h⟩
  refine ⟨l, fun y hy => ?_, Set.range_subset_iff.mpr (hE l)⟩
  obtain ⟨b, rfl⟩ := (hC' l y).mp hy
  exact hv b

/-- The span of a family bounded on every chart is finite-dimensional modulo `J`, if its members on
different charts agree modulo `J` after clearing denominators. -/
lemma finite_mod [IsProper f] [Algebra k H]
    (hOver : Spec.map (CommRingCat.ofHom (algebraMap k H)) = q ≫ f)
    (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i)) {T : Type}
    (y : ι → T → H) (hy : ∀ i (h : ⊤ ≤ q ⁻¹ᵁ U i), localFG q h (Set.range (y i)))
    (i : ι) (hi : ⊤ ≤ q ⁻¹ᵁ U i) (J : Submodule k H)
    (hJ : ∀ a z, z ∈ J → (obs q hi).hom a * z ∈ J)
    (hc : ∀ j (g : Γ(Y, U i)), Y.basicOpen g ≤ U j → ⊤ ≤ q ⁻¹ᵁ Y.basicOpen g →
      ∀ t, ∃ n : ℕ, (obs q hi).hom (g^n) * (y i t - y j t) ∈ J) :
    ((span k (Set.range (y i))).map J.mkQ).FG := by
  classical
  let A := U i
  let _ := (scalar f A).toAlgebra
  let _ : Module Γ(Y, A) H := Module.compHom H (obs q hi).hom
  have hact (a : Γ(Y, A)) (x : H) : a • x = (obs q hi).hom a * x := rfl
  have : IsScalarTower k Γ(Y, A) H := IsScalarTower.of_algebraMap_smul (fun c x => by
    change (obs q hi).hom (scalar f A c) * x = c • x
    rw [obs_algebra f q hi hOver, Algebra.smul_def])
  have := noeth f (ha i)
  let B : Submodule Γ(Y, A) H := {
    carrier := J
    zero_mem' := J.zero_mem
    add_mem' := fun h h' => J.add_mem h h'
    smul_mem' := fun a z hz => hJ a z hz }
  obtain ⟨G, hG, hg⟩ := hy i hi
  let F := span Γ(Y, A) G
  have hF : ∀ x ∈ span k (Set.range (y i)), x ∈ F := by
    apply (show span k (Set.range (y i)) ≤ F.restrictScalars k from span_le.mpr ?_)
    intro x hx
    have hx' : x ∈ span (obs q hi).hom.range G := hg hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h => exact (subset_span h : x ∈ F)
    | zero => exact F.zero_mem
    | add x y _ _ h h' => exact F.add_mem h h'
    | smul r x _ h =>
      obtain ⟨b, hb⟩ := r.property
      change r.val * x ∈ F
      rw [← hb]; exact F.smul_mem b h
  suffices ((span k (Set.range (y i))).map (B.mkQ.restrictScalars k)).FG from this
  refine fg_mod _ B F (fg_span hG) hF ?_
  intro P hP I hI u hu
  let W := ((span k (Set.range (y i))).map (P.mkQ.restrictScalars k)).comap (u.restrictScalars k)
  let K := FractionRing (Γ(Y, A) ⧸ I)
  let j := IsScalarTower.toAlgHom k (Γ(Y, A) ⧸ I) K
  have aux (b : W) : ∃ z ∈ span k (Set.range (y i)), P.mkQ z = u b.val := b.property
  choose v hv hv' using aux
  let X (l : ι) : Set H := span k (Set.range (y l))
  have hX (l : ι) (h : ⊤ ≤ q ⁻¹ᵁ U l) : localFG q h (X l) := by
    obtain ⟨S, hS, hs⟩ := hy l h
    let N := span (obs q h).hom.range S
    refine ⟨S, hS, fun x hx => ?_⟩
    change x ∈ span k (Set.range (y l)) at hx
    induction hx using Submodule.span_induction with
    | mem x h => exact hs h
    | zero => exact N.zero_mem
    | add x y _ _ h h' => exact N.add_mem h h'
    | smul c x _ h' =>
      rw [Algebra.smul_def, ← obs_algebra f q h hOver c]
      exact N.smul_mem (⟨_, scalar f (U l) c, rfl⟩ : (obs q h).hom.range) h'
  have hb := trace_mod f U q hi hact hOver hU ha (ha i) P I u hu j.toRingHom
    (fun c => j.commutes c) v (fun b : W => b.val) hv' X hX (by
      intro l g hg hq t
      obtain ⟨w, hw, n, hn⟩ := power_congruent q hi (y i) (y l) J hJ g (hc l g hg hq) (hv t)
      exact ⟨w, hw, n, hP hn⟩)
  refine fg_of_fg_map_injective j.toLinearMap (IsFractionRing.injective (Γ(Y, A) ⧸ I) K) ?_
  refine hb.of_le ?_
  rintro _ ⟨b, hb', rfl⟩
  exact subset_span ⟨⟨b, hb'⟩, rfl⟩

end MathlibExt.AlgebraicGeometry.ChartFiniteness

namespace MathlibExt.AlgebraicGeometry.ChartFiniteness
open _root_.AlgebraicGeometry CategoryTheory Opposite IsLocalRing TopologicalSpace
open Scheme.Modules Submodule
variable {Y : Scheme.{0}} {A B : Y.Opens} {k K : Type} [Field k] [Field K]
section Supports
variable (M : Y.Modules) (P : Submodule Γ(Y, A) Γ(M, A)) (z : Γ(M, A))

/-- The section `z` belongs to `P` near `x`. -/
def AwayAt (x : Y) : Prop := ∃ a : Γ(Y, A), x ∈ Y.basicOpen a ∧ a • z ∈ P

/-- The section `z` belongs to `P` away from `Z`. -/
def OnSet (Z : Closeds Y) : Prop := ∀ x ∈ A, x ∉ Z → AwayAt M P z x

lemma away_mem (hz : z ∈ P) {x : Y} (hx : x ∈ A) : AwayAt M P z x :=
  ⟨1, by rwa [Y.basicOpen_one], by rwa [one_smul]⟩

lemma away_pow (a : Γ(Y, A)) {x : Y} (hx : x ∈ Y.basicOpen a) (n : ℕ) :
    x ∈ Y.basicOpen (a ^ n) := by
  cases n with
  | zero => rw [pow_zero, Y.basicOpen_one]; exact Y.basicOpen_le _ hx
  | succ n => rwa [Y.basicOpen_pow _ (Nat.succ_pos n)]

lemma away_all (ha : IsAffineOpen A) (g : Γ(Y, A))
    (h : ∀ x ∈ Y.basicOpen g, AwayAt M P z x) : ∃ n : ℕ, g ^ n • z ∈ P := by
  suffices hg : g ∈ (P.colon {z}).radical by
    obtain ⟨n, hn⟩ := hg
    exact ⟨n, mem_colon_singleton.mp hn⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨hle, hp⟩
  by_contra hg
  let x : PrimeSpectrum Γ(Y, A) := ⟨p, hp⟩
  have he (a : Γ(Y, A)) : ha.fromSpec x ∈ Y.basicOpen a ↔ a ∉ p := by
    change x ∈ ha.fromSpec ⁻¹ᵁ Y.basicOpen a ↔ _
    rw [ha.fromSpec_preimage_basicOpen]; exact PrimeSpectrum.mem_basicOpen _ _
  obtain ⟨a, ha', hz⟩ := h _ ((he g).mpr hg)
  exact (he a).mp ha' (hle (mem_colon_singleton.mpr hz))

lemma onSet_mul {Z : Closeds Y} (hz : OnSet M P z Z) (r : Γ(Y, A)) : OnSet M P (r • z) Z := by
  intro x hx h
  obtain ⟨a, ha, hh⟩ := hz x hx h
  exact ⟨a, ha, by rw [smul_comm]; exact P.smul_mem _ hh⟩

lemma onSet_add {Z : Closeds Y} {v : Γ(M, A)} (hz : OnSet M P z Z) (hv : OnSet M P v Z) :
    OnSet M P (z+v) Z := by
  intro x hx h
  obtain ⟨a, ha, hh⟩ := hz x hx h
  obtain ⟨b, hb, hb'⟩ := hv x hx h
  refine ⟨a*b, by rw [Y.basicOpen_mul]; exact ⟨ha, hb⟩, ?_⟩
  rw [smul_add, mul_smul, mul_smul, smul_comm a b z]
  exact P.add_mem (P.smul_mem _ hh) (P.smul_mem _ hb')

lemma stabilize_colon [IsNoetherianRing Γ(Y, A)] (g : Γ(Y, A)) :
    ∃ n : ℕ, ∀ m : ℕ, ∀ a : Γ(Y, A), a • (g^m • z) ∈ P → a • (g^n • z) ∈ P := by
  let I (m : ℕ) := P.colon {g^m • z}
  have hm : Monotone I := by
    intro i j hij r hr
    apply mem_colon_singleton.mpr
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [add_comm, pow_add, mul_smul, smul_comm r]
    exact P.smul_mem _ (mem_colon_singleton.mp hr)
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing Γ(Y, A)) (Set.range I) (Set.range_nonempty _)
  refine ⟨n, fun m a ha => ?_⟩
  have hi : I m ≤ I n := by
    rcases le_total m n with e|e
    · exact hm e
    · by_contra H; exact h _ (Set.mem_range_self _) (lt_of_le_not_ge (hm e) H)
  exact mem_colon_singleton.mp (hi (mem_colon_singleton.mpr ha))

lemma spread_support [IsNoetherianRing Γ(Y, A)] (ha : IsAffineOpen A) (g : Γ(Y, A))
    (Z : Closeds Y) (h : ∀ x ∈ Y.basicOpen g, x ∉ Z → AwayAt M P z x) :
    ∃ n : ℕ, OnSet M P (g ^ n • z) Z := by
  obtain ⟨n, hn⟩ := stabilize_colon M P z g
  refine ⟨n, fun x hx hxZ => ?_⟩
  obtain ⟨b, hb, hx'⟩ := ha.exists_basicOpen_le
    (V := ⟨(Z : Set Y)ᶜ, Z.isClosed.isOpen_compl⟩) ⟨x, hxZ⟩ hx
  obtain ⟨m, hm⟩ := away_all M P z ha (b*g) (by
    rw [Y.basicOpen_mul]; exact fun y hy => h y hy.2 (hb hy.1))
  rw [mul_pow, mul_smul] at hm
  exact ⟨b^m, away_pow b hx' m, hn m _ hm⟩

lemma local_frame_extend (ha : IsAffineOpen A) {s : Γ(M, A)} (hs : IsFrameOn s A)
    (g : Γ(Y, A)) (y : Γ(M, Y.basicOpen g)) :
    ∃ n : ℕ, ∃ t : Γ(M, A), rr M (Y.basicOpen_le g) t = ro (Y.basicOpen_le g) (g^n) • y := by
  have := ha.isLocalization_basicOpen g
  let i := Y.basicOpen_le g
  obtain ⟨a, he⟩ := (hs i i).2 y
  change a • rr M i s = y at he
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) a
  change a * ro i (g^n) = ro i b at hb
  refine ⟨n, b • s, ?_⟩
  rw [rr_smul, ← he, ← mul_smul, ← hb, mul_comm]

end Supports

variable {I : Type} (D : I → Y.Opens) (M : Y.Modules)
/-- A family of submodules of the sections over the opens `D i`. -/
abbrev Pieces := ∀ i, Submodule Γ(Y, D i) Γ(M, D i)

/-- Restrictions of members of the family extend to members after clearing denominators. -/
def Consistent (P : Pieces D M) : Prop :=
  ∀ i j (a : Γ(Y, D i)) (h : Y.basicOpen a ≤ D j) (y : Γ(M, D j)), y ∈ P j →
    ∃ n : ℕ, ∃ t ∈ P i, rr M (Y.basicOpen_le a) t = ro (Y.basicOpen_le a) (a^n) • rr M h y

lemma consistent_bot : Consistent D M ⊥ := by
  intro i j a h y hy
  have hy0 : y = 0 := hy
  exact ⟨0, 0, zero_mem _, by rw [hy0, map_zero, map_zero, smul_zero]⟩

lemma consistent_restrict {P : Pieces D M} (hp : Consistent D M P) {i j : I} (h : D i ≤ D j)
    {y : Γ(M, D j)} (hy : y ∈ P j) : rr M h y ∈ P i := by
  have e := Y.basicOpen_one (U := D i)
  obtain ⟨n, z, hz, he⟩ := hp i j 1 (e.le.trans h) y hy
  rw [one_pow, map_one, one_smul] at he
  have eq := congrArg (rr M e.ge) he
  rw [rr_comp, rr_comp] at eq
  have idr : rr M (le_refl (D i)) z = z := ConcreteCategory.congr_hom (M.presheaf.map_id _) z
  rw [← eq, idr]; exact hz

lemma ro_comp {C : Y.Opens} (h : A ≤ B) (e : C ≤ A) (a : Γ(Y, B)) :
    ro e (ro h a) = ro (e.trans h) a :=
  ConcreteCategory.congr_hom (Y.presheaf.map_comp (homOfLE h).op (homOfLE e).op).symm a

lemma away_of_local {P : Submodule Γ(Y, A) Γ(M, A)} (ha : IsAffineOpen A)
    {s : Γ(M, A)} (hs : IsFrameOn s A) (g : Γ(Y, A)) {x : Y} (hx : x ∈ Y.basicOpen g)
    {y z : Γ(M, A)} (hz : z ∈ P) (d : Γ(Y, Y.basicOpen g)) (n : ℕ)
    (he : ro (Y.basicOpen_le g) (g^n) • rr M (Y.basicOpen_le g) y =
      d • rr M (Y.basicOpen_le g) z) : AwayAt M P y x := by
  have := ha.isLocalization_basicOpen g
  let i := Y.basicOpen_le g
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hd⟩ := IsLocalization.surj (Submonoid.powers g) d
  change d * ro i (g^m) = ro i a at hd
  have eq : rr M i (g^(m+n) • y - a • z) = 0 := by
    rw [map_sub, rr_smul, rr_smul, pow_add, map_mul, mul_smul, he, ← mul_smul,
      mul_comm, hd, sub_self]
  obtain ⟨l, hl⟩ := frame_kill M ha hs g eq
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hl
  exact ⟨_, away_pow g hx (l+(m+n)), hl.symm ▸ P.smul_mem _ (P.smul_mem a hz)⟩

lemma away_transfer {P : Pieces D M} (hp : Consistent D M P) {i j : I}
    (ha : IsAffineOpen (D i)) {s : Γ(M, D i)} (hs : IsFrameOn s (D i))
    {x : Y} {y : Γ(M, D i)} {z : Γ(M, D j)} (hz : AwayAt M (P j) z x)
    (W : Y.Opens) (hi : W ≤ D i) (hj : W ≤ D j) (hx : x ∈ W) (c : Γ(Y, W))
    (he : rr M hi y = c • rr M hj z) : AwayAt M (P i) y x := by
  obtain ⟨b, hb, hz⟩ := hz
  obtain ⟨g, hg, hxg⟩ := ha.exists_basicOpen_le (V := W ⊓ Y.basicOpen b) ⟨x, hx, hb⟩ (hi hx)
  let a := hg.trans inf_le_left
  let l := hg.trans inf_le_right
  obtain ⟨n, t, ht, ht'⟩ := hp i j g (a.trans hj) _ hz
  have hu : IsUnit (ro (a.trans hj) b) := by
    rw [← ro_comp (Y.basicOpen_le b) l]
    exact (Y.toRingedSpace.isUnit_res_basicOpen b).map (ro l)
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp hu
  apply away_of_local M ha hs g hxg ht (ro a c * d) n
  have hy : rr M (Y.basicOpen_le g) y = ro a c • rr M (a.trans hj) z := by
    rw [← rr_comp M hi a, he, rr_smul, rr_comp]
  rw [hy, ht', rr_smul, smul_comm _ (ro _ _ : Γ(Y, Y.basicOpen g)), mul_smul,
    smul_comm d (ro _ _ : Γ(Y, Y.basicOpen g)), ← mul_smul d, mul_comm d, hd, one_smul,
    smul_comm (ro a c)]

lemma onSet_extend {P : Pieces D M} (hp : Consistent D M P) {i j : I}
    (ha : IsAffineOpen (D i)) [IsNoetherianRing Γ(Y, D i)]
    {s : Γ(M, D i)} (hs : IsFrameOn s (D i)) (g : Γ(Y, D i)) (le : Y.basicOpen g ≤ D j)
    (Z : Closeds Y) {y : Γ(M, D j)} (hy : OnSet M (P j) y Z) :
    ∃ n : ℕ, ∃ t : Γ(M, D i), OnSet M (P i) t Z ∧
      rr M (Y.basicOpen_le g) t = ro (Y.basicOpen_le g) (g^n) • rr M le y := by
  obtain ⟨n, t, he⟩ := local_frame_extend M ha hs g (rr M le y)
  obtain ⟨m, hm⟩ := spread_support M (P i) t ha g Z (fun x hx hxZ =>
    away_transfer D M hp ha hs (hy x (le hx) hxZ) _ _ _ hx _ he)
  exact ⟨m+n, g^m • t, hm, by rw [rr_smul, he, ← mul_smul, pow_add, map_mul]⟩

lemma onSet_zero {P : Pieces D M} {i : I} (ha : IsAffineOpen (D i)) {z : Γ(M, D i)}
    (hz : ∀ x ∈ D i, AwayAt M (P i) z x) : z ∈ P i := by
  obtain ⟨n, hn⟩ := away_all M (P i) z ha 1 (by rw [Y.basicOpen_one]; exact hz)
  simpa using hn

lemma minimal_support [NoetherianSpace Y] (P : Pieces D M) (hp : P ≠ ⊤) :
    ∃ Z : Closeds Y, (∃ i, ∃ z : Γ(M, D i), z ∉ P i ∧ OnSet M (P i) z Z) ∧
      ∀ Z' : Closeds Y, Z' < Z → ∀ i, ∀ z : Γ(M, D i), OnSet M (P i) z Z' → z ∈ P i := by
  have : WellFoundedLT (Closeds Y) :=
    ((noetherianSpace_tfae Y).out 1 2).mp (inferInstance : NoetherianSpace Y)
  let S := {Z : Closeds Y | ∃ i, ∃ z : Γ(M, D i), z ∉ P i ∧ OnSet M (P i) z Z}
  have hs : S.Nonempty := by
    have h : ∃ i, ∃ z : Γ(M, D i), z ∉ P i := by
      by_contra! hn
      exact hp (top_unique fun i z _ => hn i z)
    obtain ⟨i, z, hz⟩ := h
    exact ⟨⊤, i, z, hz, fun _ _ h' => (h' trivial).elim⟩
  obtain ⟨Z, hZ, hmin⟩ := wellFounded_lt.has_min S hs
  exact ⟨Z, hZ, fun Z' hle i z hz => by
    by_contra hn; exact hmin Z' ⟨i, z, hn, hz⟩ hle⟩

variable {D M}

lemma prime_section {P : Submodule Γ(Y, A) Γ(M, A)} [IsNoetherianRing Γ(Y, A)]
    (Z : Closeds Y) (z : Γ(M, A)) (hz : z ∉ P) (h : OnSet M P z Z) :
    ∃ s : Γ(M, A), OnSet M P s Z ∧ (P.colon {s}).IsPrime := by
  let F := span Γ(Y, A) {P.mkQ z}
  have hn : P.mkQ z ≠ 0 := fun e => hz ((Submodule.Quotient.mk_eq_zero P).mp e)
  have : Nontrivial F := ⟨⟨⟨P.mkQ z, subset_span (Set.mem_singleton _)⟩, 0,
    fun e => hn (congrArg Subtype.val e)⟩⟩
  obtain ⟨J, hJ⟩ := associatedPrimes.nonempty Γ(Y, A) F
  obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp hJ
  obtain ⟨c, hc⟩ := mem_span_singleton.mp x.property
  refine ⟨c • z, onSet_mul M P z h c, ?_⟩
  have e : P.colon {c • z} = J := by
    rw [hx]
    ext a
    rw [mem_colon_singleton, mem_colon_singleton, Submodule.mem_bot, Subtype.ext_iff]
    change a • c • z ∈ P ↔ a • x.val = 0
    rw [← hc, ← LinearMap.map_smul, ← LinearMap.map_smul]
    exact (Submodule.Quotient.mk_eq_zero P).symm
  rwa [e]

/-- A section `v` outside the family `P` and supported on a closed set `Z`, with a point `p` generic
in `Z` such that evaluation at `p` has kernel the annihilator of `v` modulo `P`. -/
structure Layer (D : I → Y.Opens) (M : Y.Modules) (P : Pieces D M) (K : Type) [Field K] where
  Z : Closeds Y
  a : I
  v : Γ(M, D a)
  onZ : OnSet M (P a) v Z
  p : Spec (.of K) ⟶ Y
  ha : ⊤ ≤ p ⁻¹ᵁ D a
  ann : ∀ b, b • v ∈ P a ↔ (obs p ha).hom b = 0
  inside : p (closedPoint K) ∈ Z
  generic : ∀ W : Y.Opens, p (closedPoint K) ∉ W → ∀ y ∈ W, y ∉ Z
  minimal : ∀ W : Y.Opens, p (closedPoint K) ∈ W → ∀ i (z : Γ(M, D i)),
    OnSet M (P i) z Z → (∀ y ∈ W, y ∈ D i → AwayAt M (P i) z y) → z ∈ P i

/-- A family of submodules on noetherian affine charts, not consisting of all sections, has a
layer. -/
lemma anchor [NoetherianSpace Y] (P : Pieces D M) (hp : P ≠ ⊤)
    (hd : ∀ i, IsAffineOpen (D i)) (hn : ∀ i, IsNoetherianRing Γ(Y, D i)) :
    ∃ (K : Type) (_ : Field K), Nonempty (Layer D M P K) := by
  obtain ⟨Z, ⟨i, z, hz, hz'⟩, hmin⟩ := minimal_support D M P hp
  obtain ⟨s, hs, hpr⟩ := prime_section Z z hz hz'
  let J := (P i).colon {s}
  let K := FractionRing (Γ(Y, D i) ⧸ J)
  let j := algebraMap (Γ(Y, D i) ⧸ J) K
  let g := j.comp (Ideal.Quotient.mk J)
  let p := point (hd i) g
  have hi : ⊤ ≤ p ⁻¹ᵁ D i := point_mem (hd i) g
  let x := p (closedPoint K)
  have hx : x ∈ D i := hi (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
  have ann (b : Γ(Y, D i)) : b • s ∈ P i ↔ (obs p hi).hom b = 0 := by
    have e : (obs p hi).hom b = j (Ideal.Quotient.mk J b) :=
      ConcreteCategory.congr_hom (obs_point (hd i) g) b
    rw [e, map_eq_zero_iff j (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
    exact mem_colon_singleton.symm
  have xx : x ∈ Z := by
    by_contra h
    obtain ⟨a, ha, he⟩ := hs x hx h
    exact obs_ne_zero p hi a ha ((ann a).mp he)
  refine ⟨K, inferInstance, ⟨⟨Z, i, s, hs, p, hi, ann, xx, ?_, ?_⟩⟩⟩
  · intro W hxW y hy hyZ
    let C : Closeds Y := ⟨(Z : Set Y) ∩ (W : Set Y)ᶜ, Z.isClosed.inter W.2.isClosed_compl⟩
    have e : C < Z := lt_of_le_not_ge (fun _ h => h.1) (fun h => (h hyZ).2 hy)
    have hh : OnSet M (P i) s C := by
      intro w hw hwC
      by_cases hwZ : w ∈ Z
      · have hwW : w ∈ W := by by_contra h; exact hwC ⟨hwZ, h⟩
        obtain ⟨a, ha, hw'⟩ := (hd i).exists_basicOpen_le (V := W) ⟨w, hwW⟩ hw
        exact ⟨a, hw', (ann a).mpr (by by_contra h; exact hxW (ha ((obs_basic p hi a).mpr h)))⟩
      · exact hs w hw hwZ
    have h1 := (ann 1).mp (by rw [one_smul]; exact hmin C e i s hh)
    exact one_ne_zero ((map_one _).symm.trans h1)
  · intro W hxW l u hu hvan
    let C : Closeds Y := ⟨(Z : Set Y) ∩ (W : Set Y)ᶜ, Z.isClosed.inter W.2.isClosed_compl⟩
    have e : C < Z := lt_of_le_not_ge (fun _ h => h.1) (fun h => (h xx).2 hxW)
    apply hmin C e
    intro y hy hyC
    by_cases h : y ∈ W
    · exact hvan y h hy
    · exact hu y hy (fun h' => hyC ⟨h', h⟩)

namespace Layer
variable {P : Pieces D M} (L : Layer D M P K)

/-- The image of the point of the layer. -/
abbrev x : Y := L.p (closedPoint K)
/-- Evaluation at the point of the layer on its anchor chart. -/
abbrev e := (obs L.p L.ha).hom
lemma xa : L.x ∈ D L.a := L.ha (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)

/-- An open containing the image contains the point of the layer. -/
abbrev atOpen (hx : L.x ∈ A) : ⊤ ≤ L.p ⁻¹ᵁ A :=
  (Scheme.preimage_eq_top_of_closedPoint_mem L.p hx).ge
/-- Evaluation at the point of the layer. -/
abbrev val (hx : L.x ∈ A) := (obs L.p (L.atOpen hx)).hom

/-- A residue coordinate, written with denominators on the anchor chart. -/
def Rep (y : Γ(M, A)) (c : K) : Prop :=
  ∃ (a b : Γ(Y, D L.a)) (z : Γ(M, D L.a)), z ∈ P L.a ∧ L.e a ≠ 0 ∧
    L.e a * c = L.e b ∧ ∃ (W : Y.Opens) (i : W ≤ D L.a) (j : W ≤ A), L.x ∈ W ∧
      ro i a • rr M j y = rr M i (b • L.v + z)

lemma rep_res (h : A ≤ B) (hx : L.x ∈ A) {y : Γ(M, B)} {c : K} :
    L.Rep (rr M h y) c ↔ L.Rep y c := by
  constructor
  · rintro ⟨a, b, z, hz, ha, he, W, i, j, hx', hw⟩
    rw [rr_comp] at hw
    exact ⟨a, b, z, hz, ha, he, W, i, j.trans h, hx', hw⟩
  · rintro ⟨a, b, z, hz, ha, he, W, i, j, hx', hw⟩
    have hh := congrArg (rr M (inf_le_left : W ⊓ A ≤ _)) hw
    rw [rr_smul, ro_comp, rr_comp, rr_comp] at hh
    exact ⟨a, b, z, hz, ha, he, W ⊓ A, inf_le_left.trans i, inf_le_right, ⟨hx', hx⟩,
      by rw [rr_comp]; exact hh⟩

lemma rep_zero (hx : L.x ∈ A) : L.Rep (0 : Γ(M, A)) 0 := by
  exact ⟨1, 0, 0, zero_mem _, by simp, by simp, D L.a ⊓ A, inf_le_left, inf_le_right,
    ⟨L.xa, hx⟩, by simp⟩

lemma rep_add {y y' : Γ(M, A)} {c c' : K} (hy : L.Rep y c) (hy' : L.Rep y' c') :
    L.Rep (y+y') (c+c') := by
  obtain ⟨a, b, z, hz, ha, he, W, i, j, hx, hw⟩ := hy
  obtain ⟨a', b', z', hz', ha', he', W', i', j', hx', hw'⟩ := hy'
  have h := congrArg (rr M (inf_le_left : W ⊓ W' ≤ _)) hw
  have h' := congrArg (rr M (inf_le_right : W ⊓ W' ≤ _)) hw'
  rw [rr_smul, ro_comp, rr_comp, rr_comp] at h h'
  let l := (inf_le_left : W ⊓ W' ≤ _).trans i
  let m := (inf_le_left : W ⊓ W' ≤ _).trans j
  refine ⟨a*a', a'*b+a*b', a' • z+a • z', add_mem ((P _).smul_mem _ hz) ((P _).smul_mem _ hz'),
    by rw [map_mul]; exact mul_ne_zero ha ha', ?_, W ⊓ W', l, m, ⟨hx, hx'⟩, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← he, ← he']; ring
  · have eq : (a'*b+a*b') • L.v + (a' • z + a • z') =
        a' • (b • L.v + z) + a • (b' • L.v + z') := by
      rw [add_smul, mul_smul, mul_smul, smul_add, smul_add, add_add_add_comm]
    rw [eq, map_add, map_mul, smul_add, map_add, rr_smul, rr_smul, ← h, ← h', ← mul_smul,
      ← mul_smul, mul_comm (ro l a')]

lemma value_num (ha : IsAffineOpen (D L.a)) (hx : L.x ∈ A) (r : Γ(Y, A)) :
    ∃ a b : Γ(Y, D L.a), L.e a ≠ 0 ∧ L.e a * L.val hx r = L.e b ∧
      ∃ (W : Y.Opens) (i : W ≤ D L.a) (j : W ≤ A), L.x ∈ W ∧ ro i a * ro j r = ro i b := by
  obtain ⟨g, hg, hxg⟩ := ha.exists_basicOpen_le (V := A) ⟨L.x, hx⟩ L.xa
  have := ha.isLocalization_basicOpen g
  let i := Y.basicOpen_le g
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) (ro hg r)
  change ro hg r * ro i (g^n) = ro i b at hb
  rw [mul_comm] at hb
  refine ⟨g^n, b, obs_ne_zero L.p L.ha _ (away_pow g hxg n), ?_, _, i, hg, hxg, hb⟩
  have h := congrArg (L.val (A := Y.basicOpen g) hxg) hb
  rw [map_mul] at h
  change (obs L.p (L.atOpen (A := Y.basicOpen g) hxg)).hom (ro i (g^n)) * _ = _ at h
  simpa only [val, e, eval_res L.p _ L.ha, eval_res L.p _ (L.atOpen hx)] using h

lemma rep_smul (ha : IsAffineOpen (D L.a)) (hx : L.x ∈ A) (r : Γ(Y, A))
    {y : Γ(M, A)} {c : K} (hy : L.Rep y c) : L.Rep (r • y) (L.val hx r * c) := by
  obtain ⟨a, b, z, hz, ha', he, W, i, j, hx', hw⟩ := hy
  obtain ⟨q, d, hq, hd, V, l, m, hxV, hv⟩ := L.value_num ha hx r
  have h := congrArg (rr M (inf_le_left : W ⊓ V ≤ _)) hw
  have h' := congrArg (ro (inf_le_right : W ⊓ V ≤ _)) hv
  rw [rr_smul, ro_comp, rr_comp, rr_comp] at h
  rw [map_mul, ro_comp, ro_comp, ro_comp] at h'
  refine ⟨q*a, d*b, d • z, (P _).smul_mem _ hz, by rw [map_mul]; exact mul_ne_zero hq ha', ?_,
    W ⊓ V, inf_le_left.trans i, inf_le_left.trans j, ⟨hx', hxV⟩, ?_⟩
  · rw [map_mul, map_mul, ← hd, ← he]; ring
  · rw [mul_smul, ← smul_add, rr_smul, rr_smul, ← h, map_mul, ← h', ← mul_smul, ← mul_smul]
    congr 1; ring

lemma rep_iff_smul (ha : IsAffineOpen (D L.a)) (hx : L.x ∈ A) (r : Γ(Y, A))
    (hr : L.val hx r ≠ 0) {y : Γ(M, A)} {c : K} :
    L.Rep (r • y) (L.val hx r * c) ↔ L.Rep y c := by
  refine ⟨fun h => ?_, L.rep_smul ha hx r⟩
  have hx' : L.x ∈ Y.basicOpen r := (obs_basic L.p (L.atOpen hx) r).mpr hr
  let i := Y.basicOpen_le r
  have hu : IsUnit (ro i r) := Y.toRingedSpace.isUnit_res_basicOpen r
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp hu
  have e : L.val hx' b * L.val hx r = 1 := by
    rw [show L.val hx r = L.val hx' (ro i r) from (eval_res L.p _ _ i r).symm,
      ← map_mul, hb, map_one]
  have H := L.rep_smul ha hx' b ((L.rep_res i hx').mpr h)
  rw [rr_smul, ← mul_smul, hb, one_smul, ← mul_assoc, e, one_mul] at H
  exact (L.rep_res i hx').mp H

lemma rep_neg (ha : IsAffineOpen (D L.a)) (hx : L.x ∈ A)
    {y : Γ(M, A)} {c : K} (hy : L.Rep y c) : L.Rep (-y) (-c) := by
  simpa using L.rep_smul ha hx (-1) hy

lemma rep_trivial (ha : IsAffineOpen (D L.a)) {s : Γ(M, D L.a)} (hs : IsFrameOn s (D L.a))
    {c : K} (h : L.Rep (0 : Γ(M, A)) c) : c = 0 := by
  obtain ⟨a, b, z, hz, ha', he, W, i, j, hx, hw⟩ := h
  rw [map_zero, smul_zero] at hw
  obtain ⟨g, hg, hxg⟩ := ha.exists_basicOpen_le (V := W) ⟨L.x, hx⟩ L.xa
  obtain ⟨n, hn⟩ := frame_kill M ha hs g (y := b • L.v + z)
    (by rw [← rr_comp M i hg, ← hw, map_zero])
  have hmem : (g^n*b) • L.v ∈ P L.a := by
    rw [smul_add, ← mul_smul] at hn
    rw [eq_neg_of_add_eq_zero_left hn]
    exact neg_mem ((P L.a).smul_mem _ hz)
  have en := (L.ann _).mp hmem
  rw [map_mul, ← he] at en
  exact (mul_eq_zero.mp ((mul_eq_zero.mp en).resolve_left (obs_ne_zero L.p L.ha _
    (away_pow g hxg n)))).resolve_left ha'

lemma unique (ha : IsAffineOpen (D L.a)) {s : Γ(M, D L.a)} (hs : IsFrameOn s (D L.a))
    (hx : L.x ∈ A) {y : Γ(M, A)} {c d : K} (hc : L.Rep y c) (hd : L.Rep y d) : c = d := by
  have h := L.rep_add hc (L.rep_neg ha hx hd)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp (L.rep_trivial ha hs h)

lemma rep_mem (hp : Consistent D M P) (ha : IsAffineOpen (D L.a)) {i : I} (hx : L.x ∈ D i)
    {y : Γ(M, D i)} (hy : y ∈ P i) : L.Rep y 0 := by
  obtain ⟨g, hg, hxg⟩ := ha.exists_basicOpen_le (V := D i) ⟨L.x, hx⟩ L.xa
  obtain ⟨n, z, hz, he⟩ := hp L.a i g hg y hy
  exact ⟨g^n, 0, z, hz, obs_ne_zero L.p L.ha _ (away_pow g hxg n), by simp, _, Y.basicOpen_le g, hg,
    hxg, by rw [zero_smul, zero_add, he]⟩

lemma zero_of_outside {i : I} (hx : L.x ∉ D i) (ha : IsAffineOpen (D i))
    {y : Γ(M, D i)} (hy : OnSet M (P i) y L.Z) : y ∈ P i :=
  onSet_zero D M ha fun z hz => hy z hz (L.generic _ hx z hz)

lemma mem_of_zero (hp : Consistent D M P) {i : I} (ha : IsAffineOpen (D i))
    {s : Γ(M, D i)} (hs : IsFrameOn s (D i)) {y : Γ(M, D i)} (hy : OnSet M (P i) y L.Z)
    (hr : L.Rep y 0) : y ∈ P i := by
  obtain ⟨a, b, z, hz, ha', he, W, l, m, hx, hw⟩ := hr
  have hb : b • L.v ∈ P L.a := (L.ann _).mpr (by rw [← he, mul_zero])
  have hxa : L.x ∈ Y.basicOpen a := (obs_basic L.p L.ha a).mpr ha'
  let V := W ⊓ Y.basicOpen a
  let j : V ≤ W := inf_le_left
  have hu : IsUnit (ro (j.trans l) a) := by
    rw [← ro_comp (Y.basicOpen_le a) (inf_le_right : V ≤ _)]
    exact (Y.toRingedSpace.isUnit_res_basicOpen a).map (ro _)
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv'.mp hu
  have eq := congrArg (rr M j) hw
  rw [rr_smul, ro_comp, rr_comp, rr_comp] at eq
  apply L.minimal V ⟨hx, hxa⟩ i y hy
  intro w hv _
  exact away_transfer D M hp ha hs (away_mem M _ _ (add_mem hb hz) ((j.trans l) hv))
    V (j.trans m) (j.trans l) hv d (by rw [← eq, ← mul_smul, hd, one_smul])

/-- The sections supported on `Z` modulo `P` that have a residue coordinate at the point. -/
def next (ha : IsAffineOpen (D L.a)) (i : I) : Submodule Γ(Y, D i) Γ(M, D i) where
  carrier := {z | OnSet M (P i) z L.Z ∧ (L.x ∈ D i → ∃ c : K, L.Rep z c)}
  zero_mem' := ⟨fun _ hx _ => away_mem M _ _ (zero_mem _) hx, fun hx => ⟨0, L.rep_zero hx⟩⟩
  add_mem' := by
    rintro y y' ⟨a, b⟩ ⟨a', b'⟩
    refine ⟨onSet_add M _ _ a a', fun hx => ?_⟩
    obtain ⟨c, hc⟩ := b hx
    obtain ⟨c', hc'⟩ := b' hx
    exact ⟨_, L.rep_add hc hc'⟩
  smul_mem' := by
    rintro r y ⟨a, b⟩
    refine ⟨onSet_mul M _ _ a r, fun hx => ?_⟩
    obtain ⟨c, hc⟩ := b hx
    exact ⟨_, L.rep_smul ha hx r hc⟩

lemma next_gt (ha : IsAffineOpen (D L.a)) (hp : Consistent D M P) : P < L.next ha := by
  apply lt_of_le_not_ge
  · exact fun i y hy => ⟨fun _ hx _ => away_mem M _ _ hy hx, fun hx => ⟨0, L.rep_mem hp ha hx hy⟩⟩
  · intro H
    have hrep : L.Rep L.v 1 := ⟨1, 1, 0, zero_mem _, by simp, by simp, D L.a, le_rfl, le_rfl, L.xa,
      by rw [map_one, one_smul, one_smul, add_zero]⟩
    have h' : L.v ∈ P L.a := H L.a (show L.v ∈ L.next ha L.a from ⟨L.onZ, fun _ => ⟨_, hrep⟩⟩)
    have := (L.ann 1).mp (by rwa [one_smul])
    simp at this

lemma next_consistent (hp : Consistent D M P) (hd : ∀ i, IsAffineOpen (D i))
    (hn : ∀ i, IsNoetherianRing Γ(Y, D i)) (ht : ∀ i, ∃ s : Γ(M, D i), IsFrameOn s (D i)) :
    Consistent D M (L.next (hd L.a)) := by
  intro i j g le y hy
  by_cases hx : L.x ∈ Y.basicOpen g
  · obtain ⟨s, hs⟩ := ht i
    obtain ⟨n, t, ht', he⟩ := onSet_extend D M hp (hd i) hs g le L.Z hy.1
    obtain ⟨c, hc⟩ := hy.2 (le hx)
    refine ⟨n, t, ⟨ht', fun _ => ⟨L.val hx (ro (Y.basicOpen_le g) (g^n)) * c,
      (L.rep_res (Y.basicOpen_le g) hx).mp ?_⟩⟩, he⟩
    rw [he]
    exact L.rep_smul (hd _) hx _ ((L.rep_res le hx).mpr hc)
  · obtain ⟨s, hs⟩ := ht i
    obtain ⟨n, t, ht', he⟩ := onSet_extend D M hp (hd i) hs g le L.Z hy.1
    obtain ⟨m, hm⟩ := away_all M (P i) t (hd i) g (fun w hw => ht' w (Y.basicOpen_le g hw)
      (L.generic _ hx w hw))
    refine ⟨m+n, g^m • t, (L.next_gt (hd _) hp).le i hm, ?_⟩
    rw [rr_smul, he, ← mul_smul, pow_add, map_mul]

end Layer
end MathlibExt.AlgebraicGeometry.ChartFiniteness

namespace MathlibExt.AlgebraicGeometry.CechFiniteness

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Opposite CategoryTheory.Limits _root_.AlgebraicGeometry.Scheme.Modules
variable {k : Type} [Field k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k))

/-- The structure homomorphism from `k` to the sections over `U`. -/
abbrev scal (U : Y.Opens) : k →+* Γ(Y, U) :=
  (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (globalScalarMap f)

/-- The sections over `U` as a `k`-vector space. -/
abbrev sec (M : Y.Modules) (U : Y.Opens) : ModuleCat k :=
  (ModuleCat.restrictScalars (scal f U)).obj (M.val.obj (.op U))

/-- Restriction of sections as a `k`-linear map. -/
def res (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U) : sec f M U →ₗ[k] sec f M V where
  toFun x := M.presheaf.map (homOfLE h).op x
  map_add' := map_add _
  map_smul' := by
    intro a x
    change M.presheaf.map (homOfLE h).op (scal f U a • (x : Γ(M, U))) =
      scal f V a • (M.presheaf.map (homOfLE h).op x : Γ(M, V))
    exact (M.map_smul (homOfLE h) (scal f U a) x).trans <|
      congrArg (fun b : Γ(Y, V) => b • (M.presheaf.map (homOfLE h).op x : Γ(M, V)))
        (ConcreteCategory.congr_hom (Y.presheaf.map_comp
          (homOfLE (le_top : U ≤ ⊤)).op (homOfLE h).op).symm (globalScalarMap f a))

variable (L : Y.Modules) {ι : Type} (U : ι → Y.Opens)

/-- Every space mapping linearly to the one-cocycles of the cover, with only zero mapping to a
coboundary, is finite-dimensional. -/
def FiniteOne : Prop := ∀ (V : ModuleCat.{0} k)
    (z : ∀ i j, V →ₗ[k] sec f L (U i ⊓ U j)),
    (∀ x i j l (W : Y.Opens) (a : W ≤ U i) (b : W ≤ U j) (c : W ≤ U l),
      res f L (le_inf a b) (z i j x) + res f L (le_inf b c) (z j l x) =
      res f L (le_inf a c) (z i l x)) →
    (∀ x (s : ∀ i, sec f L (U i)), (∀ i j, z i j x =
      res f L inf_le_left (s i) - res f L inf_le_right (s j)) → x = 0) → FiniteDimensional k V

/-- The zero-cochains of the cover. -/
abbrev C₀ := ∀ i, sec f L (U i)
/-- The one-cochains of the cover. -/
abbrev C₁ := ∀ i j, sec f L (U i ⊓ U j)

/-- The coboundary map on zero-cochains. -/
def d₀ : C₀ f L U →ₗ[k] C₁ f L U :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (res f L inf_le_left).comp (LinearMap.proj i) -
    (res f L inf_le_right).comp (LinearMap.proj j)

/-- The one-cocycles of the cover. -/
def Z₁ : Submodule k (C₁ f L U) where
  carrier := {z | ∀ i j l (W : Y.Opens) (a : W ≤ U i) (b : W ≤ U j) (c : W ≤ U l),
    res f L (le_inf a b) (z i j) + res f L (le_inf b c) (z j l) = res f L (le_inf a c) (z i l)}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw i j l W a b c
    simp only [Pi.add_apply, map_add]
    rw [add_add_add_comm, hz i j l W a b c, hw i j l W a b c]
  smul_mem' := by
    intro r z hz i j l W a b c
    simp only [Pi.smul_apply, LinearMap.map_smul, ← smul_add, hz i j l W a b c]

section Devissage
open ChartFiniteness TopologicalSpace

/-- The members of the cover and their pairwise intersections. -/
abbrev patch : ι ⊕ (ι × ι) → Y.Opens := Sum.elim U (fun p => U p.1 ⊓ U p.2)
/-- A family of submodules on the cover and its pairwise intersections. -/
abbrev Fil := Pieces (patch U) L

/-- The one-cochains with entries in the family `P`. -/
def supported (P : Fil L U) : Submodule k (C₁ f L U) where
  carrier := {z | ∀ i j, z i j ∈ P (.inr (i, j))}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun {_ _} h h' i j => (P _).add_mem (h i j) (h' i j)
  smul_mem' := fun a _ h i j => (P (.inr (i, j))).smul_mem (scal f (U i ⊓ U j) a) (h i j)

/-- The coboundaries together with the one-cochains with entries in `P`. -/
abbrev den (P : Fil L U) := (d₀ f L U).range ⊔ supported f L U P

lemma coboundary (s : C₀ f L U) : d₀ f L U s ∈ Z₁ f L U := by
  intro i j l W a b c
  change rr L (le_inf a b) (rr L inf_le_left (s i) - rr L inf_le_right (s j)) +
    rr L (le_inf b c) (rr L inf_le_left (s j) - rr L inf_le_right (s l)) =
    rr L (le_inf a c) (rr L inf_le_left (s i) - rr L inf_le_right (s l))
  have e (t : ι) (V : Y.Opens) (h : V ≤ U t) (g : W ≤ V) :
      rr L g (rr L h (s t)) = rr L (g.trans h) (s t) := rr_comp L h g _
  simp only [map_sub, e, sub_add_sub_cancel]

lemma pass_down {P Q : Fil L U} (hPQ : P ≤ Q)
    (hQ : ((Z₁ f L U).map (den f L U Q).mkQ).FG)
    (hstep : ((Z₁ f L U ⊓ supported f L U Q).map (den f L U P).mkQ).FG) :
    ((Z₁ f L U).map (den f L U P).mkQ).FG := by
  let A := den f L U P
  let B := den f L U Q
  have hab : A ≤ B := sup_le_sup_left (show supported f L U P ≤ supported f L U Q from
    fun _ hz i j => hPQ _ (hz i j)) _
  let v := A.mapQ B LinearMap.id (show A ≤ B.comap LinearMap.id from hab)
  apply Submodule.fg_of_fg_map_of_fg_inf_ker v
  · rw [← Submodule.map_comp]; exact hQ
  · apply hstep.of_le
    rintro _ ⟨⟨z, hz, rfl⟩, hv⟩
    have hzB : z ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hv
    obtain ⟨_, ⟨s, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.mp hzB
    refine ⟨q, ⟨?_, hq⟩, ?_⟩
    · simpa using (Z₁ f L U).sub_mem hz (coboundary f L U s)
    · have he : A.mkQ (d₀ f L U s) = 0 := (Submodule.Quotient.mk_eq_zero A).mpr
        (Submodule.mem_sup_left ⟨s, rfl⟩)
      change A.mkQ q = A.mkQ _
      rw [map_add, he, zero_add]

lemma wf_pieces [Finite ι] (ha : ∀ i, IsNoetherianRing Γ(Y, patch U i))
    (ht : ∀ i, ∃ s : Γ(L, patch U i), IsFrameOn s (patch U i)) : WellFoundedGT (Fil L U) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro t
  have aux (i : ι ⊕ ι × ι) : ∃ n : ℕ, ∀ m, n ≤ m → t n i = t m i := by
    obtain ⟨s, hs⟩ := ht i
    have := isNoetherian_iff.mp (frame_noeth L hs)
    exact WellFoundedGT.monotone_chain_condition
      (⟨fun n => t n i, fun _ _ h => t.monotone h i⟩ :
        ℕ →o Submodule Γ(Y, patch U i) Γ(L, patch U i))
  choose n hn using aux
  refine ⟨Finset.univ.sup n, fun m hm => funext fun i => ?_⟩
  have h : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  exact (hn i _ h).symm.trans (hn i m (h.trans hm))

variable {L U} {P : Fil L U} {K : Type} [Field K] (B : Layer (patch U) L P K)

lemma sub_rep (ha : IsAffineOpen (patch U B.a)) {A : Y.Opens} (hx : B.x ∈ A)
    {y z : Γ(L, A)} {b c : K} (h : B.Rep y b) (h' : B.Rep z c) : B.Rep (y-z) (b-c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact B.rep_add h (B.rep_neg ha hx h')

lemma lift_cocycles (ha : IsAffineOpen (patch U B.a)) (hU : ⊤ ≤ iSup U)
    (z : C₁ f L U) (hz : z ∈ Z₁ f L U ⊓ supported f L U (B.next ha)) :
    ∃ x : ι → K, ∀ i j, B.x ∈ U i → B.x ∈ U j → B.Rep (A := U i ⊓ U j) (z i j) (x i - x j) := by
  classical
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hU (show B.x ∈ (⊤ : Y.Opens) from trivial))
  have aux (i : ι) : ∃ c : K, B.x ∈ U i → B.Rep (A := U i ⊓ U l) (z i l) c := by
    by_cases hi : B.x ∈ U i
    · obtain ⟨c, hc⟩ := (hz.2 i l).2 ⟨hi, hl⟩
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose x hx using aux
  refine ⟨x, fun i j a b => ?_⟩
  let W := (U i ⊓ U j) ⊓ U l
  have hW : B.x ∈ W := ⟨⟨a, b⟩, hl⟩
  have wi : W ≤ U i := inf_le_left.trans inf_le_left
  have wj : W ≤ U j := inf_le_left.trans inf_le_right
  have wl : W ≤ U l := inf_le_right
  apply (B.rep_res (le_inf wi wj) hW).mp
  have eq : rr L (le_inf wi wj) (z i j) + rr L (le_inf wj wl) (z j l) =
      rr L (le_inf wi wl) (z i l) := hz.1 i j l W wi wj wl
  rw [← eq_sub_iff_add_eq.mpr eq |>.symm]
  exact sub_rep B ha hW ((B.rep_res _ hW).mpr (hx i a)) ((B.rep_res _ hW).mpr (hx j b))

lemma small_rep (ha : IsAffineOpen (patch U B.a))
    (ht : ∃ s : Γ(L, patch U B.a), IsFrameOn s (patch U B.a))
    {A : Y.Opens} [IsNoetherianRing Γ(Y, A)] [IsNoetherian Γ(Y, A) Γ(L, A)] (hx : B.x ∈ A)
    {T : Type} (v : T → Γ(L, A)) (b : T → K) (h : ∀ t, B.Rep (v t) (b t)) :
    localFG B.p (B.atOpen hx) (Set.range b) := by
  classical
  obtain ⟨s, hs⟩ := ht
  obtain ⟨E, hE⟩ := finite_generators (A := Γ(Y, A)) v
  let N := Submodule.span (B.val hx).range (b '' (E : Set T))
  have aux (y : Γ(L, A)) (hy : y ∈ Submodule.span Γ(Y, A) (v '' (E : Set T))) :
      ∃ c ∈ N, B.Rep y c := by
    induction hy using Submodule.span_induction with
    | mem y h' =>
      obtain ⟨t, ht, rfl⟩ := h'
      exact ⟨b t, Submodule.subset_span (Set.mem_image_of_mem b ht), h t⟩
    | zero => exact ⟨0, N.zero_mem, B.rep_zero hx⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc, he⟩ := hy
      obtain ⟨d, hd, he'⟩ := hz
      exact ⟨c+d, N.add_mem hc hd, B.rep_add he he'⟩
    | smul r y _ hy =>
      obtain ⟨c, hc, he⟩ := hy
      exact ⟨_, N.smul_mem (⟨_, r, rfl⟩ : (B.val hx).range) hc, B.rep_smul ha hx r he⟩
  refine ⟨_, E.finite_toSet.image b, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨c, hc, he⟩ := aux _ (hE t)
  rwa [B.unique ha hs hx (h t) he]

variable [Algebra k K] (hof : Spec.map (CommRingCat.ofHom (algebraMap k K)) = B.p ≫ f)

include hof in
lemma rep_scalar (ha : IsAffineOpen (patch U B.a)) {A : Y.Opens} (hx : B.x ∈ A)
    (r : k) {y : Γ(L, A)} {b : K} (h : B.Rep y b) :
    B.Rep (A := A) (scal f A r • y) (r • b) := by
  have hh := B.rep_smul ha hx (scalar f A r) h
  have he : B.val hx (scalar f A r) = algebraMap k K r := obs_algebra f B.p (B.atOpen hx) hof r
  rw [he, ← Algebra.smul_def] at hh
  exact hh

include hof in
/-- The residue coordinates of the members of the enlarged family on `U i`. -/
def lat (ha : IsAffineOpen (patch U B.a)) (i : ι) : Submodule k K where
  carrier := {c | B.x ∈ U i → ∃ y ∈ B.next ha (.inl i), B.Rep y c}
  zero_mem' := fun hx => ⟨0, zero_mem _, B.rep_zero (A := U i) hx⟩
  add_mem' := by
    intro a b ha' hb hx
    obtain ⟨y, hy, he⟩ := ha' hx
    obtain ⟨z, hz, he'⟩ := hb hx
    exact ⟨y+z, add_mem hy hz, B.rep_add he he'⟩
  smul_mem' := by
    intro r a h hx
    obtain ⟨y, hy, he⟩ := h hx
    exact ⟨_, (B.next ha (.inl i)).smul_mem (scal f (U i) r) hy, rep_scalar f B hof ha hx r he⟩

include hof in
lemma lat_stable (ha : IsAffineOpen (patch U B.a)) (i : ι) (hx : B.x ∈ U i)
    (a : Γ(Y, U i)) (b : K) (hb : b ∈ lat f B hof ha i) :
    B.val hx a * b ∈ lat f B hof ha i := by
  intro _
  obtain ⟨y, hy, he⟩ := hb hx
  exact ⟨_, (B.next ha (.inl i)).smul_mem a hy, B.rep_smul ha hx a he⟩

include hof in
lemma lattice_bound [Finite ι] [IsProper f] (ha : IsAffineOpen (patch U B.a))
    (hc : Consistent (patch U) L (B.next ha)) (hU : ⊤ ≤ iSup U)
    (hu : ∀ i, IsAffineOpen (U i)) {T : Type}
    (z : T → C₁ f L U) (hz : ∀ t, z t ∈ supported f L U (B.next ha))
    (y : ι → T → K) (hy : ∀ i (h : ⊤ ≤ B.p ⁻¹ᵁ U i), localFG B.p h (Set.range (y i)))
    (hr : ∀ t i j, B.x ∈ U i → B.x ∈ U j → B.Rep (A := U i ⊓ U j) (z t i j) (y i t - y j t))
    (i : ι) : ((Submodule.span k (Set.range (y i))).map (lat f B hof ha i).mkQ).FG := by
  classical
  by_cases hx : B.x ∈ U i
  · refine finite_mod f U B.p hof hU hu y hy i (B.atOpen hx) _ (lat_stable f B hof ha i hx) ?_
    intro j g le hg t
    have hxg : B.x ∈ Y.basicOpen g := hg (show IsLocalRing.closedPoint K ∈
      (⊤ : (Spec (.of K)).Opens) from trivial)
    let e := le_inf (Y.basicOpen_le g) le
    obtain ⟨n, v, hv, he⟩ := hc (.inl i) (.inr (i, j)) g e (z t i j) (hz t i j)
    refine ⟨n, fun _ => ⟨v, hv, ?_⟩⟩
    apply (B.rep_res (Y.basicOpen_le g) hxg).mp
    have eq : rr L (Y.basicOpen_le g) (show Γ(L, U i) from v) =
        ro (Y.basicOpen_le g) (g^n) • rr L e (z t i j) := he
    erw [eq]
    rw [← eval_res B.p (B.atOpen hxg) (B.atOpen hx) (Y.basicOpen_le g)]
    exact B.rep_smul ha hxg _ ((B.rep_res e hxg).mpr (hr t i j hx (le hxg)))
  · have hzero : (Submodule.span k (Set.range (y i))).map (lat f B hof ha i).mkQ = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨b, _, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (fun h => (hx h).elim)
    rw [hzero]; exact Submodule.fg_bot

include hof in
lemma kernel_step (ha : IsAffineOpen (patch U B.a)) (hp : Consistent (patch U) L P)
    (hc : Consistent (patch U) L (B.next ha))
    (hd : ∀ i, IsAffineOpen (patch U i))
    (ht : ∀ i, ∃ s : Γ(L, patch U i), IsFrameOn s (patch U i))
    (z : C₁ f L U) (hz : z ∈ supported f L U (B.next ha))
    (y : ι → K) (hy : ∀ i, y i ∈ lat f B hof ha i)
    (hr : ∀ i j, B.x ∈ U i → B.x ∈ U j → B.Rep (A := U i ⊓ U j) (z i j) (y i - y j)) :
    z ∈ den f L U P := by
  classical
  have aux (i : ι) : ∃ s ∈ B.next ha (.inl i), B.x ∈ U i → B.Rep s (y i) := by
    by_cases h : B.x ∈ U i
    · obtain ⟨s, hs, he⟩ := hy i h
      exact ⟨s, hs, fun _ => he⟩
    · exact ⟨0, zero_mem _, fun h' => (h h').elim⟩
  choose s hs he using aux
  let w : C₀ f L U := fun i => s i
  refine Submodule.mem_sup.mpr ⟨_, ⟨w, rfl⟩, z - d₀ f L U w, ?_, add_sub_cancel _ _⟩
  intro i j
  let l : ι ⊕ ι × ι := .inr (i, j)
  let b := rr L (inf_le_left : U i ⊓ U j ≤ _) (s i) - rr L inf_le_right (s j)
  have hb : b ∈ B.next ha l := (B.next ha l).sub_mem
    (consistent_restrict _ _ hc (i := l) (j := .inl i)
      (show U i ⊓ U j ≤ U i from inf_le_left) (hs i))
    (consistent_restrict _ _ hc (i := l) (j := .inl j)
      (show U i ⊓ U j ≤ U j from inf_le_right) (hs j))
  let q : Γ(L, U i ⊓ U j) := z i j
  have hv := (B.next ha l).sub_mem (show q ∈ B.next ha l from hz i j) hb
  change q-b ∈ P l
  by_cases hx : B.x ∈ U i ⊓ U j
  · obtain ⟨a, ha'⟩ := ht l
    apply B.mem_of_zero hp (hd l) ha' hv.1
    have hb' : B.Rep b (y i - y j) := sub_rep B ha hx
      ((B.rep_res inf_le_left hx).mpr (he i hx.1)) ((B.rep_res inf_le_right hx).mpr (he j hx.2))
    have hrep := sub_rep B ha hx (hr i j hx.1 hx.2) hb'
    rw [sub_self] at hrep
    exact hrep
  · exact B.zero_of_outside (i := l) hx (hd l) hv.1

lemma fg_range_of_ker {E F G : Type} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    [AddCommGroup G] [Module k G] [Module.Finite k F] (p : E →ₗ[k] F) (q : E →ₗ[k] G)
    (h : LinearMap.ker p ≤ LinearMap.ker q) : q.range.FG := by
  have := Module.Finite.of_injective p.quotKerEquivRange.toLinearMap p.quotKerEquivRange.injective
  exact (Module.Finite.iff_fg.mp
    (inferInstance : Module.Finite k (⊤ : Submodule k (E ⧸ p.ker)))).map
    (p.ker.liftQ q h) |>.of_le (by
      rintro _ ⟨x, rfl⟩
      exact ⟨p.ker.mkQ x, Submodule.mem_top, rfl⟩)

include hof in
/-- A space of cochains whose primitives are bounded modulo `lat` is finite-dimensional modulo
`den`. -/
lemma graph_bound [Finite ι] (ha : IsAffineOpen (patch U B.a))
    (hp : Consistent (patch U) L P) (hc : Consistent (patch U) L (B.next ha))
    (hd : ∀ i, IsAffineOpen (patch U i))
    (ht : ∀ i, ∃ s : Γ(L, patch U i), IsFrameOn s (patch U i))
    (T : Submodule k (C₁ f L U)) (hz : T ≤ supported f L U (B.next ha))
    (y : ι → T → K)
    (hr : ∀ (t : T) i j, B.x ∈ U i → B.x ∈ U j → B.Rep (A := U i ⊓ U j) (t.val i j) (y i t - y j t))
    (hy : ∀ i, ((Submodule.span k (Set.range (y i))).map (lat f B hof ha i).mkQ).FG) :
    (T.map (den f L U P).mkQ).FG := by
  classical
  let J := lat f B hof ha
  let F (i : ι) := (Submodule.span k (Set.range (y i))).map (J i).mkQ
  have hf (i : ι) : Module.Finite k (F i) := Module.Finite.iff_fg.mpr (hy i)
  let a (t : T) : C₁ f L U × (ι → K) := (t.val, fun i => y i t)
  let R := Submodule.span k (Set.range a)
  have desc (w : C₁ f L U × (ι → K)) (hw : w ∈ R) :
      w.1 ∈ T ∧ (∀ i, w.2 i ∈ Submodule.span k (Set.range (y i))) ∧
        ∀ i j, B.x ∈ U i → B.x ∈ U j → B.Rep (A := U i ⊓ U j) (w.1 i j) (w.2 i - w.2 j) := by
    unfold R at hw
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨t, rfl⟩ := h
      exact ⟨t.property, fun i => Submodule.subset_span (Set.mem_range_self t), hr t⟩
    | zero => exact ⟨T.zero_mem, fun i => zero_mem _, fun i j hi hj => by
        change B.Rep (A := U i ⊓ U j) 0 ((0:K)-0)
        rw [sub_zero]; exact B.rep_zero ⟨hi, hj⟩⟩
    | add w v _ _ hw hv =>
      refine ⟨T.add_mem hw.1 hv.1, fun i => add_mem (hw.2.1 i) (hv.2.1 i), fun i j hi hj => ?_⟩
      simp only [Prod.snd_add, Pi.add_apply, add_sub_add_comm]
      exact B.rep_add (hw.2.2 i j hi hj) (hv.2.2 i j hi hj)
    | smul r w _ hw =>
      refine ⟨T.smul_mem r hw.1, fun i => Submodule.smul_mem _ r (hw.2.1 i), fun i j hi hj => ?_⟩
      simp only [Prod.smul_snd, Pi.smul_apply, ← smul_sub]
      exact rep_scalar f B hof ha (A := U i ⊓ U j) ⟨hi, hj⟩ r (hw.2.2 i j hi hj)
  let b (i : ι) : R →ₗ[k] K := (LinearMap.proj i).comp ((LinearMap.snd k _ _).comp R.subtype)
  let d : R →ₗ[k] (∀ i, F i) := LinearMap.pi fun i =>
    ((J i).mkQ.comp (b i)).codRestrict (F i) (fun w =>
      ⟨w.val.2 i, (desc _ w.property).2.1 i, rfl⟩)
  let q : R →ₗ[k] _ := (den f L U P).mkQ.comp ((LinearMap.fst k _ _).comp R.subtype)
  have hk : d.ker ≤ q.ker := by
    intro w hw
    have hh : d w = 0 := hw
    obtain ⟨hw₁, _, hw₂⟩ := desc w.val w.property
    apply (Submodule.Quotient.mk_eq_zero (den f L U P)).mpr
    exact kernel_step f B hof ha hp hc hd ht w.val.1 (hz hw₁) w.val.2
      (fun i => (Submodule.Quotient.mk_eq_zero (J i)).mp (congrArg Subtype.val (congrFun hh i))) hw₂
  have hfin : Module.Finite k (∀ i : ι, ↥(F i)) := by infer_instance
  have hq : q.range.FG := fg_range_of_ker (k := k) (E := ↥R) (F := (∀ i : ι, ↥(F i)))
    (p := d) (q := q) hk
  refine hq.of_le ?_
  rintro _ ⟨z, hz', rfl⟩
  exact ⟨⟨a ⟨z, hz'⟩, Submodule.subset_span (Set.mem_range_self _)⟩, rfl⟩

include hof in
/-- The cocycles with entries in the enlarged family are finite-dimensional modulo `den`. -/
lemma one_layer [Finite ι] [IsProper f] (ha : IsAffineOpen (patch U B.a))
    (hp : Consistent (patch U) L P) (hc : Consistent (patch U) L (B.next ha))
    (hU : ⊤ ≤ iSup U) (hd : ∀ i, IsAffineOpen (patch U i))
    (ht : ∀ i, ∃ s : Γ(L, patch U i), IsFrameOn s (patch U i)) :
    ((Z₁ f L U ⊓ supported f L U (B.next ha)).map (den f L U P).mkQ).FG := by
  classical
  let T := Z₁ f L U ⊓ supported f L U (B.next ha)
  choose x hx using fun z : T => lift_cocycles f B ha hU z.val z.property
  let v (i : ι) (z : T) := x z i
  have hu (i : ι) : IsAffineOpen (U i) := hd (.inl i)
  have h (i j : ι) (a : ⊤ ≤ B.p ⁻¹ᵁ U i) (b : ⊤ ≤ B.p ⁻¹ᵁ U j) :
      localFG B.p (both a b) (Set.range fun z : T => v i z - v j z) := by
    have hi : B.x ∈ U i :=
      a (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
    have hj : B.x ∈ U j :=
      b (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
    have hA : IsAffineOpen (U i ⊓ U j) := hd (.inr (i, j))
    have := noeth f hA
    obtain ⟨s, hs⟩ := ht (.inr (i, j))
    have : IsNoetherian Γ(Y, U i ⊓ U j) Γ(L, U i ⊓ U j) := frame_noeth L hs
    exact small_rep B ha (ht _) (A := U i ⊓ U j) ⟨hi, hj⟩ (fun z : T => z.val i j)
      (fun z => v i z - v j z) (fun z => hx z i j hi hj)
  obtain ⟨c, hc'⟩ := rational_bounds f U B.p hof hU hu v h
  let y (i : ι) (z : T) := v i z - c z
  have hr (z : T) (i j : ι) (hi : B.x ∈ U i) (hj : B.x ∈ U j) :
      B.Rep (A := U i ⊓ U j) (z.val i j) (y i z - y j z) := by
    dsimp only [y]
    rw [sub_sub_sub_cancel_right]
    exact hx z i j hi hj
  exact graph_bound f B hof ha hp hc hd ht T inf_le_right y hr
    (lattice_bound f B hof ha hc hU hu (fun z : T => z.val) (fun z => z.property.2) y hc' hr)

lemma all_layers [Finite ι] [IsProper f] [NoetherianSpace Y]
    (hU : ⊤ ≤ iSup U) (hd : ∀ i, IsAffineOpen (patch U i))
    (ht : ∀ i, ∃ s : Γ(L, patch U i), IsFrameOn s (patch U i)) (P : Fil L U)
    (hp : Consistent (patch U) L P) : ((Z₁ f L U).map (den f L U P).mkQ).FG := by
  classical
  have hn (i) := noeth f (hd i)
  have := wf_pieces L U hn ht
  have wf : WellFounded (fun x y : Fil L U => y < x) := wellFounded_gt
  induction P using wf.induction with
  | h P ih =>
    by_cases h : P = ⊤
    · subst P
      have he : (Z₁ f L U).map (den f L U ⊤).mkQ = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨z, _, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right
          (show z ∈ supported f L U ⊤ from fun _ _ => trivial))
      rw [he]; exact Submodule.fg_bot
    obtain ⟨K, hK, ⟨B⟩⟩ := anchor P h hd hn
    let _ := (B.e.comp (scalar f (patch U B.a))).toAlgebra
    have ho : Spec.map (CommRingCat.ofHom (algebraMap k K)) = B.p ≫ f := obs_over f B.p B.ha
    have hc := B.next_consistent hp hd hn ht
    have hlt := B.next_gt (hd _) hp
    exact pass_down f L U hlt.le (ih _ hlt hc) (one_layer f B ho (hd _) hp hc hU hd ht)

end Devissage

/-- The one-cocycles of a finite framed affine cover are finite-dimensional modulo
coboundaries. -/
theorem finite_image [IsProper f] [Finite ι]
    (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(L, U i), IsFrameOn s (U i)) :
    FiniteDimensional k ((Z₁ f L U).map (LinearMap.range (d₀ f L U)).mkQ) := by
  have : Y.IsSeparated := ChartFiniteness.separated f
  have : CompactSpace Y := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : _root_.AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  have hd (i) : IsAffineOpen (patch U i) := by
    rcases i with i|⟨i, j⟩
    · exact ha i
    · exact (ha i).inf (ha j)
  have hs (i) : ∃ s : Γ(L, patch U i), IsFrameOn s (patch U i) := by
    rcases i with i|⟨i, j⟩
    · exact ht i
    · obtain ⟨s, h⟩ := ht i
      exact ⟨_, (h.map (homOfLE (inf_le_left : U i ⊓ U j ≤ _))).mono inf_le_left⟩
  have h := all_layers f hU hd hs ⊥ (ChartFiniteness.consistent_bot _ _)
  have hbot : supported f L U ⊥ = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    exact show z = 0 from funext fun i => funext fun j => hz i j
  unfold den at h
  rw [hbot, sup_bot_eq] at h
  exact Module.Finite.iff_fg.mpr h

/-- A finite framed affine cover of a proper scheme satisfies `FiniteOne`. -/
theorem cech_bound [IsProper f] [Finite ι]
    (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(L, U i), IsFrameOn s (U i)) :
    FiniteOne f L U := by
  have h₁ := finite_image f L U hU ha ht
  intro V z hz hinj
  let q := (LinearMap.range (d₀ f L U)).mkQ
  let l := LinearMap.pi fun i => LinearMap.pi (z i)
  let T := (q.comp l).codRestrict ((Z₁ f L U).map q) fun x => ⟨l x, hz x, rfl⟩
  apply Module.Finite.of_injective T
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have he : q (l x) = 0 := congrArg Subtype.val hx
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  exact hinj x s fun i j => congrFun (congrFun hs.symm i) j

open TopologicalSpace ChartFiniteness

lemma rr_app {M N : Y.Modules} (p : M ⟶ N) {A B : Y.Opens} (h : B ≤ A) (x : Γ(M, A)) :
    p.app B (rr M h x) = rr N h (p.app A x) :=
  NatTrans.naturality_apply p.mapPresheaf (homOfLE h).op x

/-- Sections over `A` as a functor. -/
def ev (A : Y.Opens) : Y.Modules ⥤ ModuleCat.{0} Γ(Y, A) :=
  SheafOfModules.evaluation Y.ringCatSheaf (op A)

instance instAdditiveEv (A : Y.Opens) : (ev A).Additive := ⟨rfl⟩
instance instPreservesFiniteLimitsEv (A : Y.Opens) : PreservesFiniteLimits (ev A) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits (R := Y.ringCatSheaf) (op A)

lemma app_inj {M N : Y.Modules} (p : M ⟶ N) [Mono p] (A : Y.Opens) :
    Function.Injective (p.app A) := (ModuleCat.mono_iff_injective ((ev A).map p)).mp inferInstance

lemma app_exact (S : ShortComplex Y.Modules) (hS : S.ShortExact) (A : Y.Opens)
    (y : Γ(S.X₂, A)) (hy : S.g.app A y = 0) : ∃ t : Γ(S.X₁, A), S.f.app A t = y := by
  have he := hS.exact.map_of_mono_of_preservesKernel (ev A) hS.mono_f inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).mp he y hy

lemma app_zero (S : ShortComplex Y.Modules) (A : Y.Opens) (x : Γ(S.X₁, A)) :
    S.g.app A (S.f.app A x) = 0 := (S.map (ev A)).moduleCat_zero_apply x

lemma finite_cover {A : Y.Opens} (hA : IsCompact A.1) (D : ι → Y.Opens)
    (h : ∀ x ∈ A, ∃ i, x ∈ D i) : ∃ t : Finset ι, A ≤ ⨆ i : t, D i := by
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun i => (D i).1) (fun i => (D i).2)
    (fun x hx => Set.mem_iUnion.mpr (h x hx))
  refine ⟨t, fun x hx => Opens.mem_iSup.mpr ?_⟩
  obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact ⟨⟨i, hi⟩, hx'⟩

lemma lift_cover (S : ShortComplex Y.Modules) (hS : S.ShortExact) (W : Y.Opens)
    (ha : IsAffineOpen W) (x : Γ(S.X₃, W)) :
    ∃ (t : Finset Γ(Y, W)), W ≤ ⨆ i : t, Y.basicOpen i.val ∧
      ∀ i : t, ∃ y : Γ(S.X₂, Y.basicOpen i.val),
        S.g.app _ y = rr S.X₃ (Y.basicOpen_le i.val) x := by
  classical
  let A := {g : Γ(Y, W) | ∃ y : Γ(S.X₂, Y.basicOpen g),
    S.g.app _ y = rr S.X₃ (Y.basicOpen_le g) x}
  have h : ∀ p ∈ W, ∃ i : A, p ∈ Y.basicOpen i.val := by
    intro p hp
    obtain ⟨V, hV, hpV, y, hy⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective S.g).mp
      hS.epi_g W x p hp
    obtain ⟨g, hg, hpg⟩ := ha.exists_basicOpen_le (V := V) ⟨p, hpV⟩ hp
    refine ⟨⟨g, rr S.X₂ hg y, ?_⟩, hpg⟩
    change S.g.app V y = rr S.X₃ hV x at hy
    rw [rr_app, hy, rr_comp]
  obtain ⟨t, ht⟩ := finite_cover ha.isCompact (fun i : A => Y.basicOpen i.val) h
  refine ⟨t.image Subtype.val, ht.trans (iSup_le fun i => le_iSup (fun i : t.image Subtype.val =>
    Y.basicOpen i.val) ⟨i.val.val, Finset.mem_image_of_mem _ i.property⟩), fun i => ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
  exact show i.val ∈ A from hj ▸ j.property

lemma extend_one (S : ShortComplex Y.Modules) (hS : S.ShortExact) {W A : Y.Opens}
    (s : Γ(S.X₁, W)) (hs : IsFrameOn s W) (h : A ≤ W) (ha : IsAffineOpen A)
    (g : Γ(Y, A)) (x : Γ(S.X₃, A)) (y : Γ(S.X₂, A)) (hy : S.g.app A y = x)
    (z : Γ(S.X₂, Y.basicOpen g)) (hz : S.g.app _ z = rr S.X₃ (Y.basicOpen_le g) x) :
    ∃ n : ℕ, ∃ t : Γ(S.X₂, A), S.g.app A t = g ^ n • x ∧
      rr S.X₂ (Y.basicOpen_le g) t = ro (Y.basicOpen_le g) g ^ n • z := by
  let b := Y.basicOpen_le g
  obtain ⟨d, hd⟩ := app_exact S hS _ (z - rr S.X₂ b y) (by rw [map_sub, rr_app, hy, hz, sub_self])
  obtain ⟨u, hu⟩ := (hs (b.trans h) (b.trans h)).2 d
  change u • rr S.X₁ (b.trans h) s = d at hu
  have := ha.isLocalization_basicOpen g
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, he⟩ := IsLocalization.surj (Submonoid.powers g) u
  change u * ro b (g ^ n) = ro b a at he
  refine ⟨n, g ^ n • y + S.f.app A (a • rr S.X₁ h s), ?_, ?_⟩
  · rw [map_add, app_zero, add_zero, Scheme.Modules.Hom.app_smul, hy]
  · rw [map_add, rr_smul, ← rr_app, rr_smul, rr_comp, ← he, mul_comm, mul_smul, hu,
        Scheme.Modules.Hom.app_smul, hd, map_pow, smul_sub, add_sub_cancel]

lemma kill_one (S : ShortComplex Y.Modules) (hS : S.ShortExact) {W A : Y.Opens}
    (s : Γ(S.X₁, W)) (hs : IsFrameOn s W) (h : A ≤ W) (ha : IsAffineOpen A)
    (g : Γ(Y, A)) (y : Γ(S.X₂, A)) (hy : S.g.app A y = 0)
    (hz : rr S.X₂ (Y.basicOpen_le g) y = 0) : ∃ n : ℕ, g ^ n • y = 0 := by
  have := hS.mono_f
  obtain ⟨d, rfl⟩ := app_exact S hS _ y hy
  obtain ⟨u, hu⟩ := (hs h h).2 d
  change u • rr S.X₁ h s = d at hu
  let b := Y.basicOpen_le g
  have hh : rr S.X₁ b d = 0 := app_inj S.f _ (by rw [rr_app, hz, map_zero])
  have := ha.isLocalization_basicOpen g
  have h0 : algebraMap Γ(Y, A) Γ(Y, Y.basicOpen g) u = 0 := by
    apply (hs (b.trans h) (b.trans h)).1
    change ro b u • rr S.X₁ (b.trans h) s = (0 : Γ(Y, Y.basicOpen g)) • rr S.X₁ (b.trans h) s
    rw [← rr_comp S.X₁ h b, ← rr_smul, hu, hh, zero_smul]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).mp h0
  refine ⟨n, ?_⟩
  change g ^ n * u = 0 at hn
  rw [← Scheme.Modules.Hom.app_smul, ← hu, ← mul_smul, hn, zero_smul, map_zero]

/-- Two lifts agreeing where `g` is invertible differ on the overlap by a `g`-power torsion
section. -/
lemma kill_overlap (S : ShortComplex Y.Modules) (hS : S.ShortExact) {W D E : Y.Opens}
    (s : Γ(S.X₁, W)) (hs : IsFrameOn s W) (a : D ≤ W) (b : E ≤ W) (hd : IsAffineOpen (D ⊓ E))
    (x : Γ(S.X₃, W)) (g : Γ(Y, W)) (z : Γ(S.X₂, Y.basicOpen g)) (N : ℕ)
    (v : Γ(S.X₂, D)) (w : Γ(S.X₂, E))
    (hv : S.g.app _ v = ro a g ^ N • rr S.X₃ a x) (hw : S.g.app _ w = ro b g ^ N • rr S.X₃ b x)
    (c : Y.basicOpen (ro a g) ≤ Y.basicOpen g) (d : Y.basicOpen (ro b g) ≤ Y.basicOpen g)
    (hv' : rr S.X₂ (Y.basicOpen_le (ro a g)) v =
      ro ((Y.basicOpen_le (ro a g)).trans a) g ^ N • rr S.X₂ c z)
    (hw' : rr S.X₂ (Y.basicOpen_le (ro b g)) w =
      ro ((Y.basicOpen_le (ro b g)).trans b) g ^ N • rr S.X₂ d z) :
    ∃ m : ℕ, ro (inf_le_left.trans a : D ⊓ E ≤ W) g ^ m •
      (rr S.X₂ (inf_le_left : D ⊓ E ≤ _) v - rr S.X₂ inf_le_right w) = 0 := by
  have p : D ⊓ E ≤ W := inf_le_left.trans a
  apply kill_one S hS s hs p hd
  · rw [map_sub, rr_app, rr_app, hv, hw, rr_smul, rr_smul, map_pow, map_pow, ro_comp, ro_comp,
      rr_comp, rr_comp, sub_self]
  · let A := Y.basicOpen (ro p g)
    have hA : A = (D ⊓ E) ⊓ Y.basicOpen g := Y.basicOpen_res g (homOfLE p).op
    have ba : Y.basicOpen (ro a g) = D ⊓ Y.basicOpen g := Y.basicOpen_res g (homOfLE a).op
    have bb : Y.basicOpen (ro b g) = E ⊓ Y.basicOpen g := Y.basicOpen_res g (homOfLE b).op
    have hi : A ≤ Y.basicOpen (ro a g) := by rw [hA, ba]; exact inf_le_inf_right _ inf_le_left
    have hj : A ≤ Y.basicOpen (ro b g) := by rw [hA, bb]; exact inf_le_inf_right _ inf_le_right
    rw [map_sub, rr_comp, rr_comp, ← rr_comp S.X₂ (Y.basicOpen_le _) hi,
      ← rr_comp S.X₂ (Y.basicOpen_le _) hj, hv', hw', rr_smul, rr_smul, map_pow, map_pow,
      ro_comp, ro_comp, rr_comp, rr_comp, sub_self]

/-- A section that lifts over `Y.basicOpen g` lifts over `W` after multiplication by a power of
`g`. -/
lemma clear_lift (S : ShortComplex Y.Modules) (hS : S.ShortExact) {W : Y.Opens}
    (ha : IsAffineOpen W) (s : Γ(S.X₁, W)) (hs : IsFrameOn s W) (x : Γ(S.X₃, W))
    (g : Γ(Y, W)) (z : Γ(S.X₂, Y.basicOpen g)) (hz : S.g.app _ z = rr S.X₃ (Y.basicOpen_le g) x) :
    ∃ n : ℕ, ∃ t : Γ(S.X₂, W), S.g.app W t = g ^ n • x := by
  classical
  obtain ⟨T, hT, hx⟩ := lift_cover S hS W ha x
  let D (i : T) := Y.basicOpen i.val
  have a (i : T) : D i ≤ W := Y.basicOpen_le _
  let B (i : T) := Y.basicOpen (ro (a i) g)
  have be (i : T) : B i = D i ⊓ Y.basicOpen g := Y.basicOpen_res g (homOfLE (a i)).op
  have b (i : T) : B i ≤ D i := Y.basicOpen_le _
  have c (i : T) : B i ≤ Y.basicOpen g := (be i).le.trans inf_le_right
  have e (i : T) : ∃ n : ℕ, ∃ t : Γ(S.X₂, D i),
      S.g.app _ t = ro (a i) g ^ n • rr S.X₃ (a i) x ∧
      rr S.X₂ (b i) t = ro (b i) (ro (a i) g) ^ n • rr S.X₂ (c i) z := by
    obtain ⟨y, hy⟩ := hx i
    exact extend_one S hS s hs (a i) (ha.basicOpen _) _ _ y hy (rr S.X₂ (c i) z)
      (by rw [rr_app, hz, rr_comp, rr_comp])
  choose n t ht ht' using e
  let N := Finset.univ.sup n
  let v (i : T) : Γ(S.X₂, D i) := ro (a i) g ^ (N - n i) • t i
  have hn (i : T) : N - n i + n i = N := Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))
  have hv (i : T) : S.g.app _ (v i) = ro (a i) g ^ N • rr S.X₃ (a i) x := by
    rw [show v i = _ from rfl, Scheme.Modules.Hom.app_smul, ht, ← mul_smul, ← pow_add, hn]
  have hv' (i : T) : rr S.X₂ (b i) (v i) = ro ((b i).trans (a i)) g ^ N • rr S.X₂ (c i) z := by
    dsimp only [v]
    rw [rr_smul, ht', map_pow, ← mul_smul, ← pow_add, hn, ro_comp]
  have p (i j : T) : D i ⊓ D j ≤ W := inf_le_left.trans (a i)
  have kill (ij : T × T) : ∃ m : ℕ, ro (p ij.1 ij.2) g ^ m •
      (rr S.X₂ (inf_le_left : D ij.1 ⊓ D ij.2 ≤ _) (v ij.1) -
        rr S.X₂ inf_le_right (v ij.2)) = 0 := by
    obtain ⟨i, j⟩ := ij
    have hd : IsAffineOpen (D i ⊓ D j) := by
      dsimp only [D]; rw [← Y.basicOpen_mul]; exact ha.basicOpen _
    exact kill_overlap S hS s hs (a i) (a j) hd x g z N (v i) (v j) (hv i) (hv j) (c i) (c j)
      (hv' i) (hv' j)
  choose m hm using kill
  let M := Finset.univ.sup m
  let w (i : T) : Γ(S.X₂, D i) := ro (a i) g ^ M • v i
  have hw (i j : T) : rr S.X₂ (inf_le_left : D i ⊓ D j ≤ _) (w i) = rr S.X₂ inf_le_right (w j) := by
    dsimp only [w]
    rw [rr_smul _ _ (ro (a i) g ^ M), rr_smul _ _ (ro (a j) g ^ M), map_pow, map_pow,
      ro_comp, ro_comp, ← sub_eq_zero, ← smul_sub]
    have le : m (i, j) ≤ M := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel le, pow_add, mul_smul]
    exact (congrArg (fun d : Γ(S.X₂, D i ⊓ D j) => ro (p i j) g ^ (M - m (i, j)) • d)
      (hm (i, j))).trans (smul_zero _)
  obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨S.X₂.presheaf, S.X₂.isSheaf⟩ :
    TopCat.Sheaf Ab Y.carrier) D W (fun i => homOfLE (a i)) hT w hw
  refine ⟨M + N, y, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (⟨S.X₃.presheaf, S.X₃.isSheaf⟩ : TopCat.Sheaf Ab Y.carrier)
    D W (fun i => homOfLE (a i)) hT
  intro i
  have hyi : rr S.X₂ (a i) y = ro (a i) g ^ M • v i := hy i
  change rr S.X₃ (a i) (S.g.app W y) = rr S.X₃ (a i) (g ^ (M + N) • x)
  rw [← rr_app, hyi, Scheme.Modules.Hom.app_smul, hv, rr_smul, map_pow, pow_add, mul_smul]

/-- Sections over an affine open lift along an epimorphism whose kernel has a frame there. -/
theorem affine_lift (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (W : Y.Opens) (ha : IsAffineOpen W) (s : Γ(S.X₁, W)) (hs : IsFrameOn s W) :
    Function.Surjective (S.g.app W) := by
  classical
  intro x
  let I : Ideal Γ(Y, W) := {
    carrier := {a | ∃ y : Γ(S.X₂, W), S.g.app W y = a • x}
    zero_mem' := ⟨0, by rw [map_zero, zero_smul]⟩
    add_mem' := by
      rintro a b ⟨y, hy⟩ ⟨z, hz⟩
      exact ⟨y + z, by rw [map_add, hy, hz, add_smul]⟩
    smul_mem' := by
      rintro a b ⟨y, hy⟩
      exact ⟨a • y, by rw [Scheme.Modules.Hom.app_smul, hy, smul_eq_mul, mul_smul]⟩ }
  obtain ⟨T, hT, hx⟩ := lift_cover S hS W ha x
  have hspan : Ideal.span (I : Set Γ(Y, W)) = ⊤ := by
    apply ha.self_le_iSup_basicOpen_iff.mp
    apply hT.trans
    refine iSup_le fun i => ?_
    obtain ⟨z, hz⟩ := hx i
    obtain ⟨n, t, ht⟩ := clear_lift S hS ha s hs x i.val z hz
    have hi : i.val ^ (n+1) ∈ I := by
      rw [pow_succ']; exact I.mul_mem_left _ (show i.val ^ n ∈ I from ⟨t, ht⟩)
    exact (Y.basicOpen_pow i.val (Nat.succ_pos n)).symm.le.trans
      (le_iSup (fun g : (I : Set Γ(Y, W)) => Y.basicOpen g.val) ⟨_, hi⟩)
  have h1 : (1 : Γ(Y, W)) ∈ I := (Ideal.span_le.mpr (Set.Subset.refl (I : Set Γ(Y, W))))
    (by rw [hspan]; trivial)
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, hy.trans (one_smul _ _)⟩

lemma res_res (M : Y.Modules) {A B C : Y.Opens} (h : B ≤ A) (g : C ≤ B) (x : sec f M A) :
    res f M g (res f M h x) = res f M (g.trans h) x := rr_comp M h g x

/-- The `k`-linear map on sections induced by a morphism of modules. -/
abbrev onSec {M N : Y.Modules} (p : M ⟶ N) (A : Y.Opens) : sec f M A →ₗ[k] sec f N A :=
  ((ModuleCat.restrictScalars (scal f A)).map ((ev A).map p)).hom

lemma onSec_res {M N : Y.Modules} (p : M ⟶ N) {A B : Y.Opens} (h : B ≤ A) (x : sec f M A) :
    onSec f p B (res f M h x) = res f N h (onSec f p A x) := rr_app p h x

lemma res_inj (M : Y.Modules) (hU : ⊤ ≤ iSup U) (x y : sec f M ⊤)
    (h : ∀ i, res f M (le_top : U i ≤ ⊤) x = res f M le_top y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab Y.carrier)
    U ⊤ (fun _ => homOfLE le_top) hU x y h

/-- The global sections functor agrees with the sections over the top open. -/
def topLin (M : Y.Modules) : (sectionsFunctor f).obj M →ₗ[k] sec f M ⊤ where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' a x := by
    have e : scal f ⊤ a = globalScalarMap f a :=
      ConcreteCategory.congr_hom (Y.presheaf.map_id (op ⊤)) (globalScalarMap f a)
    exact congrArg (fun b : Γ(Y, ⊤) => b • (show Γ(M, ⊤) from x)) e.symm

lemma sections_split {M N : ModuleCat.{0} k} (d : M →ₗ[k] N) (hd : Function.Surjective d) :
    ∃ t : N →ₗ[k] M, ∀ x, d (t x) = x := by
  obtain ⟨t, ht⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  exact ⟨t, fun x => LinearMap.congr_fun ht x⟩

lemma linear_lift {A B V : ModuleCat.{0} k} (p : A →ₗ[k] B) (hp : Function.Injective p)
    (q : V →ₗ[k] B) (hq : ∀ x, ∃ y, p y = q x) :
    ∃ l : V →ₗ[k] A, ∀ x, p (l x) = q x := by
  choose t ht using hq
  exact ⟨{toFun := t
          map_add' := fun x y => hp (by rw [ht, map_add, map_add, ht, ht])
          map_smul' := fun a x => hp (by simp only [ht, LinearMap.map_smul, RingHom.id_apply])}, ht⟩

/-- A space of global sections of `S.X₃` in which only zero lifts to `S.X₂` is
finite-dimensional. -/
lemma finite_obstructions (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(S.X₁, U i), IsFrameOn s (U i)) (h : FiniteOne f S.X₁ U)
    (V : ModuleCat.{0} k) (q : V →ₗ[k] (sectionsFunctor f).obj S.X₃)
    (hq : ∀ x y, ((sectionsFunctor f).map S.g) y = q x → x = 0) : FiniteDimensional k V := by
  have := hS.mono_f
  have lifts (i : ι) : ∃ l : V →ₗ[k] sec f S.X₂ (U i),
      ∀ x, onSec f S.g _ (l x) = res f S.X₃ le_top (topLin f S.X₃ (q x)) := by
    obtain ⟨s, hs⟩ := ht i
    obtain ⟨t, ht⟩ := sections_split (onSec f S.g (U i)) (affine_lift S hS _ (ha i) s hs)
    exact ⟨t.comp ((res f S.X₃ le_top).comp ((topLin f S.X₃).comp q)), fun x => ht _⟩
  choose y hy using lifts
  have differences (i j : ι) : ∃ z : V →ₗ[k] sec f S.X₁ (U i ⊓ U j),
      ∀ x, onSec f S.f _ (z x) =
        res f S.X₂ inf_le_left (y i x) - res f S.X₂ inf_le_right (y j x) := by
    refine linear_lift (V := V) (onSec f S.f (U i ⊓ U j)) (app_inj S.f _)
      ((res f S.X₂ (inf_le_left : U i ⊓ U j ≤ _)).comp (y i) -
        (res f S.X₂ (inf_le_right : U i ⊓ U j ≤ _)).comp (y j)) ?_
    intro x
    apply app_exact S hS
    change onSec f S.g _ (res f S.X₂ (inf_le_left : U i ⊓ U j ≤ _) (y i x) -
      res f S.X₂ inf_le_right (y j x)) = 0
    rw [map_sub, onSec_res, onSec_res, hy, hy, res_res, res_res, sub_self]
  choose z hz using differences
  apply h V z
  · intro x i j l A a b c
    apply (show Function.Injective (onSec f S.f A) from app_inj _ _)
    simp only [map_add, onSec_res, hz, map_sub, res_res]
    exact sub_add_sub_cancel _ _ _
  · intro x s hs
    let w (i : ι) := y i x - onSec f S.f (U i) (s i)
    have hw (i j : ι) : res f S.X₂ (inf_le_left : U i ⊓ U j ≤ _) (w i) =
        res f S.X₂ inf_le_right (w j) := by
      have H := hz i j x
      rw [hs, map_sub, onSec_res, onSec_res] at H
      dsimp only [w]
      rw [map_sub, map_sub, ← sub_eq_zero, sub_sub_sub_comm, H, sub_self]
    obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨S.X₂.presheaf, S.X₂.isSheaf⟩ :
      TopCat.Sheaf Ab Y.carrier) U ⊤ (fun _ => homOfLE le_top) hU (fun i => w i) (fun i j => hw i j)
    apply hq x u
    apply res_inj f U S.X₃ hU
    intro i
    have hui : res f S.X₂ (le_top : U i ≤ ⊤) u = w i := hu i
    refine (onSec_res f S.g (le_top : U i ≤ ⊤) u).symm.trans ?_
    rw [hui]
    dsimp only [w]
    rw [map_sub, hy, show onSec f S.g _ (onSec f S.f _ (s i)) = 0 from app_zero S _ _, sub_zero]
    rfl

/-- The homology of the global sections of an exact complex starting with kernel `L` is
finite-dimensional. -/
lemma finite_homology (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(L, U i), IsFrameOn s (U i)) (h : FiniteOne f L U)
    (S : ShortComplex Y.Modules) (hS : S.Exact) (i : L ⟶ S.X₁) [Mono i]
    (w : i ≫ S.f = 0) (he : (ShortComplex.mk i S.f w).Exact) :
    FiniteDimensional k (S.map (sectionsFunctor f)).homology := by
  have w' : i ≫ S.toCycles = 0 := by
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, w, zero_comp]
  let B := ShortComplex.mk i S.toCycles w'
  let φ : B ⟶ ShortComplex.mk i S.f w :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := S.iCycles
      comm₁₂ := by simp [B]
      comm₂₃ := by simp [B] }
  have hb : B.ShortExact := by
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 L))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 S.X₁))
    have : Mono φ.τ₃ := inferInstanceAs (Mono S.iCycles)
    exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr he
            mono_f := inferInstanceAs (Mono i)
            epi_g := hS.epi_toCycles }
  let F := sectionsFunctor f
  let T := S.map F
  obtain ⟨a, ha'⟩ := sections_split T.homologyπ.hom
    ((ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance)
  have hex : (ShortComplex.mk _ _ S.iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel
  have hex' := hex.map_of_mono_of_preservesKernel F (inferInstanceAs (Mono S.iCycles)) inferInstance
  obtain ⟨l, hl⟩ := linear_lift (V := T.homology) (F.map S.iCycles).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance) (T.iCycles.hom.comp a) (by
      intro x
      apply (ShortComplex.moduleCat_exact_iff _).mp hex'
      exact ConcreteCategory.congr_hom T.iCycles_g (a x))
  refine finite_obstructions f U B hb hU ha ht h T.homology l ?_
  intro x y hy
  have hh : T.toCycles y = a x := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    refine (ConcreteCategory.congr_hom T.toCycles_i y).trans ?_
    refine Eq.trans ?_ (hl x)
    change F.map S.toCycles y = l x at hy
    rw [← hy]
    exact ConcreteCategory.congr_hom ((congrArg F.map S.toCycles_i).symm.trans
      (F.map_comp S.toCycles S.iCycles)) y
  rw [← ha' x, ← hh]
  exact ConcreteCategory.congr_hom T.toCycles_comp_homologyπ y

/-- The bound on Čech one-cocycles bounds the degree-one cohomology. -/
theorem finite_one (hU : ⊤ ≤ iSup U) (ha : ∀ i, IsAffineOpen (U i))
    (ht : ∀ i, ∃ s : Γ(L, U i), IsFrameOn s (U i)) (h : FiniteOne f L U) :
    FiniteDimensional k (cohomology f L 1) := by
  let I := InjectiveResolution.of L
  let S := ShortComplex.mk _ _ (I.cocomplex.d_comp_d 0 1 2)
  let i : L ⟶ I.cocomplex.X 0 := I.ι.f 0
  have hi : Mono i := mono_of_isLimit_fork I.isLimitKernelFork
  have hf := finite_homology f L U hU ha ht h S (I.exact_succ 0)
    i I.ι_f_zero_comp_complex_d I.exact₀
  let K := ((sectionsFunctor f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e : cohomology f L 1 ≅ (S.map (sectionsFunctor f)).homology :=
    I.isoRightDerivedObj (sectionsFunctor f) 1 ≪≫ K.homologyIsoSc' 0 1 2 (by simp) (by simp)
  exact Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective

/-- The cohomology of a line bundle in degrees zero and one is finite-dimensional. -/
theorem finite_line [IsProper f] (hL : IsLineBundle L) :
    FiniteDimensional k (cohomology f L 0) ∧ FiniteDimensional k (cohomology f L 1) := by
  have hc : CompactSpace Y := (quasiCompact_iff_compactSpace f).mp inferInstance
  have cover (x : Y) : ∃ A : Y.Opens, x ∈ A ∧ IsAffineOpen A ∧ ∃ s : Γ(L, A), IsFrameOn s A := by
    obtain ⟨V, hx, ⟨e⟩⟩ := hL x
    obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit V e
    obtain ⟨_, ⟨A, hA, rfl⟩, hax, hav⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
    exact ⟨A, hax, hA, _, (hs.map (homOfLE (show A ≤ V from hav))).mono hav⟩
  choose D hd ha ht using cover
  obtain ⟨T, hT⟩ := finite_cover (A := (⊤ : Y.Opens)) isCompact_univ D (fun x _ => ⟨x, hd x⟩)
  let W (i : T) := D i.val
  have h₁ := cech_bound f L W hT (fun i => ha i.val) (fun i => ht i.val)
  exact ⟨finite_h0 f L W hT (fun i => ha i.val) (fun i => ht i.val),
    finite_one f L W hT (fun i => ha i.val) (fun i => ht i.val) h₁⟩

end MathlibExt.AlgebraicGeometry.CechFiniteness

namespace WantedExt.AlgebraicGeometry.HermitianModels

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry

/-- Finiteness of coherent cohomology in degrees $0$ and $1$: let $k$ be a field,
$f : Y \to \operatorname{Spec} k$ a proper morphism and $L$ a line bundle on $Y$. Then the
cohomology groups $H^0(Y, L)$, $H^1(Y, L)$, $H^0(Y, \mathcal{O}_Y)$ and $H^1(Y, \mathcal{O}_Y)$,
computed as right derived functors of global sections with the $k$-module structure given by $f$,
are finite-dimensional over $k$. -/
public theorem geometricCurveFinite {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (L : Y.Modules) (hL : IsLineBundle L) :
    FiniteDimensional k (cohomology f L 0) ∧ FiniteDimensional k (cohomology f L 1) ∧
      FiniteDimensional k (cohomology f (structureModule Y) 0) ∧
        FiniteDimensional k (cohomology f (structureModule Y) 1) := by
  obtain ⟨h₀, h₁⟩ := CechFiniteness.finite_line f L hL
  exact ⟨h₀, h₁, CechFiniteness.finite_line f _ (isLineBundle_structureModule Y)⟩

end WantedExt.AlgebraicGeometry.HermitianModels
