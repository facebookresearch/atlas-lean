/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RationalResolution
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.GroupTheory.Divisible
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import MathlibExt.Algebra.Etale.Localization
import MathlibExt.AlgebraicGeometry.IntegralBirationalNormal
import MathlibExt.AlgebraicGeometry.SphericalTwists.FlasqueModules
import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeData
import MathlibExt.Topology.Sheaves.FlasqueAcyclic

/-! # Independence of rational resolutions

The common comparison object is the space of valuation rings of the function field
containing the constants. A domain specifies a set of functions which must be regular.
Cochains are arbitrary families on this space, with restriction expressed by subgroups of
cochains vanishing near a domain. Successive quotients by local cycles give a flasque
resolution. The key local calculation is acyclicity above a smooth affine chart.

* `Complex.exact_of_cuts` reduces vanishing to splitting functions across two charts.
  `Line.generation` proves the requisite normality for collections of linear coordinates
  and their inverses. This gives the affine line case over a valuation ring with
  algebraically closed fraction field.
* Comparison of flasque complexes, flat change of coefficients and normalized trace
  descend the line calculation and give acyclicity for polynomial rings and étale charts.
* On each smooth model we index the cochain sheaves by the centres of the valuations.
  Properness identifies the centre tests on inverse images of opens of the base.
  Dimension shifting shows that the same local lifting conditions detect vanishing of
  the positive derived pushforwards for both models.

The auxiliary constructions are local to this module. The proof uses characteristic zero
for normalized trace. The reduction to a common lifting condition does not require the
base field to be algebraically closed, or the base scheme to be quasi-compact.
-/

noncomputable section

/-! ## Domains cut out by regularity of rational functions -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u

variable {K : Type u} [Field K]

/- The valuations on whose rings all functions of `A` are regular. -/
def domain (A : Set K) : Set (ValuationSubring K) := {V | A ⊆ V}

/- The ring of functions regular at all valuations in a domain. -/
def regular (A : Set K) : Subring K := ⨅ V : domain A, V.1.toSubring

/- Sectionwise description of the ring of regular functions. -/
theorem mem_regular {A : Set K} {x : K} : x ∈ regular A ↔ ∀ V ∈ domain A, x ∈ V := by
  simp only [regular, Subring.mem_iInf, Subtype.forall]
  rfl

/- The regular functions are the integral closure in the ambient field. -/
theorem regular_eq (A : Set K) :
    regular A = (integralClosure (Subring.closure A) K).toSubring :=
  iInf_valuationSubring_superset

/- Requiring more functions to be regular shrinks the domain. -/
theorem domain_anti {A B : Set K} (h : A ⊆ B) : domain B ⊆ domain A :=
  fun _ hV => h.trans hV

/- A two-chart cut covers the original domain. -/
theorem domain_union (A : Set K) (z : K) :
    domain (insert z A) ∪ domain (insert z⁻¹ A) = domain A := by
  refine Set.Subset.antisymm (Set.union_subset (domain_anti (Set.subset_insert ..))
    (domain_anti (Set.subset_insert ..))) ?_
  intro V hV
  exact (V.mem_or_inv_mem z).imp (fun h => Set.insert_subset h hV) (fun h => Set.insert_subset h hV)

lemma chain_finite {α : Type*} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) {s : Set α} (hs : s.Finite) (h : s ⊆ ⋃₀ c) : ∃ t ∈ c, s ⊆ t := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_, hne.choose_spec, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨ha, h⟩ := Set.insert_subset_iff.mp h
    obtain ⟨u, hu, ha⟩ := Set.mem_sUnion.mp ha
    obtain ⟨v, hv, hs⟩ := ih h
    obtain ⟨w, hw, h₁, h₂⟩ := hc.directedOn u hu v hv
    exact ⟨w, hw, Set.insert_subset (h₁ ha) (hs.trans h₂)⟩

/- A predicate with finite witnesses that descends along the permitted two-chart cuts
can be checked on choices of one side for every cut. No monotonicity of `P` is required. -/
theorem induction_cuts {A L : Set K} (P : Set K → Prop)
    (fin : ∀ S ⊆ L, P (S ∪ A) → ∃ T ⊆ S, T.Finite ∧ ∀ U, T ⊆ U → U ⊆ S → P (U ∪ A))
    (step : ∀ S ⊆ L, ∀ z ∈ L, z⁻¹ ∈ L → P (insert z (S ∪ A)) → P (insert z⁻¹ (S ∪ A)) →
      P (S ∪ A))
    (last : ∀ S ⊆ L, (∀ z ∈ L, z⁻¹ ∈ L → z ∈ S ∨ z⁻¹ ∈ S) → P (S ∪ A)) : P A := by
  by_contra h
  let Bad := {S : Set K | S ⊆ L ∧ ¬ P (S ∪ A)}
  have bound : ∀ c ⊆ Bad, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ Bad, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hd hn
    have hL : ⋃₀ c ⊆ L := Set.sUnion_subset fun s hs => (hc hs).1
    refine ⟨⋃₀ c, ⟨hL, ?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
    intro hp
    obtain ⟨T, hT, hf, ht⟩ := fin _ hL hp
    obtain ⟨s, hs, hts⟩ := chain_finite hd hn hf hT
    exact (hc hs).2 (ht s hts (Set.subset_sUnion_of_mem hs))
  obtain ⟨S, -, hm⟩ := zorn_subset_nonempty Bad bound ∅ (by simp [Bad, h])
  have hs : S ⊆ L := hm.prop.1
  have he : ∀ z ∈ L, z ∉ S → P (insert z (S ∪ A)) := by
    intro z hz hzs
    by_contra hn
    have heq := hm.eq_of_le (y := insert z S)
      ⟨Set.insert_subset hz hs, by rwa [Set.insert_union]⟩ (Set.subset_insert ..)
    exact hzs (heq.symm ▸ Set.mem_insert z S)
  apply hm.prop.2
  refine last S hs fun z hz hi => ?_
  by_contra! hn
  exact hm.prop.2 (step S hs z hz hi (he _ hz hn.1) (he _ hi hn.2))

/- An orientation of all rational functions generates a valuation subring. -/
theorem valuation_of_orientation {A : Set K} (h : ∀ z : K, z ∈ A ∨ z⁻¹ ∈ A) :
    ∃ V : ValuationSubring K, domain A = domain (V : Set K) := by
  let V : ValuationSubring K := ⟨Subring.closure A, fun z =>
    (h z).imp (fun hz => Subring.subset_closure hz) (fun hz => Subring.subset_closure hz)⟩
  exact ⟨V, Set.Subset.antisymm (fun _ hW => Subring.closure_le.mpr hW)
    (domain_anti Subring.subset_closure)⟩

lemma finite_support {S : Set K} {x : K} (hx : x ∈ Subring.closure S) :
    ∃ T ⊆ S, T.Finite ∧ x ∈ Subring.closure T := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.finite_singleton _,
      Subring.subset_closure rfl⟩
  | zero => exact ⟨∅, Set.empty_subset _, Set.finite_empty, zero_mem _⟩
  | one => exact ⟨∅, Set.empty_subset _, Set.finite_empty, one_mem _⟩
  | neg x _ ih =>
    obtain ⟨T, ht, hf, hx⟩ := ih
    exact ⟨T, ht, hf, neg_mem hx⟩
  | add x y _ _ ih jh =>
    obtain ⟨T, ht, hf, hx⟩ := ih
    obtain ⟨U, hu, hg, hy⟩ := jh
    exact ⟨T ∪ U, Set.union_subset ht hu, hf.union hg,
      add_mem (Subring.closure_mono Set.subset_union_left hx)
        (Subring.closure_mono Set.subset_union_right hy)⟩
  | mul x y _ _ ih jh =>
    obtain ⟨T, ht, hf, hx⟩ := ih
    obtain ⟨U, hu, hg, hy⟩ := jh
    exact ⟨T ∪ U, Set.union_subset ht hu, hf.union hg,
      mul_mem (Subring.closure_mono Set.subset_union_left hx)
        (Subring.closure_mono Set.subset_union_right hy)⟩

lemma finite_support_set {S T : Set K} (ht : T.Finite) (h : T ⊆ Subring.closure S) :
    ∃ U ⊆ S, U.Finite ∧ T ⊆ Subring.closure U := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨∅, Set.empty_subset _, Set.finite_empty, Set.empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨hx, ht⟩ := Set.insert_subset_iff.mp h
    obtain ⟨U, hu, hf, hU⟩ := ih ht
    obtain ⟨W, hw, hg, hW⟩ := finite_support hx
    exact ⟨W ∪ U, Set.union_subset hw hu, hg.union hf,
      Set.insert_subset (Subring.closure_mono Set.subset_union_left hW)
        (hU.trans (Subring.closure_mono Set.subset_union_right))⟩

/- An open condition satisfied on a domain only needs finitely many of its defining
inequalities. In particular it holds on a neighbourhood of the domain. -/
theorem shrink {A : Set K} {P : ValuationSubring K → Prop}
    (h : ∀ V ∈ domain A, ∃ T : Set K, T ⊆ V ∧ T.Finite ∧ ∀ W ∈ domain T, P W) :
    ∃ T ⊆ A, T.Finite ∧ ∀ W ∈ domain T, P W := by
  let Q (S : Set K) := ∃ T ⊆ S, T.Finite ∧ ∀ W ∈ domain T, P W
  refine induction_cuts (L := Set.univ) Q ?_ ?_ ?_
  · rintro S _ ⟨T, ht, hf, hT⟩
    exact ⟨T ∩ S, Set.inter_subset_right, hf.inter_of_left _, fun U hu _ =>
      ⟨T, fun x hx => (ht hx).imp_left (fun hs => hu ⟨hx, hs⟩), hf, hT⟩⟩
  · rintro S _ z _ _ ⟨T, ht, hf, hT⟩ ⟨U, hu, hg, hU⟩
    refine ⟨(T ∪ U) ∩ (S ∪ A), Set.inter_subset_right, (hf.union hg).inter_of_left _, ?_⟩
    intro V hV
    rcases V.mem_or_inv_mem z with hz | hz
    · apply hT V
      intro x hx
      exact (ht hx).elim (fun e => e.symm ▸ hz) (fun h => hV ⟨Or.inl hx, h⟩)
    · apply hU V
      intro x hx
      exact (hu hx).elim (fun e => e.symm ▸ hz) (fun h => hV ⟨Or.inr hx, h⟩)
  · intro S _ hs
    let V : ValuationSubring K := ⟨Subring.closure (S ∪ A), fun z =>
      (hs z trivial trivial).imp (fun hz => Subring.subset_closure (Or.inl hz))
        (fun hz => Subring.subset_closure (Or.inl hz))⟩
    obtain ⟨T, ht, hf, hT⟩ := h V fun _ hx => Subring.subset_closure (Or.inr hx)
    obtain ⟨U, hu, hg, hU⟩ := finite_support_set (S := S ∪ A) hf ht
    exact ⟨U, hu, hg, fun W hW => hT W (hU.trans (Subring.closure_le.mpr hW))⟩

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Flasque complexes on valuation domains -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u v

/- A complex of flasque groups described by global cochains, with sections on a domain
represented modulo the subgroup of cochains vanishing near it. The patching axiom concerns
arbitrary pairs of domains, including those defined by infinitely many inequalities. -/
structure Complex (K : Type u) [Field K] where
  G : ℕ → Type v
  [group : ∀ n, AddCommGroup (G n)]
  d : ∀ n, G n →+ G (n + 1)
  dd : ∀ n x, d (n + 1) (d n x) = 0
  N : ∀ n, Set K → AddSubgroup (G n)
  res : ∀ {n S T}, domain T ⊆ domain S → N n S ≤ N n T
  loc : ∀ {n S x}, (∀ V ∈ domain S, x ∈ N n V) → x ∈ N n S
  fin : ∀ {n S x}, x ∈ N n S → ∃ T ⊆ S, T.Finite ∧ x ∈ N n T
  map : ∀ {n S x}, x ∈ N n S → d n x ∈ N (n + 1) S
  patch : ∀ {n} (S T : Set K) {x}, x ∈ N n (S ∪ T) → ∃ y ∈ N n S, x - y ∈ N n T

attribute [instance] Complex.group

namespace Complex

variable {K : Type u} [Field K] (C : Complex.{u, v} K)

/- A cochain becomes a boundary on the indicated domain. -/
def Boundary (S : Set K) {n : ℕ} (x : C.G (n + 1)) : Prop :=
  ∃ y, x - C.d n y ∈ C.N (n + 1) S

/- Exactness at the specified positive degree. -/
def ExactAt (S : Set K) (n : ℕ) : Prop :=
  ∀ x : C.G (n + 1), C.d (n + 1) x ∈ C.N (n + 2) S → C.Boundary S x

/- Vanishing of all positive cohomology on a domain. -/
def Exact (S : Set K) : Prop := ∀ n, C.ExactAt S n

/- A cycle of degree zero on the intersection of two domains splits as a sum of cycles
from the two domains, which are defined by the test sets `S` and `T`. -/
def Splits (S T : Set K) : Prop := ∀ x : C.G 0, C.d 0 x ∈ C.N 1 (S ∪ T) →
  ∃ y, C.d 0 y ∈ C.N 1 S ∧ C.d 0 (x - y) ∈ C.N 1 T

/- At a positive degree, exactness on an intersection implies splitting of cycles. -/
theorem splits_of_exact {n : ℕ} (S T : Set K) (h : C.ExactAt (S ∪ T) n)
    (x : C.G (n + 1)) (hx : C.d _ x ∈ C.N _ (S ∪ T)) :
    ∃ y, C.d _ y ∈ C.N (n + 2) S ∧ C.d _ (x - y) ∈ C.N (n + 2) T := by
  obtain ⟨z, hz⟩ := h x hx
  obtain ⟨a, ha, hb⟩ := C.patch S T hz
  refine ⟨C.d n z + a, ?_, ?_⟩
  · rw [map_add, C.dd, zero_add]
    exact C.map ha
  · rw [← sub_sub]
    exact C.map hb

lemma boundary_union {n : ℕ} {A S T : Set K} (h : domain S ∪ domain T = domain A)
    (x : C.G (n + 1)) (hs : C.Boundary S x) (ht : C.Boundary T x)
    (split : ∀ y : C.G n, C.d n y ∈ C.N _ (S ∪ T) →
      ∃ z, C.d n z ∈ C.N _ S ∧ C.d n (y - z) ∈ C.N _ T) : C.Boundary A x := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have hv : C.d n (a - b) ∈ C.N _ (S ∪ T) := by
    rw [map_sub, show C.d n a - C.d n b = (x - C.d n b) - (x - C.d n a) by abel]
    exact sub_mem (C.res (domain_anti Set.subset_union_right) hb)
      (C.res (domain_anti Set.subset_union_left) ha)
  obtain ⟨z, hz, hw⟩ := split _ hv
  refine ⟨a - z, C.loc fun V hV => ?_⟩
  rw [← h] at hV
  rcases hV with hV | hV
  · apply C.res (domain_anti hV)
    rw [map_sub, ← sub_add]
    exact add_mem ha hz
  · apply C.res (domain_anti hV)
    rw [show a - z = b + (a - b - z) by abel, map_add, ← sub_sub]
    exact sub_mem hb hw

lemma boundary_fin {n : ℕ} {A S : Set K} {x : C.G (n + 1)} (h : C.Boundary (S ∪ A) x) :
    ∃ T ⊆ S, T.Finite ∧ ∀ U, T ⊆ U → U ⊆ S → C.Boundary (U ∪ A) x := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨T, ht, hf, hT⟩ := C.fin ha
  refine ⟨T ∩ S, Set.inter_subset_right, hf.inter_of_left _, fun U hu _ =>
    ⟨a, C.res (domain_anti ?_) hT⟩⟩
  exact fun y hy => (ht hy).imp_left fun h => hu ⟨hy, h⟩

/- If the permitted cuts split sections and decide all local lifting problems at the
ends of the cuts, every positive degree is exact. -/
theorem exact_of_cuts {A L : Set K}
    (split : ∀ S ⊆ L, ∀ z ∈ L, z⁻¹ ∈ L → C.Splits (insert z (S ∪ A)) (insert z⁻¹ (S ∪ A)))
    (last : ∀ S ⊆ L, (∀ z ∈ L, z⁻¹ ∈ L → z ∈ S ∨ z⁻¹ ∈ S) → C.Exact (S ∪ A)) :
    C.Exact A := by
  suffices ∀ n, ∀ T ⊆ L, C.ExactAt (T ∪ A) n from
    fun n => by simpa using this n ∅ (Set.empty_subset _)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T ht x hx
    apply induction_cuts (A := T ∪ A) (L := L) (fun S => C.Boundary S x)
    · exact fun _ _ => C.boundary_fin
    · intro S hs z hz hi h₁ h₂
      apply C.boundary_union (domain_union (S ∪ (T ∪ A)) z) x h₁ h₂
      cases n with
      | zero =>
        rw [← Set.union_assoc]
        exact split _ (Set.union_subset hs ht) z hz hi
      | succ n =>
        apply C.splits_of_exact
        have he : insert z (S ∪ (T ∪ A)) ∪ insert z⁻¹ (S ∪ (T ∪ A)) =
            insert z (insert z⁻¹ (S ∪ T)) ∪ A := by
          ext
          simp only [Set.mem_insert_iff, Set.mem_union]
          tauto
        rw [he]
        exact ih n (Nat.lt_succ_self n) _ (Set.insert_subset hz
          (Set.insert_subset hi (Set.union_subset hs ht)))
    · intro S hs hS
      rw [← Set.union_assoc]
      apply last _ (Set.union_subset hs ht) (fun z hz hi =>
        (hS z hz hi).imp Or.inl Or.inl) n x
      rw [Set.union_assoc]
      exact C.res (domain_anti Set.subset_union_right) hx

end Complex

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Bounds for products of affine linear pencils over a valuation ring -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u

variable {K : Type u} [Field K]

/- Local coordinate data. A function regular on the chart of a coordinate has a
constant term modulo that coordinate. Among finitely many coordinates one can choose
one in which every other has integral slope. -/
structure Line (A P : Set K) : Prop where
  ne : ∀ u ∈ P, u ≠ 0
  expand : ∀ u ∈ P, ∀ x ∈ regular (insert u A), ∃ c ∈ regular A,
    ∃ y ∈ regular (insert u A), x = c + u * y
  choose : ∀ S ⊆ P, S.Finite → S.Nonempty → ∃ u ∈ S, ∀ v ∈ S,
    ∃ a b : K, b ∈ regular A ∧ (a ∈ regular A ∨ a⁻¹ ∈ regular A) ∧ v = a + u * b

namespace Line

variable {A P : Set K}

def weight (W : ValuationSubring K) (v : K) : W.ValueGroup := max 1 (W.valuation v)

def bound (W : ValuationSubring K) (l : List (K × K)) : W.ValueGroup :=
  (l.map (fun p => weight W p.1)).prod

def scale (l : List (K × K)) : K := (l.map Prod.snd).prod

lemma inside {u v a b : K} (hb : b ∈ regular A) (he : v = a + u * b)
    (W : ValuationSubring K) (hW : W ∈ domain (insert u A)) :
    weight W v = max 1 (W.valuation a) := by
  have ht : W.valuation (u * b) ≤ 1 := (W.valuation_le_one_iff _).mpr
    (mul_mem (hW (Set.mem_insert ..)) (mem_regular.mp hb W (domain_anti (Set.subset_insert ..) hW)))
  unfold weight
  apply le_antisymm
  · refine max_le (le_max_left ..) ?_
    rw [he]
    exact (W.valuation.map_add ..).trans (max_le (le_max_right ..) (ht.trans (le_max_left ..)))
  · refine max_le (le_max_left ..) ?_
    rw [show a = v - u * b by rw [he, add_sub_cancel_right]]
    exact (W.valuation.map_sub ..).trans (max_le (le_max_right ..) (ht.trans (le_max_left ..)))

lemma pivot {R : Subring K} {u v s : K} (hs : s ∈ R) (hv : s * v ∈ R)
    (h : ∃ a b : K, b ∈ regular A ∧ (a ∈ regular A ∨ a⁻¹ ∈ regular A) ∧ v = a + u * b) :
    ∃ d p : K, d ≠ 0 ∧ s * p ∈ R ∧ (∀ W : ValuationSubring K, W.valuation p ≤ weight W v) ∧
      (∀ W ∈ domain (insert u A), weight W v = W.valuation d) ∧
      ∃ y ∈ regular (insert u A), p / d = 1 + u * y := by
  obtain ⟨a, b, hb, ha, he⟩ := h
  by_cases ha' : a ∈ regular A
  · refine ⟨1, 1, one_ne_zero, by simpa, fun W => ?_, fun W hW => ?_, 0, zero_mem _, by simp⟩
    · rw [map_one]; exact le_max_left ..
    · rw [inside hb he W hW, map_one]
      exact max_eq_left ((W.valuation_le_one_iff _).mpr (mem_regular.mp ha' W
        (domain_anti (Set.subset_insert ..) hW)))
  · have ha₀ : a ≠ 0 := fun h => ha' (h ▸ zero_mem _)
    have hi := ha.resolve_left ha'
    refine ⟨a, v, ha₀, hv, fun W => le_max_right .., fun W hW => ?_, b * a⁻¹, ?_, ?_⟩
    · rw [inside hb he W hW]
      have hle : W.valuation a⁻¹ ≤ 1 := (W.valuation_le_one_iff _).mpr (mem_regular.mp hi W
        (domain_anti (Set.subset_insert ..) hW))
      apply max_eq_right
      calc
        1 = W.valuation a⁻¹ * W.valuation a := by rw [← map_mul, inv_mul_cancel₀ ha₀, map_one]
        _ ≤ 1 * W.valuation a := mul_le_mul_of_nonneg_right hle zero_le
        _ = _ := one_mul _
    · exact mem_regular.mpr fun W hW => mem_regular.mp (mul_mem hb hi) W
        (domain_anti (Set.subset_insert ..) hW)
    · rw [he, add_div, div_self ha₀, div_eq_mul_inv, mul_assoc]

lemma pivots {R : Subring K} {u : K} (l : List (K × K))
    (hr : ∀ p ∈ l, p.2 ∈ R ∧ p.2 * p.1 ∈ R)
    (h : ∀ p ∈ l, ∃ a b : K, b ∈ regular A ∧ (a ∈ regular A ∨ a⁻¹ ∈ regular A) ∧
      p.1 = a + u * b) :
    ∃ d p : K, d ≠ 0 ∧ scale l * p ∈ R ∧ (∀ W : ValuationSubring K, W.valuation p ≤ bound W l) ∧
      (∀ W ∈ domain (insert u A), bound W l = W.valuation d) ∧
      ∃ y ∈ regular (insert u A), p / d = 1 + u * y := by
  induction l with
  | nil => exact ⟨1, 1, one_ne_zero, by simp [scale], by simp [bound], by simp [bound],
      0, zero_mem _, by simp⟩
  | cons z l ih =>
    obtain ⟨c, q, hc, hq, hq', he, y, hy, hey⟩ := pivot (hr z (by simp)).1 (hr z (by simp)).2
      (h z (by simp))
    obtain ⟨d, p, hd, hp, hp', he', w, hw, hew⟩ := ih
      (fun a ha => hr a (List.mem_cons_of_mem _ ha)) (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hu : u ∈ regular (insert u A) := mem_regular.mpr fun W hW => hW (Set.mem_insert ..)
    refine ⟨c * d, q * p, mul_ne_zero hc hd, ?_, fun W => ?_, fun W hW => ?_,
      y + w + u * y * w, add_mem (add_mem hy hw) (mul_mem (mul_mem hu hy) hw), ?_⟩
    · change z.2 * scale l * (q * p) ∈ R
      rw [mul_mul_mul_comm]
      exact mul_mem hq hp
    · rw [map_mul]
      exact mul_le_mul (hq' W) (hp' W) zero_le zero_le
    · change weight W z.1 * bound W l = _
      rw [he W hW, he' W hW, map_mul]
    · rw [← div_mul_div_comm, hey, hew]; ring

lemma remove {R : Subring K} (line : Line A P) (hR : regular A ≤ R)
    (u : K) (hu : u ∈ P) (l : List (K × K))
    (hr : ∀ p ∈ l, p.2 ∈ R ∧ p.2 * p.1 ∈ R)
    (h : ∀ p ∈ l, ∃ a b : K, b ∈ regular A ∧ (a ∈ regular A ∨ a⁻¹ ∈ regular A) ∧
      p.1 = a + u * b) (x : K)
    (hx : ∀ W ∈ domain A, W.valuation x ≤ weight W u * bound W l) :
    ∃ z, scale l * z ∈ R ∧ ∀ W ∈ domain A, W.valuation ((x - z) / u) ≤ bound W l := by
  obtain ⟨d, p, hd, hp, hp', he, y, hy, hey⟩ := pivots l hr h
  have hxd : x / d ∈ regular (insert u A) := by
    apply mem_regular.mpr
    intro W hW
    have hu' : W.valuation u ≤ 1 := (W.valuation_le_one_iff _).mpr (hW (Set.mem_insert ..))
    have hle := hx W (domain_anti (Set.subset_insert ..) hW)
    rw [weight, max_eq_left hu', one_mul, he W hW] at hle
    rw [← W.valuation_le_one_iff, W.valuation.map_div]
    exact (div_le_one₀ (lt_of_le_of_ne zero_le (W.valuation.ne_zero_iff.mpr hd).symm)).mpr hle
  obtain ⟨c, hc, w, hw, hw'⟩ := line.expand u hu _ hxd
  have hu₀ := line.ne u hu
  refine ⟨c * p, ?_, fun W hW => ?_⟩
  · rw [mul_left_comm]
    exact mul_mem (hR hc) hp
  by_cases hu' : u ∈ W
  · have hv : W ∈ domain (insert u A) := Set.insert_subset hu' hW
    have heq : (x - c * p) / u = (w - c * y) * d := by
      have ex := (div_eq_iff hd).mp hw'
      have ep := (div_eq_iff hd).mp hey
      rw [ex, ep, div_eq_iff hu₀]
      ring
    rw [heq, map_mul, he W hv]
    have hle : W.valuation (w - c * y) ≤ 1 := (W.valuation_le_one_iff _).mpr
      (sub_mem (mem_regular.mp hw W hv) (mul_mem (mem_regular.mp hc W hW) (mem_regular.mp hy W hv)))
    exact (mul_le_mul_of_nonneg_right hle zero_le).trans (one_mul _).le
  · have hu' : 1 < W.valuation u := lt_of_not_ge (fun h => hu' ((W.valuation_le_one_iff _).mp h))
    rw [W.valuation.map_div, div_le_iff₀ (zero_lt_one.trans hu'), mul_comm (bound W l)]
    apply (W.valuation.map_sub ..).trans
    refine max_le (by simpa only [weight, max_eq_right hu'.le] using hx W hW) ?_
    rw [map_mul]
    exact mul_le_mul (((W.valuation_le_one_iff _).mpr (mem_regular.mp hc W hW)).trans hu'.le)
      (hp' W) zero_le zero_le

lemma select (line : Line A P) (l : List (K × K)) (hl : l ≠ [])
    (h : ∀ z ∈ l, z.1 ∈ P) :
    ∃ z r, l.Perm (z :: r) ∧ z.1 ∈ P ∧ ∀ p ∈ r,
      ∃ a b : K, b ∈ regular A ∧ (a ∈ regular A ∨ a⁻¹ ∈ regular A) ∧ p.1 = a + z.1 * b := by
  classical
  let S := Prod.fst '' {z | z ∈ l}
  obtain ⟨q, r, eq⟩ := List.exists_cons_of_ne_nil hl
  have hs : S ⊆ P := by rintro _ ⟨z, hz, rfl⟩; exact h z hz
  have hf : S.Finite := (List.finite_toSet l).image _
  obtain ⟨u, ⟨z, hz, rfl⟩, hu⟩ := line.choose S hs hf ⟨q.1, q, by simp [eq], rfl⟩
  exact ⟨z, l.erase z, List.perm_cons_erase hz, h _ hz, fun p hp =>
    hu _ ⟨p, List.mem_of_mem_erase hp, rfl⟩⟩

lemma descend {R : Subring K} (line : Line A P) (hR : regular A ≤ R)
    (l : List (K × K)) (h : ∀ z ∈ l, z.1 ∈ P ∧ z.2 ∈ R ∧ z.2 * z.1 ∈ R)
    (x : K) (hx : ∀ W ∈ domain A, W.valuation x ≤ bound W l) : scale l * x ∈ R := by
  induction l using (measure List.length).wf.induction generalizing x with
  | h l ih =>
    by_cases hl : l = []
    · subst l
      rw [scale, List.map_nil, List.prod_nil, one_mul]
      exact hR (mem_regular.mpr fun W hw => (W.valuation_le_one_iff _).mp (hx W hw))
    obtain ⟨z, r, e, hz, hv⟩ := select line l hl fun p hp => (h p hp).1
    have hr : ∀ z ∈ r, z.1 ∈ P ∧ z.2 ∈ R ∧ z.2 * z.1 ∈ R := fun a ha =>
      h a (e.mem_iff.mpr (List.mem_cons_of_mem _ ha))
    have h₁ (W : ValuationSubring K) (hw : W ∈ domain A) :
        W.valuation x ≤ weight W z.1 * bound W r := by
      have hh := hx W hw
      unfold bound at hh
      rw [(e.map _).prod_eq] at hh
      exact hh
    obtain ⟨a, ha, hy⟩ := remove line hR _ hz r (fun t ht => (hr t ht).2) hv x h₁
    have hlt : r.length < l.length := by
      rw [e.length_eq, List.length_cons]
      exact Nat.lt_succ_self _
    have hq := ih r hlt hr _ hy
    have hz' := (h z (e.mem_iff.mpr (List.mem_cons_self ..))).2
    have hscale : scale l = z.2 * scale r := (e.map Prod.snd).prod_eq
    rw [hscale, show z.2 * scale r * x = z.2 * (scale r * a) +
      z.2 * z.1 * (scale r * ((x - a) / z.1)) by
        have hn := line.ne z.1 hz
        field_simp
        ring]
    exact add_mem (mul_mem hz'.1 ha) (mul_mem hz'.2 hq)

def cost (W : ValuationSubring K) (l : List (K × K)) : W.ValueGroup :=
  W.valuation (scale l) * bound W l

def Good (P : Set K) (R : Subring K) (l : List (K × K)) : Prop :=
  (∀ z ∈ l, z.1 ∈ P ∧ z.2 ∈ R ∧ z.2 * z.1 ∈ R) ∧ ∀ W, 1 ≤ cost W l

lemma cost_append (W : ValuationSubring K) (l r : List (K × K)) :
    cost W (l ++ r) = cost W l * cost W r := by
  simp only [cost, scale, bound, List.map_append, List.prod_append, map_mul]
  rw [mul_mul_mul_comm]

lemma good_append {R : Subring K} {l r : List (K × K)} (hl : Good P R l)
    (hr : Good P R r) : Good P R (l ++ r) := by
  refine ⟨fun z hz => (List.mem_append.mp hz).elim (hl.1 z) (hr.1 z), fun W => ?_⟩
  rw [cost_append]
  exact one_le_mul_of_one_le_of_one_le (hl.2 _) (hr.2 _)

lemma cost_left {R : Subring K} {l r : List (K × K)} (hr : Good P R r)
    (W : ValuationSubring K) : cost W l ≤ cost W (l ++ r) := by
  rw [cost_append]
  exact le_mul_of_one_le_right zero_le (hr.2 _)

lemma cost_right {R : Subring K} {l r : List (K × K)} (hl : Good P R l)
    (W : ValuationSubring K) : cost W r ≤ cost W (l ++ r) := by
  rw [cost_append]
  exact le_mul_of_one_le_left zero_le (hl.2 _)

def Bounded (A P : Set K) (R : Subring K) (x : K) : Prop :=
  ∃ l, Good P R l ∧ ∀ W ∈ domain A, W.valuation x ≤ cost W l

lemma cost_nil (W : ValuationSubring K) : cost W [] = 1 := by simp [cost, scale, bound]

lemma bounded_constant {R : Subring K} {x : K} (h : x ∈ regular A) : Bounded A P R x := by
  refine ⟨[], ⟨by simp, fun W => (cost_nil W).ge⟩, fun W hw => ?_⟩
  rw [cost_nil, W.valuation_le_one_iff]
  exact mem_regular.mp h W hw

lemma bounded_linear {R : Subring K} {x : K} (line : Line A P) (hr : x ∈ R)
    (h : x ∈ P ∨ x⁻¹ ∈ P) : Bounded A P R x := by
  rcases h with h | h
  · refine ⟨[(x, 1)], ⟨?_, fun W => ?_⟩, fun W _ => ?_⟩
    · simpa using And.intro h hr
    · simp [cost, scale, bound, weight]
    · simp [cost, scale, bound, weight]
  · have hx : x ≠ 0 := by intro e; exact line.ne _ h (by rw [e, inv_zero])
    refine ⟨[(x⁻¹, x)], ⟨?_, fun W => ?_⟩, fun W _ => ?_⟩
    · simpa [mul_inv_cancel₀ hx] using And.intro h hr
    · simp only [cost, scale, bound, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      calc
        1 = W.valuation x * W.valuation x⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) zero_le
    · simp only [cost, scale, bound, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      exact le_mul_of_one_le_right zero_le (le_max_left ..)

lemma bounded_closure (line : Line A P) {S : Set K} (hs : ∀ x ∈ S, x ∈ P ∨ x⁻¹ ∈ P)
    {x : K} (hx : x ∈ Subring.closure (S ∪ A)) : Bounded A P (Subring.closure (S ∪ A)) x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact bounded_linear line (Subring.subset_closure (Or.inl hx)) (hs x hx)
    · exact bounded_constant (mem_regular.mpr fun _ h => h hx)
  | zero => exact bounded_constant (zero_mem _)
  | one => exact bounded_constant (one_mem _)
  | add x y _ _ ih jh =>
    obtain ⟨l, hl, hx⟩ := ih
    obtain ⟨r, hr, hy⟩ := jh
    exact ⟨l ++ r, good_append hl hr, fun W hw => (W.valuation.map_add ..).trans
      (max_le ((hx W hw).trans (cost_left hr W)) ((hy W hw).trans (cost_right hl W)))⟩
  | neg x _ ih =>
    obtain ⟨l, hl, hx⟩ := ih
    exact ⟨l, hl, fun W hw => by rw [W.valuation.map_neg]; exact hx W hw⟩
  | mul x y _ _ ih jh =>
    obtain ⟨l, hl, hx⟩ := ih
    obtain ⟨r, hr, hy⟩ := jh
    refine ⟨l ++ r, good_append hl hr, fun W hw => ?_⟩
    rw [map_mul, cost_append]
    exact mul_le_mul (hx W hw) (hy W hw) zero_le zero_le

lemma bounded_all {R : Subring K} {s : Set K} (hf : s.Finite)
    (h : ∀ x ∈ s, Bounded A P R x) :
    ∃ l, Good P R l ∧ ∀ W ∈ domain A, ∀ x ∈ s, W.valuation x ≤ cost W l := by
  induction s, hf using Set.Finite.induction_on with
  | empty => exact ⟨[], ⟨by simp, fun W => (cost_nil W).ge⟩, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨l, hl, hx⟩ := h x (Set.mem_insert ..)
    obtain ⟨r, hr, hy⟩ := ih (fun y h' => h y (Set.mem_insert_of_mem _ h'))
    refine ⟨l ++ r, good_append hl hr, ?_⟩
    rintro W hw y (rfl | h')
    · exact (hx W hw).trans (cost_left hr W)
    · exact (hy W hw y h').trans (cost_right hl W)

open Polynomial in
lemma bounded_integral {R : Subring K} {x : K} (hx : IsIntegral R x)
    (h : ∀ y ∈ R, Bounded A P R y) : Bounded A P R x := by
  obtain ⟨p, hp, he⟩ := hx
  let f := algebraMap R K
  let s := (fun i => f (p.coeff i)) '' (Finset.range p.natDegree : Set ℕ)
  have hf : s.Finite := (Finset.finite_toSet _).image _
  obtain ⟨l, hl, hle⟩ := bounded_all hf (A := A) (P := P) (R := R)
    (by rintro _ ⟨i, -, rfl⟩; exact h _ (p.coeff i).2)
  refine ⟨l, hl, fun W hw => ?_⟩
  by_contra! hgt
  have h1 := (hl.2 W).trans_lt hgt
  have hx0 := zero_lt_one.trans h1
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at he
  have ht : W.valuation (∑ i ∈ Finset.range p.natDegree, f (p.coeff i) * x ^ i) <
      W.valuation x ^ p.natDegree := by
    apply W.valuation.map_sum_lt (pow_pos hx0 _).ne'
    intro i hi
    rw [map_mul, map_pow]
    have hlt := (hle W hw _ ⟨i, hi, rfl⟩).trans_lt hgt
    refine (mul_lt_mul_of_pos_right hlt (pow_pos hx0 i)).trans_le ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1.le (Finset.mem_range.mp hi)
  unfold f at ht
  rw [he, W.valuation.map_neg, map_pow] at ht
  exact lt_irrefl _ ht

/- Adjoining an arbitrary set of linear coordinates or their reciprocals to the ring
of constants gives the whole ring of regular functions on the corresponding domain. -/
theorem generation (line : Line A P) {S : Set K} (hs : ∀ x ∈ S, x ∈ P ∨ x⁻¹ ∈ P)
    (ha : regular A ≤ Subring.closure (S ∪ A)) : regular (S ∪ A) = Subring.closure (S ∪ A) := by
  apply le_antisymm
  · intro x hx
    rw [regular_eq] at hx
    obtain ⟨l, hl, hle⟩ := bounded_integral (A := A) (P := P)
      (show IsIntegral (Subring.closure (S ∪ A)) x from hx) (fun _ => bounded_closure line hs)
    have hscale : scale l ≠ 0 := by
      intro e
      have h := hl.2 ⊤
      rw [cost, e, map_zero, zero_mul] at h
      exact (not_le.mpr zero_lt_one) h
    rw [← mul_div_cancel₀ x hscale]
    apply descend line ha l hl.1
    intro W hw
    rw [W.valuation.map_div, div_le_iff₀ (lt_of_le_of_ne zero_le
      (W.valuation.ne_zero_iff.mpr hscale).symm), mul_comm]
    exact hle W hw
  · exact Subring.closure_le.mpr fun _ h => mem_regular.mpr fun _ hw => hw h

end Line

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Affine coordinates on a rational function field over a valued field -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open Polynomial IntermediateField

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/- The linear coordinates of the rational line, varying the centre and radius. -/
def coordinates (K : Type u) [Field K] [Algebra K L] (t : L) : Set L :=
  {x | ∃ a r : K, r ≠ 0 ∧ x = (t - algebraMap K L a) / algebraMap K L r}

lemma change_coordinate {t u : L} (ht : Transcendental K t)
    (hg : K⟮t⟯ = ⊤) (hu : u ∈ coordinates K t) : Transcendental K u ∧ K⟮u⟯ = ⊤ := by
  obtain ⟨a, r, hr, he⟩ := hu
  have eq : t = u * algebraMap K L r + algebraMap K L a := by
    rw [he, div_mul_cancel₀ _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hr),
      sub_add_cancel]
  constructor
  · intro h
    apply ht
    rw [eq]
    exact (h.mul (isAlgebraic_algebraMap r)).add (isAlgebraic_algebraMap a)
  · apply top_unique
    rw [← hg, adjoin_simple_le_iff]
    rw [eq]
    exact add_mem (mul_mem (mem_adjoin_simple_self K u) (K⟮u⟯.algebraMap_mem r))
      (K⟮u⟯.algebraMap_mem a)

lemma fraction_field {u : L} (hg : K⟮u⟯ = ⊤) (V : ValuationSubring K)
    (R : Subring L) (hu : u ∈ R) (h : algebraMap K L '' (V : Set K) ⊆ R) :
    IsFractionRing R L := by
  let M := Subfield.closure (R : Set L)
  have hk : ∀ a : K, algebraMap K L a ∈ M := by
    intro a
    rcases V.mem_or_inv_mem a with ha | ha
    · exact Subfield.subset_closure (h ⟨_, ha, rfl⟩)
    · have ha' : algebraMap K L a⁻¹ ∈ M := Subfield.subset_closure (h ⟨_, ha, rfl⟩)
      rwa [map_inv₀, inv_mem_iff] at ha'
  let B : IntermediateField K L := { M with algebraMap_mem' := hk }
  have hb : K⟮u⟯ ≤ B := adjoin_simple_le_iff.mpr (Subfield.subset_closure hu)
  rw [hg] at hb
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ M := hb (IntermediateField.mem_top ..)
  obtain ⟨x, hx, y, hy, hxy⟩ := Subfield.mem_closure_iff.mp hz
  rw [Subring.closure_eq] at hx hy
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy.symm⟩

/- The regular functions above the affine line over a valuation ring are precisely
the polynomials in its coordinate with coefficients in the valuation ring. -/
theorem polynomial_ring (V : ValuationSubring K) {u : L} (ht : Transcendental K u)
    (hg : K⟮u⟯ = ⊤) :
    regular (insert u (algebraMap K L '' (V : Set K))) = (aeval (R := V) u).range.toSubring := by
  let f := (aeval (R := V) u).toRingHom
  have ht' : Transcendental V u := ht.restrictScalars (IsFractionRing.injective V K)
  have hi : Function.Injective f := transcendental_iff_injective.mp ht'
  have hV : algebraMap K L '' (V : Set K) ⊆ f.range := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨C ⟨a, ha⟩, aeval_C u (⟨a, ha⟩ : V)⟩
  have hu : u ∈ f.range := ⟨X, aeval_X u⟩
  have := fraction_field hg V f.range hu hV
  have : IsIntegrallyClosed f.range := IsIntegrallyClosed.of_equiv
    (RingEquiv.ofBijective f.rangeRestrict
      ⟨fun x y h => hi (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)
  let S := insert u (algebraMap K L '' (V : Set K))
  have hS : Subring.closure S = f.range := by
    apply Subring.closure_eq_of_le (Set.insert_subset hu hV)
    rintro _ ⟨p, rfl⟩
    change aeval u p ∈ Subring.closure S
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
      exact mul_mem (Subring.subset_closure (Or.inr ⟨a, a.2, rfl⟩))
        (pow_mem (Subring.subset_closure (Set.mem_insert ..)) _)
  change regular S = f.range
  rw [regular_eq, hS]
  exact SetLike.ext fun x => IsIntegrallyClosed.isIntegral_iff.trans
    ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

lemma expansion (V : ValuationSubring K) {u : L} (ht : Transcendental K u)
    (hg : K⟮u⟯ = ⊤) : let A := algebraMap K L '' (V : Set K)
    ∀ x ∈ regular (insert u A), ∃ c ∈ regular A, ∃ y ∈ regular (insert u A), x = c + u * y := by
  dsimp only
  rw [polynomial_ring V ht hg]
  rintro _ ⟨p, rfl⟩
  refine ⟨algebraMap V L (p.coeff 0), mem_regular.mpr fun W hW =>
    hW ⟨_, (p.coeff 0).2, rfl⟩, aeval u p.divX, ⟨_, rfl⟩, ?_⟩
  have he := congrArg (aeval (R := V) u) p.X_mul_divX_add
  rw [map_add, map_mul, aeval_X, aeval_C, add_comm] at he
  exact he.symm

lemma choose_coordinate (V : ValuationSubring K) (t : L) :
    let A := algebraMap K L '' (V : Set K)
    ∀ S ⊆ coordinates K t, S.Finite → S.Nonempty → ∃ u ∈ S, ∀ v ∈ S,
      ∃ a b : L, b ∈ regular A ∧ (a ∈ regular A ∨ a⁻¹ ∈ regular A) ∧ v = a + u * b := by
  classical
  intro A S hs hf hn
  choose a r hr he using fun x : S => show ∃ a r : K, r ≠ 0 ∧
    x.1 = (t - algebraMap K L a) / algebraMap K L r from hs x.2
  have : Fintype S := hf.fintype
  have : Nonempty S := hn.to_subtype
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ (fun x => V.valuation (r x))
    Finset.univ_nonempty
  refine ⟨x, x.2, fun y hy => ?_⟩
  let z : S := ⟨y, hy⟩
  obtain ⟨c, hc⟩ := (V.valuation_le_iff ..).mp (hx z (Finset.mem_univ _))
  let d := (a x - a z) / r z
  have hreg : ∀ b ∈ V, algebraMap K L b ∈ regular A := fun b hb =>
    mem_regular.mpr fun _ hw => hw ⟨b, hb, rfl⟩
  refine ⟨algebraMap K L d, algebraMap K L c, hreg _ c.2, ?_, ?_⟩
  · rw [← map_inv₀]
    exact (V.mem_or_inv_mem d).imp (hreg _) (hreg _)
  · change z.1 = _
    have hc' : (c : K) = r x / r z := (eq_div_iff (hr z)).mpr hc
    have hm (w : S) : algebraMap K L (r w) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hr w)
    unfold d
    rw [he z, he x, hc', map_div₀, map_div₀, map_sub]
    field_simp [hm x, hm z]
    ring

/- A transcendental generator and its rescalings satisfy the coordinate axioms for
any valuation ring of the constant field, without a rank or discreteness assumption. -/
theorem line_of_transcendental (V : ValuationSubring K) {t : L} (ht : Transcendental K t)
    (hg : K⟮t⟯ = ⊤) : Line (algebraMap K L '' (V : Set K)) (coordinates K t) where
  ne _ hu := (change_coordinate ht hg hu).1.ne_zero
  expand _ hu := expansion V (change_coordinate ht hg hu).1 (change_coordinate ht hg hu).2
  choose := choose_coordinate V t

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Local rings of fully oriented domains -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u

variable {L : Type u} [Field L]

/- The localisation of a ring of functions at the centre of a valuation, inside the
ambient field. A denominator is allowed if its value is one. -/
def atCentre (R : Subring L) (W : ValuationSubring L) : Subring L where
  carrier := {x | ∃ d ∈ R, W.valuation d = 1 ∧ d * x ∈ R}
  one_mem' := ⟨1, one_mem _, map_one _, by simp⟩
  zero_mem' := ⟨1, one_mem _, map_one _, by simp⟩
  neg_mem' := by
    rintro x ⟨a, ha, h, hx⟩
    exact ⟨a, ha, h, by rw [mul_neg]; exact neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨a, ha, h, hx⟩ ⟨b, hb, i, hy⟩
    refine ⟨a * b, mul_mem ha hb, by rw [map_mul, h, i, one_mul], ?_⟩
    rw [show a * b * (x + y) = b * (a * x) + a * (b * y) by ring]
    exact add_mem (mul_mem hb hx) (mul_mem ha hy)
  mul_mem' := by
    rintro x y ⟨a, ha, h, hx⟩ ⟨b, hb, i, hy⟩
    refine ⟨a * b, mul_mem ha hb, by rw [map_mul, h, i, one_mul], ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hx hy

/- Integral elements of the initial ring give local sections. -/
theorem le_atCentre (R : Subring L) (W : ValuationSubring L) : R ≤ atCentre R W :=
  fun x hx => ⟨1, one_mem _, map_one _, by simpa⟩

/- An element of value one in the localisation is invertible there. -/
theorem inv_atCentre {R : Subring L} {W : ValuationSubring L} {x : L}
    (hx : x ∈ atCentre R W) (h : W.valuation x = 1) : x⁻¹ ∈ atCentre R W := by
  obtain ⟨a, ha, he, hx⟩ := hx
  have hn : x ≠ 0 := W.valuation.ne_zero_iff.mp (h.symm ▸ one_ne_zero)
  exact ⟨a * x, hx, by rw [map_mul, he, h, one_mul], by rwa [mul_inv_cancel_right₀ hn]⟩

/- A domain is oriented if the local ring at each centre contains its valuation ring. -/
def Oriented (A : Set L) : Prop := ∀ W ∈ domain A, W.toSubring ≤ atCentre (regular A) W

/- An overring of an oriented domain is integrally closed. -/
theorem Oriented.closed {A : Set L} (h : Oriented A) (R : Subring L) (hr : regular A ≤ R)
    {x : L} (hx : ∀ W : ValuationSubring L, R ≤ W.toSubring → x ∈ W) : x ∈ R := by
  let I : Ideal R :=
    { carrier := {d | (d : L) * x ∈ R}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change ((a : L) + b) * x ∈ R
        rw [add_mul]
        exact add_mem ha hb
      smul_mem' := by
        intro a b hb
        change (a : L) * b * x ∈ R
        rw [mul_assoc]
        exact mul_mem a.2 hb }
  by_contra hn
  have hi : I ≠ ⊤ := by
    intro e
    have h1 : (1 : L) * x ∈ R := (I.eq_top_iff_one.mp e)
    exact hn (by simpa using h1)
  obtain ⟨W, hW, hm⟩ := I.image_subset_nonunits_valuationSubring hi
  have hw : W ∈ domain A := fun _ ha => hW (hr (mem_regular.mpr fun _ hv => hv ha))
  obtain ⟨d, hd, he, hdx⟩ := h W hw (hx W hW)
  have hlt := W.mem_nonunits_iff.mp (hm ⟨⟨d, hr hd⟩, hr hdx, rfl⟩)
  exact hlt.ne he

section Affine

open Polynomial IntermediateField

variable {K : Type u} [Field K] [Algebra K L]
  {R : Subring L} {W : ValuationSubring L} {t : L}

lemma local_of_sign (hr : R ≤ W.toSubring) {x : L} (h : x ∈ R ∨ x⁻¹ ∈ R)
    (hx : x ∈ W) : x ∈ atCentre R W := by
  rcases h with h | h
  · exact le_atCentre R W h
  by_cases hz : x = 0
  · rw [hz]; exact zero_mem _
  refine ⟨x⁻¹, h, ?_, by rw [inv_mul_cancel₀ hz]; exact one_mem _⟩
  refine le_antisymm ((W.valuation_le_one_iff _).mpr (hr h)) ?_
  calc
    1 = W.valuation x⁻¹ * W.valuation x := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
    _ ≤ W.valuation x⁻¹ * 1 := mul_le_mul_of_nonneg_left ((W.valuation_le_one_iff _).mpr hx) zero_le
    _ = _ := mul_one _

def NormalForm (K : Type u) [Field K] [Algebra K L] (R : Subring L)
    (W : ValuationSubring L) (u x : L) : Prop :=
  ∃ (e : L) (c : K) (n : ℤ), e ∈ atCentre R W ∧ W.valuation e = 1 ∧
    x = e * algebraMap K L c * u ^ n

variable {u x y : L}

lemma NormalForm.const (R : Subring L) (W : ValuationSubring L) (u : L) (c : K) :
    NormalForm K R W u (algebraMap K L c) :=
  ⟨1, c, 0, one_mem _, map_one _, by simp⟩

lemma NormalForm.mul (hx : NormalForm K R W u x) (hy : NormalForm K R W u y) (hu : u ≠ 0) :
    NormalForm K R W u (x * y) := by
  obtain ⟨e, c, n, he, h, rfl⟩ := hx
  obtain ⟨f, d, m, hf, i, rfl⟩ := hy
  refine ⟨e * f, c * d, n + m, mul_mem he hf, by rw [map_mul, h, i, one_mul], ?_⟩
  rw [map_mul, zpow_add₀ hu]
  ring

lemma NormalForm.inv (hx : NormalForm K R W u x) : NormalForm K R W u x⁻¹ := by
  obtain ⟨e, c, n, he, h, rfl⟩ := hx
  refine ⟨e⁻¹, c⁻¹, -n, inv_atCentre he h, by rw [W.valuation.map_inv, h, inv_one], ?_⟩
  rw [map_inv₀, zpow_neg, mul_inv, mul_inv]

lemma ratio_value {a b : L} (hb : b ≠ 0) (h : W.valuation a = W.valuation b) :
    W.valuation (a / b) = 1 := by
  rw [W.valuation.map_div, h, div_self (W.valuation.ne_zero_iff.mpr hb)]

lemma normal_linear (hr : R ≤ W.toSubring)
    (hl : ∀ z ∈ coordinates K t, z ∈ R ∨ z⁻¹ ∈ R) (a b : K)
    (hu : t - algebraMap K L a ≠ 0)
    (hle : W.valuation (t - algebraMap K L a) ≤ W.valuation (t - algebraMap K L b)) :
    NormalForm K R W (t - algebraMap K L a) (t - algebraMap K L b) := by
  let u := t - algebraMap K L a
  let y := t - algebraMap K L b
  let c := a - b
  let d := algebraMap K L c
  have e : y = u + d := by unfold y u d c; rw [map_sub]; ring
  change W.valuation u ≤ W.valuation y at hle
  change u ≠ 0 at hu
  change NormalForm K R W u y
  by_cases hc : c = 0
  · have hy : y = u := by simp [e, d, hc]
    exact ⟨1, 1, 1, one_mem _, map_one _, by simp [hy]⟩
  have hd : d ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
  have hor := hl (u / d) ⟨a, c, hc, rfl⟩
  rcases hle.eq_or_lt with h | h
  · have h1 := ratio_value hu h.symm
    refine ⟨y / u, 1, 1, ?_, h1, by rw [map_one, mul_one, zpow_one, div_mul_cancel₀ _ hu]⟩
    have he : y / u - 1 = (u / d)⁻¹ := by rw [e, add_div, div_self hu, inv_div]; ring
    have hi : y / u ∈ W := (W.valuation_le_one_iff _).mp h1.le
    have hh : y / u - 1 ∈ atCentre R W := by
      apply local_of_sign hr _ (sub_mem hi (one_mem _))
      rw [he, inv_inv]; exact hor.symm
    exact (sub_add_cancel (y / u) 1) ▸ add_mem hh (one_mem _)
  · have hv : W.valuation d = W.valuation y := by
      rw [show d = y + -u by rw [e]; ring]
      exact W.valuation.map_add_eq_of_lt_left (by rwa [W.valuation.map_neg])
    have h1 := ratio_value hd hv.symm
    refine ⟨y / d, c, 0, ?_, h1, by rw [zpow_zero, mul_one]; exact (div_mul_cancel₀ _ hd).symm⟩
    have hi : y / d ∈ W := (W.valuation_le_one_iff _).mp h1.le
    have he : y / d - 1 = u / d := by rw [e, add_div, div_self hd, add_sub_cancel_right]
    have hh : y / d - 1 ∈ atCentre R W := local_of_sign hr (by rw [he]; exact hor)
      (sub_mem hi (one_mem _))
    simpa using add_mem hh (one_mem (atCentre R W))

variable [IsAlgClosed K]

lemma normal_polynomial (hr : R ≤ W.toSubring)
    (hl : ∀ z ∈ coordinates K t, z ∈ R ∨ z⁻¹ ∈ R) (a : K) (p : K[X])
    (hu : t - algebraMap K L a ≠ 0)
    (hle : ∀ b ∈ p.roots, W.valuation (t - algebraMap K L a) ≤ W.valuation (t - algebraMap K L b)) :
    NormalForm K R W (t - algebraMap K L a) (aeval t p) := by
  classical
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C]
  refine (NormalForm.const ..).mul ?_ hu
  generalize p.roots = l at hle ⊢
  induction l using Multiset.induction_on with
  | empty =>
    simpa only [Multiset.map_zero, Multiset.prod_zero, map_one] using
      NormalForm.const R W (t - algebraMap K L a) (1 : K)
  | @cons b l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
    exact (normal_linear hr hl a b hu (hle b (by simp))).mul
      (ih fun z hz => hle z (Multiset.mem_cons_of_mem hz)) hu

lemma normal_rational (hg : K⟮t⟯ = ⊤) (ht : Transcendental K t) (hr : R ≤ W.toSubring)
    (hl : ∀ z ∈ coordinates K t, z ∈ R ∨ z⁻¹ ∈ R) (x : L) :
    ∃ a : K, NormalForm K R W (t - algebraMap K L a) x := by
  classical
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K x (α := t)).mp (by rw [hg]; exact mem_top ..)
  let s := insert 0 (p.roots.toFinset ∪ q.roots.toFinset)
  obtain ⟨a, ha, h⟩ := Finset.exists_min_image s (fun b => W.valuation (t - algebraMap K L b))
    (Finset.insert_nonempty ..)
  have hu : t - algebraMap K L a ≠ 0 := sub_ne_zero.mpr fun he =>
    ht (he.symm ▸ isAlgebraic_algebraMap a)
  refine ⟨a, ?_⟩
  rw [div_eq_mul_inv]
  apply NormalForm.mul _ _ hu
  · exact normal_polynomial hr hl a p hu fun b hb => h b (by simp [s, hb])
  · exact (normal_polynomial hr hl a q hu fun b hb => h b (by simp [s, hb])).inv

lemma mem_pow_root (hr : R ≤ W.toSubring) {z : L} (hs : z ∈ R ∨ z⁻¹ ∈ R)
    {n : ℕ} (hn : 0 < n) (hx : z ^ n ∈ W) : z ^ n ∈ atCentre R W := by
  apply pow_mem
  apply local_of_sign hr hs
  rw [← W.valuation_le_one_iff] at hx ⊢
  rw [map_pow] at hx
  exact le_of_not_gt fun h => (one_lt_pow₀ h hn.ne').not_ge hx

lemma mem_linear_power (hr : R ≤ W.toSubring)
    (hc : ∀ c : K, algebraMap K L c ∈ R ∨ (algebraMap K L c)⁻¹ ∈ R)
    (hl : ∀ z ∈ coordinates K t, z ∈ R ∨ z⁻¹ ∈ R) (a c : K) (n : ℤ)
    (hx : algebraMap K L c * (t - algebraMap K L a) ^ n ∈ W) :
    algebraMap K L c * (t - algebraMap K L a) ^ n ∈ atCentre R W := by
  by_cases h0 : c = 0
  · simp [h0]
  cases n with
  | ofNat n =>
    by_cases hn : n = 0
    · rw [Int.ofNat_eq_natCast, zpow_natCast, hn, pow_zero, mul_one] at hx ⊢
      exact local_of_sign hr (hc c) hx
    obtain ⟨r, he⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero hn)
    have hr₀ : r ≠ 0 := fun e => by rw [e, zero_pow hn, eq_comm, inv_eq_zero] at he; contradiction
    have eq : algebraMap K L c * (t - algebraMap K L a) ^ (Int.ofNat n) =
        ((t - algebraMap K L a) / algebraMap K L r) ^ n := by
      rw [div_pow, ← map_pow, he, map_inv₀, div_inv_eq_mul, mul_comm, Int.ofNat_eq_natCast,
        zpow_natCast]
    rw [eq] at hx ⊢
    exact mem_pow_root hr (hl _ ⟨a, r, hr₀, rfl⟩) (Nat.pos_of_ne_zero hn) hx
  | negSucc n =>
    obtain ⟨r, he⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos n)
    have hr₀ : r ≠ 0 := fun e => by rw [e, zero_pow (Nat.succ_ne_zero _)] at he; exact h0 he.symm
    let z := (t - algebraMap K L a) / algebraMap K L r
    have eq : algebraMap K L c * (t - algebraMap K L a) ^ (Int.negSucc n) = z⁻¹ ^ (n + 1) := by
      unfold z
      rw [inv_div, div_pow, ← map_pow, he, zpow_negSucc, div_eq_mul_inv]
    rw [eq] at hx ⊢
    exact mem_pow_root hr (z := z⁻¹) (by rw [inv_inv]; exact (hl _ ⟨a, r, hr₀, rfl⟩).symm)
      (Nat.succ_pos n) hx

/- Over an algebraically closed constant field, orienting all affine coordinates
suffices to obtain valuation rings at the centres. -/
theorem oriented_of_coordinates (V : ValuationSubring K) (ht : Transcendental K t)
    (hg : K⟮t⟯ = ⊤) {A : Set L} (hA : algebraMap K L '' (V : Set K) ⊆ A)
    (hl : ∀ z ∈ coordinates K t, z ∈ A ∨ z⁻¹ ∈ A) : Oriented A := by
  intro W hW x hx
  change x ∈ W at hx
  have hr : regular A ≤ W.toSubring := fun _ hy => mem_regular.mp hy _ hW
  have h : A ⊆ regular A := fun _ hy => mem_regular.mpr fun _ h => h hy
  have hc (c : K) : algebraMap K L c ∈ regular A ∨ (algebraMap K L c)⁻¹ ∈ regular A := by
    rw [← map_inv₀]
    exact (V.mem_or_inv_mem c).imp (fun h' => h (hA ⟨_, h', rfl⟩)) (fun h' => h (hA ⟨_, h', rfl⟩))
  have hl' : ∀ z ∈ coordinates K t, z ∈ regular A ∨ z⁻¹ ∈ regular A :=
    fun z hz => (hl z hz).imp (fun hz => h hz) (fun hz => h hz)
  obtain ⟨a, e, c, n, he, i, rfl⟩ := normal_rational hg ht hr hl' x
  rw [mul_assoc] at hx ⊢
  rw [← W.valuation_le_one_iff, map_mul, i, one_mul, W.valuation_le_one_iff] at hx
  exact mul_mem he (mem_linear_power hr hc hl' a c n hx)

end Affine

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Exactness on the line over a valuation ring -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u v

variable {L : Type u} [Field L]

/- A flasque resolution of the ring of regular functions over a domain. The common
value of a degree-zero cycle is its value at the generic valuation. -/
structure Resolves (C : Complex.{u, v} L) (A : Set L) (e : C.G 0 →+ L) : Prop where
  exact : ∀ W ∈ domain A, C.Exact W
  image : ∀ {S}, domain S ⊆ domain A → ∀ x, C.d 0 x ∈ C.N 1 S → e x ∈ regular S
  kernel : ∀ {S}, domain S ⊆ domain A → ∀ x, C.d 0 x ∈ C.N 1 S → e x = 0 → x ∈ C.N 0 S
  null : ∀ {S x}, x ∈ C.N 0 S → e x = 0
  lift : ∀ {S}, domain S ⊆ domain A → ∀ a ∈ regular S, ∃ x, C.d 0 x ∈ C.N 1 S ∧ e x = a

variable {C : Complex.{u, v} L} {e : C.G 0 →+ L} {A S T : Set L}

lemma splits_of_sum (h : Resolves C A e) (hs : domain S ⊆ domain A)
    (ht : domain T ⊆ domain A) (sum : ∀ x ∈ regular (S ∪ T),
      ∃ a ∈ regular S, ∃ b ∈ regular T, a + b = x) : C.Splits S T := by
  intro x hx
  have hst := (domain_anti (Set.subset_union_left (s := S) (t := T))).trans hs
  obtain ⟨a, ha, b, hb, he⟩ := sum _ (h.image hst _ hx)
  obtain ⟨u, hu, eu⟩ := h.lift hs a ha
  obtain ⟨v, hv, ev⟩ := h.lift ht b hb
  have hz : x - u - v ∈ C.N 0 (S ∪ T) := by
    apply h.kernel hst
    · rw [map_sub, map_sub]
      exact sub_mem (sub_mem hx (C.res (domain_anti Set.subset_union_left) hu))
        (C.res (domain_anti Set.subset_union_right) hv)
    · rw [map_sub, map_sub, eu, ev, ← he]; abel
  obtain ⟨w, hw, h'⟩ := C.patch S T hz
  refine ⟨u + w, by rw [map_add]; exact add_mem hu (C.map hw), ?_⟩
  rw [show x - (u + w) = (x - u - v - w) + v by abel, map_add]
  exact add_mem (C.map h') hv

lemma linear_sum (R B : Subring L) (z x : L) (hz : z ∈ R) (hi : z⁻¹ ∈ B)
    (hx : x ∈ Subring.closure (insert z (insert z⁻¹ ((R : Set L) ∩ (B : Set L))))) :
    ∃ a ∈ R, ∃ b ∈ B, a + b = x := by
  let H := R.toAddSubgroup ⊔ B.toAddSubgroup
  have ha : ∀ x ∈ R, x ∈ H := fun _ h => (le_sup_left : R.toAddSubgroup ≤ H) h
  have hb : ∀ x ∈ B, x ∈ H := fun _ h => (le_sup_right : B.toAddSubgroup ≤ H) h
  have hm {c : L} (hc : c ∈ R) (hc' : c ∈ B) {y : L} (hy : y ∈ H) : c * y ∈ H := by
    obtain ⟨a, h₁, b, h₂, rfl⟩ := AddSubgroup.mem_sup.mp hy
    rw [mul_add]
    exact H.add_mem (ha _ (mul_mem hc h₁)) (hb _ (mul_mem hc' h₂))
  have h1 (n : ℤ) : z ^ n ∈ H := by
    cases n with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact ha _ (pow_mem hz _)
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hb _ (pow_mem hi _)
  by_cases h0 : z = 0
  · subst z
    rw [inv_zero, Set.insert_eq_of_mem (Set.mem_insert ..), Set.insert_eq_of_mem
      (show (0 : L) ∈ (R : Set L) ∩ (B : Set L) from ⟨zero_mem _, zero_mem _⟩)] at hx
    exact ⟨x, Subring.closure_le.mpr Set.inter_subset_left hx, 0, zero_mem _, add_zero _⟩
  let P (y : L) := ∀ n : ℤ, y * z ^ n ∈ H
  have h : ∀ y : L, P y → P (x * y) := by
    induction hx using Subring.closure_induction with
    | mem a h =>
      intro y hy n
      rcases h with rfl | rfl | ⟨h, h'⟩
      · simpa [zpow_add₀ h0, mul_left_comm, mul_comm, mul_assoc] using hy (n + 1)
      · simpa [zpow_sub₀ h0, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using hy (n - 1)
      · rw [mul_assoc]; exact hm h h' (hy n)
    | zero => intros; intro n; simp
    | one => intro y hy; simpa using hy
    | add a b _ _ ia ib =>
      intro y hy n
      rw [add_mul, add_mul]
      exact H.add_mem (ia y hy n) (ib y hy n)
    | neg a _ ia =>
      intro y hy n
      rw [neg_mul, neg_mul]
      exact H.neg_mem (ia y hy n)
    | mul a b _ _ ia ib => intro y hy; rw [mul_assoc]; exact ia _ (ib y hy)
  exact AddSubgroup.mem_sup.mp (show x ∈ H by simpa using h 1 (by intro n; simpa using h1 n) 0)

lemma subset_regular (S : Set L) : S ⊆ regular S :=
  fun _ h => mem_regular.mpr fun _ hw => hw h

lemma regular_mono (h : S ⊆ T) : regular S ≤ regular T :=
  fun _ hx => mem_regular.mpr fun _ hw => mem_regular.mp hx _ (domain_anti h hw)

lemma domain_reg (S : Set L) : domain (regular S : Set L) = domain S := by
  exact Set.Subset.antisymm (domain_anti (subset_regular _))
    (fun W hw _ hx => mem_regular.mp hx W hw)

lemma same_reg (h : domain S = domain T) : regular S = regular T := by
  ext
  rw [mem_regular, mem_regular, h]

lemma domain_add (A S : Set L) :
    domain (S ∪ (regular A : Set L)) = domain (S ∪ A) := by
  apply Set.Subset.antisymm
    (domain_anti (Set.union_subset_union (Set.Subset.refl S) (subset_regular A)))
  intro W hw
  have hW : W ∈ domain A := domain_anti Set.subset_union_right hw
  exact Set.union_subset (domain_anti Set.subset_union_left hw)
    (show W ∈ domain (regular A : Set L) by rwa [domain_reg])

lemma line_regular {P : Set L} (l : Line A P) : Line (regular A : Set L) P := by
  have h := same_reg (domain_reg A)
  refine ⟨l.ne, ?_, ?_⟩
  · intro u hu
    have he : domain (insert u (regular A : Set L)) = domain (insert u A) := by
      simpa using domain_add A {u}
    rw [same_reg he, h]
    exact l.expand _ hu
  · rw [h]
    exact l.choose

lemma split_cut {z : L} (h : Resolves C A e) (hs : A ⊆ S)
    (hg : regular (insert z (insert z⁻¹ S)) ≤
      Subring.closure (insert z (insert z⁻¹ (regular S : Set L)))) :
    C.Splits (insert z S) (insert z⁻¹ S) := by
  apply splits_of_sum h (domain_anti (hs.trans (Set.subset_insert ..)))
    (domain_anti (hs.trans (Set.subset_insert ..)))
  intro x hx
  have he : insert z S ∪ insert z⁻¹ S = insert z (insert z⁻¹ S) := by ext; simp; tauto
  rw [he] at hx
  apply linear_sum _ _ z x (subset_regular _ (Set.mem_insert ..))
    (subset_regular _ (Set.mem_insert ..))
  apply Subring.closure_mono _ (hg hx)
  exact Set.insert_subset_insert (Set.insert_subset_insert (Set.subset_inter
    (regular_mono (Set.subset_insert ..)) (regular_mono (Set.subset_insert ..))))

/- The valuation complex of an oriented domain is exact in positive degrees. -/
theorem Resolves.exact_oriented (h : Resolves C A e) (hs : A ⊆ S) (ho : Oriented S) :
    C.Exact S := by
  apply C.exact_of_cuts (L := Set.univ)
  · intro T _ z _ _
    apply split_cut h (hs.trans Set.subset_union_right)
    intro x hx
    apply ho.closed _ ((regular_mono (Set.subset_union_right (s := T) (t := S))).trans
      (show regular (T ∪ S) ≤ Subring.closure _ from fun _ ha =>
        Subring.subset_closure (Or.inr (Or.inr ha))))
    intro W hw
    apply mem_regular.mp hx W
    exact Set.insert_subset (hw (Subring.subset_closure (Set.mem_insert ..)))
      (Set.insert_subset (hw (Subring.subset_closure (Or.inr (Set.mem_insert ..))))
        (fun _ ht => hw (Subring.subset_closure (Or.inr (Or.inr (subset_regular _ ht))))) )
  · intro T _ ht
    obtain ⟨V, hv⟩ := valuation_of_orientation (A := T ∪ S) (fun z =>
      (ht z trivial trivial).imp Or.inl Or.inl)
    have hm : V ∈ domain (T ∪ S) := by rw [hv]; exact Set.Subset.rfl
    have he := h.exact V (domain_anti (hs.trans Set.subset_union_right) hm)
    intro n x hx
    obtain ⟨y, hy⟩ := he n x (C.res hv.ge hx)
    exact ⟨y, C.res hv.le hy⟩

lemma split_line {B P S : Set L} (h : Resolves C A e) (l : Line B P)
    (hs : A ⊆ S ∪ B) (hl : ∀ z ∈ S, z ∈ P ∨ z⁻¹ ∈ P) {z : L} (hz : z ∈ P ∨ z⁻¹ ∈ P) :
    C.Splits (insert z (S ∪ B)) (insert z⁻¹ (S ∪ B)) := by
  apply split_cut h hs
  let T := insert z (insert z⁻¹ S)
  have ht : ∀ y ∈ T, y ∈ P ∨ y⁻¹ ∈ P := by
    rintro y (rfl | rfl | hy)
    · exact hz
    · rwa [inv_inv, or_comm]
    · exact hl y hy
  have hreg := (line_regular l).generation ht (by
    rw [same_reg (domain_reg B)]
    exact fun _ hx => Subring.subset_closure (Or.inr hx))
  rw [same_reg (domain_add B T)] at hreg
  rw [← Set.insert_union, ← Set.insert_union, hreg]
  apply Subring.closure_mono
  rintro x ((rfl | rfl | hx) | hx)
  · exact Set.mem_insert ..
  · exact Or.inr (Set.mem_insert ..)
  · exact Or.inr (Or.inr (subset_regular _ (Or.inl hx)))
  · exact Or.inr (Or.inr (regular_mono Set.subset_union_right hx))

open IntermediateField in
/- Over the valuation ring of an algebraically closed field, the inverse image of the
affine line in valuation space has no positive cohomology of regular functions. -/
theorem Resolves.exact_line {K : Type u} [Field K] [IsAlgClosed K] [Algebra K L]
    (V : ValuationSubring K) {t : L} (ht : Transcendental K t) (hg : K⟮t⟯ = ⊤)
    (h : Resolves C A e) (ha : A ⊆ insert t (algebraMap K L '' (V : Set K))) :
    C.Exact (insert t (algebraMap K L '' (V : Set K))) := by
  let P := coordinates K t
  let B := algebraMap K L '' (V : Set K)
  have hp : t ∈ P := ⟨0, 1, one_ne_zero, by simp⟩
  apply C.exact_of_cuts (L := {z | z ∈ P ∨ z⁻¹ ∈ P})
  · intro S hs z hz _
    rw [Set.union_insert, ← Set.insert_union]
    refine split_line h (line_of_transcendental V ht hg) ?_ ?_ hz
    · rw [Set.insert_union, ← Set.union_insert]
      exact ha.trans Set.subset_union_right
    · rintro x (rfl | hx)
      · exact Or.inl hp
      · exact hs hx
  · intro S hs hc
    apply h.exact_oriented (ha.trans Set.subset_union_right)
    apply oriented_of_coordinates V ht hg
      ((Set.subset_insert ..).trans Set.subset_union_right)
    intro z hz
    exact (hc z (Or.inl hz) (Or.inr (by rwa [inv_inv]))).imp Or.inl Or.inl

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Algebraic extensions of valued fields -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u
variable {L : Type u} [Field L] {A : Set L}

lemma atCentre_of_relation {W : ValuationSubring L} {x : L} (hW : W ∈ domain A)
    (hx : x ∈ W) (hn : x ≠ 0) (s : Finset ℕ) (b : ℕ → L)
    (hb : ∀ i ∈ s, b i ∈ regular A) (hu : ∃ i ∈ s, b i = 1)
    (he : ∑ i ∈ s, b i * x ^ i = 0) : x ∈ atCentre (regular A) W := by
  classical
  let U := s.filter fun i => W.valuation (b i) = 1
  have hne : U.Nonempty := by
    obtain ⟨i, hi, hi'⟩ := hu
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, by rw [hi', map_one]⟩⟩
  let m := U.max' hne
  obtain ⟨hm, hm'⟩ := Finset.mem_filter.mp (U.max'_mem hne)
  let P := s.filter fun i => m ≤ i
  let N := s.filter fun i => ¬ m ≤ i
  let t (i : ℕ) := b i * x ^ i / x ^ m
  let d := ∑ i ∈ P, t i
  have ht (i : ℕ) (hi : m ≤ i) : t i = b i * x ^ (i - m) := by
    unfold t
    rw [pow_sub₀ _ hn hi, div_eq_mul_inv, mul_assoc]
  have ht' (i : ℕ) (hi : i < m) : t i * x = b i * (x⁻¹) ^ (m - (i + 1)) := by
    unfold t
    rw [inv_pow, pow_sub₀ _ hn hi, mul_inv, inv_inv, pow_succ, div_eq_mul_inv]
    ring
  have hd : d = -∑ i ∈ N, t i := by
    apply eq_neg_of_add_eq_zero_left
    unfold d P N t
    rw [Finset.sum_filter_add_sum_filter_not]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, he, zero_mul]
  have hd' : W.valuation d = 1 := by
    have hmp : m ∈ P := Finset.mem_filter.mpr ⟨hm, le_rfl⟩
    have hm1 : W.valuation (t m) = 1 := by rw [ht _ le_rfl, Nat.sub_self, pow_zero, mul_one, hm']
    have hlt : W.valuation (∑ i ∈ P.erase m, t i) < 1 := by
      apply W.valuation.map_sum_lt one_ne_zero
      intro i hi
      obtain ⟨h₁, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨his, hmi⟩ := Finset.mem_filter.mp hi
      have hne : W.valuation (b i) ≠ 1 := fun heq => h₁ (le_antisymm
        (Finset.le_max' U i (Finset.mem_filter.mpr ⟨his, heq⟩)) hmi)
      have hlt := lt_of_le_of_ne
        ((W.valuation_le_one_iff _).mpr (mem_regular.mp (hb i his) _ hW)) hne
      rw [ht _ hmi, map_mul]
      exact (mul_le_mul_of_nonneg_left ((W.valuation_le_one_iff _).mpr
        (pow_mem hx _)) zero_le).trans_lt (by rwa [mul_one])
    unfold d
    rw [← Finset.add_sum_erase P t hmp, W.valuation.map_add_eq_of_lt_left (by rwa [hm1]), hm1]
  have hboth (V : ValuationSubring L) (hv : V ∈ domain A) : d ∈ V ∧ d * x ∈ V := by
    rcases V.mem_or_inv_mem x with hi | hi
    · have h : d ∈ V := by
        apply sum_mem
        intro i h
        obtain ⟨hi', hm⟩ := Finset.mem_filter.mp h
        rw [ht _ hm]
        exact mul_mem (mem_regular.mp (hb _ hi') _ hv) (pow_mem hi _)
      exact ⟨h, mul_mem h hi⟩
    · have h : d * x ∈ V := by
        rw [hd, neg_mul, Finset.sum_mul]
        apply neg_mem
        apply sum_mem
        intro i h
        obtain ⟨hi', hm⟩ := Finset.mem_filter.mp h
        rw [ht' _ (lt_of_not_ge hm)]
        exact mul_mem (mem_regular.mp (hb _ hi') _ hv) (pow_mem hi _)
      exact ⟨by simpa [hn] using mul_mem h hi, h⟩
  exact ⟨d, mem_regular.mpr fun V hv => (hboth V hv).1, hd',
    mem_regular.mpr fun V hv => (hboth V hv).2⟩

open Polynomial in
/- Any algebraic extension of a valued field has valuation rings as the local rings of
the integral closure of the original valuation ring. -/
theorem oriented_of_algebraic {K : Type u} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
    (V : ValuationSubring K) (h : algebraMap K L '' (V : Set K) ⊆ A) : Oriented A := by
  classical
  intro W hW x hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem _
  obtain ⟨p, hp, he⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let s := Finset.range (p.natDegree + 1)
  have hs : p.natDegree ∈ s := Finset.self_mem_range_succ _
  obtain ⟨m, hm, hm'⟩ := Finset.exists_max_image s (fun i => V.valuation (p.coeff i)) ⟨_, hs⟩
  have hn : p.coeff m ≠ 0 := by
    intro hz
    have hle := hm' _ hs
    rw [hp.coeff_natDegree, map_one, hz, map_zero] at hle
    exact (not_le.mpr zero_lt_one) hle
  let b (i : ℕ) := algebraMap K L (p.coeff i / p.coeff m)
  apply atCentre_of_relation hW hx hx0 s b
  · intro i hi
    have hle : p.coeff i / p.coeff m ∈ V := by
      rw [← V.valuation_le_one_iff, V.valuation.map_div,
        div_le_one₀ (lt_of_le_of_ne zero_le (V.valuation.ne_zero_iff.mpr hn).symm)]
      exact hm' i hi
    exact mem_regular.mpr fun U hu => hu (h ⟨_, hle, rfl⟩)
  · exact ⟨m, hm, by simp [b, hn]⟩
  · rw [eval₂_eq_sum_range] at he
    unfold b s
    simp_rw [map_div₀, div_mul_eq_mul_div]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, he, zero_mul]

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Comparison of flasque complexes on valuation domains -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains.Complex

universe u v w

variable {K : Type u} [Field K]

/- A cochain map compatible with restriction to each domain. -/
structure Map (C : Complex.{u, v} K) (D : Complex.{u, w} K) where
  f : ∀ n, C.G n →+ D.G n
  res : ∀ {n S x}, x ∈ C.N n S → f n x ∈ D.N n S
  comm : ∀ n x, f (n + 1) (C.d n x) = D.d n (f n x)

namespace Map

variable {C : Complex.{u, v} K} {D : Complex.{u, w} K} (F : Map C D)

/- Isomorphism on the degree-zero cycles of the complex at `W`. -/
structure IsoAt (W : ValuationSubring K) : Prop where
  inj : ∀ x, C.d 0 x ∈ C.N 1 W → F.f 0 x ∈ D.N 0 W → x ∈ C.N 0 W
  surj : ∀ y, D.d 0 y ∈ D.N 1 W → ∃ x, C.d 0 x ∈ C.N 1 W ∧ F.f 0 x - y ∈ D.N 0 W

def prev : ∀ n : ℕ, D.G (n - 1) →+ D.G n
  | 0 => 0
  | n + 1 => D.d n

def null : ∀ n : ℕ, Set K → AddSubgroup (D.G (n - 1))
  | 0, _ => ⊤
  | n + 1, S => D.N n S

def differential (n : ℕ) :
    (C.G n × D.G (n - 1)) →+ (C.G (n + 1) × D.G n) where
  toFun x := (C.d _ x.1, F.f n x.1 - prev (D := D) n x.2)
  map_zero' := by simp
  map_add' := by intro x y; simp; abel

def cone : Complex.{u, max v w} K where
  G n := C.G n × D.G (n - 1)
  d n := F.differential n
  dd := by
    rintro n ⟨x, y⟩
    apply Prod.ext
    · exact C.dd _ _
    · change F.f (n + 1) (C.d n x) - D.d n (F.f n x - prev (D := D) n y) = 0
      rw [F.comm, map_sub, sub_sub_cancel]
      cases n with
      | zero => exact map_zero _
      | succ n => exact D.dd _ _
  N n S := (C.N n S).prod (null (D := D) n S)
  res := by
    rintro n S T h x ⟨hx, hy⟩
    refine ⟨C.res h hx, ?_⟩
    cases n with
    | zero => trivial
    | succ n => exact D.res h hy
  loc := by
    intro n S x h
    refine ⟨C.loc fun W hw => (h W hw).1, ?_⟩
    cases n with
    | zero => trivial
    | succ n => exact D.loc fun W hw => (h W hw).2
  fin := by
    rintro n S ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨T, ht, hf, hT⟩ := C.fin hx
    cases n with
    | zero => exact ⟨T, ht, hf, hT, trivial⟩
    | succ n =>
      obtain ⟨U, hu, hg, hU⟩ := D.fin hy
      exact ⟨T ∪ U, Set.union_subset ht hu, hf.union hg,
        C.res (domain_anti Set.subset_union_left) hT, D.res (domain_anti Set.subset_union_right) hU⟩
  map := by
    rintro n S ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨C.map hx, (D.N n S).sub_mem (F.res hx) ?_⟩
    cases n with
    | zero => exact zero_mem _
    | succ n => exact D.map hy
  patch := by
    rintro n S T ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨a, ha, ha'⟩ := C.patch S T hx
    cases n with
    | zero => exact ⟨(a, 0), ⟨ha, trivial⟩, ha', trivial⟩
    | succ n =>
      obtain ⟨b, hb, hb'⟩ := D.patch S T hy
      exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

lemma cycles_zero {W : ValuationSubring K} (hi : F.IsoAt W)
    (x : F.cone.G 0) (hx : F.cone.d 0 x ∈ F.cone.N 1 W) : x ∈ F.cone.N 0 W := by
  obtain ⟨a, b⟩ := x
  have h : F.f 0 a - 0 ∈ D.N 0 W := hx.2
  rw [sub_zero] at h
  exact ⟨hi.inj a hx.1 h, trivial⟩

lemma cone_local {W : ValuationSubring K} (hi : F.IsoAt W)
    (hc : C.Exact W) (hd : D.Exact W) : F.cone.Exact W := by
  rintro n ⟨x, y⟩ ⟨hx, hy⟩
  change D.G n at y
  obtain ⟨a, ha⟩ := hc n x hx
  have hz : D.d n (F.f n a - y) ∈ D.N _ W := by
    rw [map_sub, ← F.comm]
    have hz := F.res ha
    rw [map_sub] at hz
    change F.f (n + 1) x - D.d n y ∈ D.N _ W at hy
    simpa only [sub_sub_sub_cancel_left] using sub_mem hy hz
  cases n with
  | zero =>
    obtain ⟨b, hb, he⟩ := hi.surj _ hz
    refine ⟨(a - b, (0 : D.G 0)), ?_, ?_⟩
    · change x - C.d 0 (a - b) ∈ C.N 1 W
      rw [map_sub, ← sub_add]
      exact add_mem ha hb
    · change y - (F.f 0 (a - b) - 0) ∈ D.N 0 W
      rw [map_sub, sub_zero, show y - (F.f 0 a - F.f 0 b) = F.f 0 b - (F.f 0 a - y) by abel]
      exact he
  | succ n =>
    obtain ⟨b, hb⟩ := hd n _ hz
    refine ⟨(a, b), ha, ?_⟩
    change y - (F.f (n + 1) a - D.d n b) ∈ D.N _ W
    rw [show y - (F.f (n + 1) a - D.d n b) = -(F.f (n + 1) a - y - D.d n b) by abel]
    exact neg_mem hb

lemma cone_exact {A : Set K}
    (h : ∀ W ∈ domain A, F.IsoAt W ∧ C.Exact W ∧ D.Exact W) : F.cone.Exact A := by
  apply F.cone.exact_of_cuts (L := Set.univ)
  · intro S _ z _ _ x hx
    have hh := F.cone.loc (S := insert z (S ∪ A) ∪ insert z⁻¹ (S ∪ A)) (x := x) fun W hw =>
      F.cycles_zero (h W (fun _ ha => hw (Or.inl (Or.inr (Or.inr ha))))).1 x
        (F.cone.res (domain_anti hw) hx)
    obtain ⟨y, hy, hy'⟩ := F.cone.patch _ _ hh
    exact ⟨y, F.cone.map hy, F.cone.map hy'⟩
  · intro S _ hs
    obtain ⟨W, hw⟩ := valuation_of_orientation (A := S ∪ A) (fun z =>
      (hs z trivial trivial).imp Or.inl Or.inl)
    have hm : W ∈ domain (S ∪ A) := by rw [hw]; exact Set.Subset.rfl
    obtain ⟨hi, hc, hd⟩ := h W (domain_anti Set.subset_union_right hm)
    intro n x hx
    obtain ⟨y, hy⟩ := F.cone_local hi hc hd n x (F.cone.res hw.ge hx)
    exact ⟨y, F.cone.res hw.le hy⟩

/- A local isomorphism on degree-zero cycles of two flasque resolutions induces an
equivalence of their positive vanishing conditions. -/
theorem exact_iff {A : Set K} (h : ∀ W ∈ domain A, F.IsoAt W ∧ C.Exact W ∧ D.Exact W) :
    C.Exact A ↔ D.Exact A := by
  have hcone := F.cone_exact h
  constructor
  · intro hc n y hy
    have hz : F.cone.d (n + 2) (0, y) ∈ F.cone.N (n + 3) A := by
      refine ⟨show C.d (n + 2) 0 ∈ C.N (n + 3) A by simp, ?_⟩
      change F.f (n + 2) 0 - D.d (n + 1) y ∈ D.N (n + 2) A
      rw [map_zero, zero_sub]
      exact neg_mem hy
    obtain ⟨⟨a, b⟩, ha, hb⟩ := hcone (n + 1) (0, y) hz
    change D.G n at b
    change 0 - C.d (n + 1) a ∈ C.N (n + 2) A at ha
    rw [zero_sub, neg_mem_iff] at ha
    change y - (F.f (n + 1) a - D.d n b) ∈ D.N (n + 1) A at hb
    obtain ⟨c, he⟩ := hc n a ha
    have hh := F.res he
    rw [map_sub, F.comm] at hh
    refine ⟨F.f n c - b, ?_⟩
    rw [map_sub, show y - (D.d n (F.f n c) - D.d n b) =
      (y - (F.f (n + 1) a - D.d n b)) + (F.f (n + 1) a - D.d n (F.f n c)) by abel]
    exact add_mem hb hh
  · intro hd n x hx
    have hz : D.d (n + 1) (F.f (n + 1) x) ∈ D.N (n + 2) A := by
      rw [← F.comm]; exact F.res hx
    obtain ⟨y, hy⟩ := hd n _ hz
    obtain ⟨⟨a, _⟩, ha, -⟩ := hcone n (x, y) ⟨hx, hy⟩
    exact ⟨a, ha⟩

/- Composite of two cochain comparisons. -/
def comp {E : Complex.{u, _} K} (G : Map D E) : Map C E where
  f n := (G.f n).comp (F.f n)
  res h := G.res (F.res h)
  comm n x := by simp only [AddMonoidHom.comp_apply, F.comm, G.comm]

/- Vanishing descends along comparisons whose composite is an isomorphism on the
coefficient groups. The middle resolution need not split on cochains. -/
theorem exact_retract {A : Set K} (G : Map D C)
    (h : ∀ W ∈ domain A, (F.comp G).IsoAt W ∧ C.Exact W) (hd : D.Exact A) : C.Exact A := by
  have hcone := (F.comp G).cone_exact (A := A) fun W hw =>
    ⟨(h W hw).1, (h W hw).2, (h W hw).2⟩
  intro n x hx
  have hz : D.d (n + 1) (F.f (n + 1) x) ∈ D.N (n + 2) A := by
    rw [← F.comm]; exact F.res hx
  obtain ⟨y, hy⟩ := hd n _ hz
  have he := G.res hy
  rw [map_sub, G.comm] at he
  obtain ⟨⟨a, _⟩, ha, -⟩ := hcone n (x, G.f n y) ⟨hx, he⟩
  exact ⟨a, ha⟩

end Map

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains.Complex

/-! ## Discontinuous sections and the flasque resolution on valuation domains -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u

variable {K : Type u} [Field K] {A S T : Set K}

/- A condition on points over `A` holds in a neighbourhood of the domain of `S`. -/
def Near (A S : Set K) (P : domain A → Prop) : Prop :=
  ∃ T ⊆ S, T.Finite ∧ ∀ V : domain A, T ⊆ V.1 → P V

namespace Near

variable {P Q : domain A → Prop}

/- A condition holding near a domain holds at each of its points. -/
theorem at_point (h : Near A S P) (V : domain A) (hv : S ⊆ V.1) : P V := by
  obtain ⟨_, ht, -, h⟩ := h
  exact h V (ht.trans hv)

/- A condition holding everywhere holds near every domain. -/
theorem all (h : ∀ V, P V) : Near A S P := ⟨∅, Set.empty_subset _, Set.finite_empty, fun V _ => h V⟩

/- Neighbourhood conditions respect implication. -/
theorem imp (h : Near A S P) (i : ∀ V, P V → Q V) : Near A S Q := by
  obtain ⟨T, ht, hf, h⟩ := h
  exact ⟨T, ht, hf, fun V hv => i V (h V hv)⟩

/- Neighbourhood conditions can be intersected. -/
theorem and (h : Near A S P) (g : Near A S Q) : Near A S (fun V => P V ∧ Q V) := by
  obtain ⟨T, ht, hf, h⟩ := h
  obtain ⟨U, hu, hg, g⟩ := g
  exact ⟨T ∪ U, Set.union_subset ht hu, hf.union hg, fun V hv =>
    ⟨h V (Set.subset_union_left.trans hv), g V (Set.subset_union_right.trans hv)⟩⟩

/- A neighbourhood of each point gives a neighbourhood of the whole domain. -/
theorem of_points (h : ∀ V : domain A, S ⊆ V.1 → Near A V.1 P) : Near A S P := by
  let Q (W : ValuationSubring K) := ∃ T : Set K, T ⊆ W ∧ T.Finite ∧
    ∀ V : domain A, T ⊆ V.1 → P V
  have hp (W : ValuationSubring K) (hw : W ∈ domain (A ∪ S)) :
      ∃ T : Set K, T ⊆ W ∧ T.Finite ∧ ∀ V ∈ domain T, Q V := by
    obtain ⟨T, ht, hf, hT⟩ := h ⟨W, domain_anti Set.subset_union_left hw⟩
      (domain_anti Set.subset_union_right hw)
    exact ⟨T, ht, hf, fun V hv => ⟨T, hv, hf, hT⟩⟩
  obtain ⟨T, ht, hf, hT⟩ := shrink hp
  refine ⟨T ∩ S, Set.inter_subset_right, hf.inter_of_left _, fun V hv => ?_⟩
  obtain ⟨U, hu, -, hU⟩ := hT V.1 fun _ hx => (ht hx).elim (fun h => V.2 h) (fun h => hv ⟨hx, h⟩)
  exact hU V hu

/- A neighbourhood condition restricts to every smaller set of valuations. -/
theorem res (h : Near A S P) (i : domain T ⊆ domain S) : Near A T P := by
  obtain ⟨U, hu, hf, h⟩ := h
  exact of_points fun V hv => ⟨U, hu.trans (i hv), hf, h⟩

end Near

/- A discontinuous section group and its subgroups of local cycles. -/
structure Stage (A : Set K) where
  E : domain A → Type u
  [group : ∀ V, AddCommGroup (E V)]
  B : ∀ _ : domain A, AddSubgroup (∀ V, E V)
  vanish : ∀ {W x}, Near A W.val (fun V => x V = 0) → x ∈ B W
  openB : ∀ {W x}, x ∈ B W → Near A W.val (fun V => x ∈ B V)

attribute [instance] Stage.group

namespace Stage

variable (D : Stage A)

/- Global discontinuous cochains. -/
abbrev Sections := ∀ V, D.E V

/- The cochains vanishing in a neighbourhood of a domain. -/
def null (S : Set K) : AddSubgroup D.Sections where
  carrier := {x | Near A S fun V => x V = 0}
  zero_mem' := Near.all fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact Near.imp (Near.and hx hy) fun V h => by simp [h.1, h.2]
  neg_mem' := by
    intro x hx
    exact Near.imp hx fun V h => by simp [h]

/- Differences vanishing on a common domain split over its two factors. -/
theorem patch (S T : Set K) {x : D.Sections} (hx : x ∈ D.null (S ∪ T)) :
    ∃ y ∈ D.null S, x - y ∈ D.null T := by
  classical
  obtain ⟨U, hu, hf, h⟩ := hx
  let y : D.Sections := fun V => if U ∩ S ⊆ V.1 then 0 else x V
  refine ⟨y, ⟨U ∩ S, Set.inter_subset_right, hf.inter_of_left _, fun V hv => ite_eq_left hv⟩,
    U ∩ T, Set.inter_subset_right, hf.inter_of_left _, fun V hv => ?_⟩
  change x V - y V = 0
  unfold y
  split
  next hs =>
    rw [h V (fun a ha => (hu ha).elim (fun e => hs ⟨ha, e⟩) (fun e => hv ⟨ha, e⟩)), sub_zero]
  next => exact sub_self _

/- The differential, evaluated pointwise in the quotient by local cycles. -/
def diff : D.Sections →+ ∀ V, D.Sections ⧸ D.B V :=
  AddMonoidHom.pi fun V => QuotientAddGroup.mk' (D.B V)

/- The next group of cochains and its cycles, given by local images. -/
def nextStage : Stage A where
  E V := D.Sections ⧸ D.B V
  B W :=
    { carrier := {x | ∃ y, Near A W.1 fun V => x V = D.diff y V}
      zero_mem' := ⟨0, Near.all fun V => by simp⟩
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, (ha.and hb).imp fun V h => by simp [h.1, h.2]⟩
      neg_mem' := by
        rintro x ⟨a, ha⟩
        exact ⟨-a, ha.imp fun V h => by simp [h]⟩ }
  vanish h := ⟨0, h.imp fun V hv => by simp [hv]⟩
  openB := by
    rintro W x ⟨a, T, ht, hf, ha⟩
    exact ⟨T, ht, hf, fun V hv => ⟨a, T, hv, hf, ha⟩⟩

/- Iterated flasque stages. -/
def obj : ℕ → Stage A
  | 0 => D
  | n + 1 => (obj n).nextStage

/- Pointwise kernels are exactly the prescribed cycles. -/
theorem diff_zero (x : D.Sections) (V : domain A) : D.diff x V = 0 ↔ x ∈ D.B V :=
  QuotientAddGroup.eq_zero_iff _

/- Construction of the flasque resolution from its degree-zero stage. -/
def complex : Complex.{u, u} K where
  G n := (D.obj n).Sections
  d n := (D.obj n).diff
  dd n x := by
    funext V
    exact ((D.obj (n + 1)).diff_zero _ V).mpr ⟨x, Near.all fun _ => rfl⟩
  N n := (D.obj n).null
  res h _ hx := Near.res hx h
  loc := by
    intro n S x h
    exact Near.of_points fun V hv => h V.1 hv
  fin := by
    rintro n S x ⟨T, ht, hf, hT⟩
    exact ⟨T, ht, hf, T, Set.Subset.rfl, hf, hT⟩
  map := by
    intro n S x hx
    apply Near.of_points
    intro V hv
    have h : x ∈ (D.obj n).B V := (D.obj n).vanish (Near.res hx (domain_anti hv))
    exact ((D.obj n).openB h).imp fun W hw => ((D.obj n).diff_zero x W).mpr hw
  patch {n} := (D.obj n).patch

/- The resulting complex is exact in every positive degree at every centre. -/
theorem exact (W : domain A) : D.complex.Exact W.1 := by
  intro n x hx
  have h : (D.obj (n + 1)).diff x W = 0 := Near.at_point hx W Set.Subset.rfl
  obtain ⟨y, hy⟩ := ((D.obj (n + 1)).diff_zero x W).mp h
  exact ⟨y, Near.imp hy fun V hv => sub_eq_zero.mpr hv⟩

end Stage

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Flasque resolutions for coefficients inside a constant group -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u

variable {K M : Type u} [Field K] [AddCommGroup M] {A : Set K}

/- The given subgroups of a constant group describe allowed values at each valuation;
a value allowed at one point is allowed throughout some neighbourhood. -/
structure Coeff (A : Set K) (M : Type u) [AddCommGroup M] where
  group : domain A → AddSubgroup M
  spread : ∀ {V x}, x ∈ group V → Near A V.1 (fun W => x ∈ group W)

/- A flasque complex represents these coefficients by evaluation on local cycles. -/
structure Represents (O : Coeff A M) (C : Complex.{u, u} K) (e : C.G 0 →+ M) : Prop where
  exact : ∀ V : domain A, C.Exact V.1
  image : ∀ V : domain A, ∀ x, C.d 0 x ∈ C.N 1 V.1 → e x ∈ O.group V
  kernel : ∀ V : domain A, ∀ x, C.d 0 x ∈ C.N 1 V.1 → (e x = 0 ↔ x ∈ C.N 0 V.1)
  lift : ∀ V : domain A, ∀ a ∈ O.group V, ∃ x, C.d 0 x ∈ C.N 1 V.1 ∧ e x = a

namespace Coeff

variable (O : Coeff A M)

/- The generic valuation belongs to every domain. -/
def generic (A : Set K) : domain A := ⟨⊤, fun _ _ => ValuationSubring.mem_top _⟩

/- The first stage consists of arbitrary functions. Its cycles are locally constant
functions with allowed value. -/
def stage : Stage A where
  E _ := M
  B V :=
    { carrier := {x | x (generic A) ∈ O.group V ∧ Near A V.1 (fun W => x W = x (generic A))}
      zero_mem' := ⟨zero_mem _, Near.all fun _ => rfl⟩
      add_mem' := by
        rintro x y ⟨hx, h⟩ ⟨hy, i⟩
        exact ⟨add_mem hx hy, (h.and i).imp fun W hw => by simp [hw.1, hw.2]⟩
      neg_mem' := by
        rintro x ⟨hx, h⟩
        exact ⟨neg_mem hx, h.imp fun W hw => by simp [hw]⟩ }
  vanish := by
    intro V x h
    have hz := h.at_point (generic A) (fun _ _ => ValuationSubring.mem_top _)
    exact ⟨by rw [hz]; exact zero_mem _, h.imp fun _ hw => hw.trans hz.symm⟩
  openB := by
    rintro V x ⟨hx, T, ht, hf, hT⟩
    have h : Near A V.1 (fun W => T ⊆ W.1) := ⟨T, ht, hf, fun _ h => h⟩
    exact ((O.spread hx).and h).imp fun W hw => ⟨hw.1, T, hw.2, hf, hT⟩

/- Evaluation at the generic valuation. -/
def eval : O.stage.complex.G 0 →+ M where
  toFun x := x (generic A)
  map_zero' := rfl
  map_add' _ _ := rfl

/- Local cycles of the first stage give the prescribed coefficients. -/
theorem represents : Represents O O.stage.complex O.eval where
  exact := O.stage.exact
  image V x h := ((O.stage.diff_zero x V).mp (Near.at_point h V Set.Subset.rfl)).1
  kernel V x h := by
    have hl := ((O.stage.diff_zero x V).mp (Near.at_point h V Set.Subset.rfl)).2
    exact ⟨fun hz => hl.imp fun _ h => h.trans hz,
      fun hh => Near.at_point hh (generic A) fun _ _ => ValuationSubring.mem_top _⟩
  lift V a ha := by
    let x : O.stage.Sections := fun _ => a
    have h : x ∈ O.stage.B V := ⟨ha, Near.all fun _ => rfl⟩
    exact ⟨x, (O.stage.openB h).imp fun W hw => (O.stage.diff_zero x W).mpr hw, rfl⟩

/- The structure ring has the valuation ring itself as its allowed values. -/
def structureCoeff (A : Set K) : Coeff A K where
  group V := V.1.toSubring.toAddSubgroup
  spread {_V x} hx := ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.finite_singleton _,
    fun _ hw => hw rfl⟩

/- The discontinuous complex for regular functions satisfies the resolution axioms. -/
theorem structure_resolves (A : Set K) :
    Resolves (structureCoeff A).stage.complex A (structureCoeff A).eval where
  exact W hw := (structureCoeff A).stage.exact ⟨W, hw⟩
  null h := Near.at_point h (generic A) fun _ _ => ValuationSubring.mem_top _
  image hs x hx := mem_regular.mpr fun W hw =>
    (structureCoeff A).represents.image ⟨W, hs hw⟩ x
      ((structureCoeff A).stage.complex.res (domain_anti hw) hx)
  kernel hs x hx hz := (structureCoeff A).stage.complex.loc fun W hw =>
    ((structureCoeff A).represents.kernel ⟨W, hs hw⟩ x
      ((structureCoeff A).stage.complex.res (domain_anti hw) hx)).mp hz
  lift := by
    intro S hs a ha
    let O := structureCoeff A
    let x : O.stage.Sections := fun _ => a
    refine ⟨x, O.stage.complex.loc fun W hw => ?_, rfl⟩
    have h : x ∈ O.stage.B ⟨W, hs hw⟩ := ⟨mem_regular.mp ha W hw, Near.all fun _ => rfl⟩
    exact (O.stage.openB h).imp fun V hv => (O.stage.diff_zero x V).mpr hv

end Coeff

open CategoryTheory in
lemma factor {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [DivisibleBy Z ℤ] (f : X →+ Y) (g : X →+ Z) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ k : Y →+ Z, ∀ x, k (f x) = g x := by
  let p := QuotientAddGroup.quotientKerEquivRange f
  let q := QuotientAddGroup.lift f.ker g (show f.ker ≤ g.ker from fun x => h x)
  let b := AddCommGrpCat.ofHom (q.comp p.symm.toAddMonoidHom)
  let i := AddCommGrpCat.ofHom f.range.subtype
  have : Mono i := (AddCommGrpCat.mono_iff_injective _).mpr f.range.subtype_injective
  refine ⟨(Injective.factorThru b i).hom, fun x => ?_⟩
  have he := ConcreteCategory.congr_hom (Injective.comp_factorThru b i) (f.rangeRestrict x)
  refine he.trans ?_
  change q (p.symm (p (QuotientAddGroup.mk' f.ker x))) = g x
  rw [AddEquiv.symm_apply_apply]
  rfl

@[instance_reducible] def divQuotient {X : Type u} [AddCommGroup X] [DivisibleBy X ℤ]
    (N : AddSubgroup X) :
    DivisibleBy (X ⧸ N) ℤ := by
  letI := AddGroup.divisibleByNatOfDivisibleByInt X
  exact AddGroup.divisibleByIntOfDivisibleByNat _

@[instance_reducible] def divStage (D : Stage A) [∀ W, DivisibleBy (D.E W) ℤ] (n : ℕ) :
    ∀ W, DivisibleBy ((D.obj n).E W) ℤ := by
  induction n with
  | zero => exact fun W => inferInstanceAs (DivisibleBy (D.E W) ℤ)
  | succ n ih =>
    letI := ih
    exact fun W => divQuotient ((D.obj n).B W)

structure Step (C : Complex.{u, u} K) (D : Stage A) (n : ℕ) where
  f : C.G n →+ D.Sections
  res : ∀ {S x}, x ∈ C.N n S → f x ∈ D.null S
  cycle : ∀ (W : domain A) x, C.d n x ∈ C.N (n + 1) W.1 → f x ∈ D.B W

variable {C : Complex.{u, u} K} {D : Stage A} {n : ℕ}

lemma extendStep [∀ W, DivisibleBy (D.E W) ℤ] (h : ∀ W : domain A, C.Exact W.1)
    (g : Step C D n) : ∃ g' : Step C D.nextStage (n + 1), ∀ x, g'.f (C.d n x) = D.diff (g.f x) := by
  have lift (W : domain A) : ∃ k : C.G (n + 1) →+ (D.Sections ⧸ D.B W),
      (∀ x ∈ C.N (n + 1) W.1, k x = 0) ∧ ∀ x, k (C.d n x) = D.diff (g.f x) W := by
    let q := QuotientAddGroup.mk' (C.N (n + 1) W.1)
    let p := QuotientAddGroup.mk' (D.B W)
    let := divQuotient (D.B W)
    obtain ⟨k, hk⟩ := factor (q.comp (C.d n)) (p.comp g.f) (by
      intro x hx
      exact (D.diff_zero _ W).mpr (g.cycle W x ((QuotientAddGroup.eq_zero_iff _).mp hx)))
    refine ⟨k.comp q, fun x hx => ?_, hk⟩
    change k (q x) = 0
    rw [show q x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx, map_zero]
  choose k hk he using lift
  let f : C.G (n + 1) →+ D.nextStage.Sections := AddMonoidHom.pi k
  have ef (x) : f (C.d n x) = D.diff (g.f x) := funext fun W => he W x
  have hf : ∀ {S x}, x ∈ C.N (n + 1) S → f x ∈ D.nextStage.null S := by
    intro S x hx
    obtain ⟨T, ht, hT, h⟩ := C.fin hx
    exact ⟨T, ht, hT, fun V hv => hk V x (C.res (domain_anti hv) h)⟩
  refine ⟨⟨f, hf, ?_⟩, ef⟩
  intro W x hx
  obtain ⟨y, hy⟩ := h W n x hx
  have hz := hf hy
  rw [map_sub, ef] at hz
  exact ⟨g.f y, Near.imp hz fun V hv => sub_eq_zero.mp hv⟩

lemma extendInitial [∀ W, DivisibleBy (D.E W) ℤ] (h : ∀ W : domain A, C.Exact W.1)
    (g : Step C D 0) : ∃ f : Complex.Map C D.complex, f.f 0 = g.f := by
  have step (n) (p : Step C (D.obj n) n) :
      ∃ q : Step C (D.obj (n + 1)) (n + 1), ∀ x, q.f (C.d n x) = (D.obj n).diff (p.f x) := by
    let := divStage D n
    exact extendStep h p
  let seq : ∀ n, Step C (D.obj n) n := Nat.rec g (fun n p => (step n p).choose)
  exact ⟨⟨fun n => (seq n).f, fun {n _ _} => (seq n).res,
    fun n => (step n (seq n)).choose_spec⟩, rfl⟩

variable {N : Type u} [AddCommGroup N] {O : Coeff A M} {P : Coeff A N} {e : C.G 0 →+ M}

/- An additive map respecting allowed values lifts to a comparison from any flasque
resolution to the discontinuous resolution, provided the target group is divisible. -/
theorem Represents.comparison [DivisibleBy N ℤ] (h : Represents O C e) (f : M →+ N)
    (hf : ∀ W : domain A, ∀ x ∈ O.group W, f x ∈ P.group W) :
    ∃ g : Complex.Map C P.stage.complex, ∀ x, P.eval (g.f 0 x) = f (e x) := by
  let b : C.G 0 →+ P.stage.Sections := AddMonoidHom.pi fun _ => f.comp e
  have hr : ∀ {S x}, x ∈ C.N 0 S → b x ∈ P.stage.null S := by
    intro S x hx
    let η := Coeff.generic A
    have hz : x ∈ C.N 0 η.1 := C.res (domain_anti (fun _ _ => ValuationSubring.mem_top _)) hx
    have he := (h.kernel η x (C.map hz)).mpr hz
    exact Near.all fun W => (show f (e x) = 0 by rw [he, map_zero])
  let g : Step C P.stage 0 :=
    ⟨b, hr, fun W x hx => ⟨hf W _ (h.image W x hx), Near.all fun _ => rfl⟩⟩
  let : ∀ W, DivisibleBy (P.stage.E W) ℤ := fun _ => inferInstanceAs (DivisibleBy N ℤ)
  obtain ⟨k, hk⟩ := extendInitial h.exact g
  exact ⟨k, fun x => by rw [hk]; rfl⟩

lemma iso_cycle {D : Complex.{u, u} K} {d : D.G 0 →+ M}
    (hc : Represents O C e) (hd : Represents O D d) (k : Complex.Map C D)
    (he : ∀ x, d (k.f 0 x) = e x) (W : domain A) : k.IsoAt W.1 where
  inj x hx hz := by
    have h : D.d 0 (k.f 0 x) ∈ D.N 1 W.1 := by rw [← k.comm]; exact k.res hx
    exact (hc.kernel W x hx).mp ((he x).symm.trans ((hd.kernel W _ h).mpr hz))
  surj y hy := by
    obtain ⟨x, hx, h⟩ := hc.lift W _ (hd.image W y hy)
    refine ⟨x, hx, (hd.kernel W _ ?_).mp ?_⟩
    · rw [map_sub, ← k.comm]
      exact sub_mem (k.res hx) hy
    · rw [map_sub, he, h, sub_self]

/- Acyclicity of the coefficients, computed with discontinuous sections. -/
def Coeff.Acyclic (O : Coeff A M) : Prop := O.stage.complex.Exact A

/- Any flasque complex representing these coefficients computes the same vanishing. -/
theorem Represents.acyclic_iff [DivisibleBy M ℤ] (h : Represents O C e) :
    C.Exact A ↔ O.Acyclic := by
  obtain ⟨k, hk⟩ := h.comparison (P := O) (AddMonoidHom.id M) (fun _ _ hx => hx)
  exact k.exact_iff fun W hw => ⟨iso_cycle h O.represents k hk ⟨W, hw⟩,
    h.exact ⟨W, hw⟩, O.represents.exact ⟨W, hw⟩⟩

/- A split inclusion of the allowed coefficient groups descends acyclicity. -/
theorem Coeff.acyclic_of_retract [DivisibleBy M ℤ] [DivisibleBy N ℤ]
    (i : M →+ N) (r : N →+ M) (hi : ∀ V : domain A, ∀ x ∈ O.group V, i x ∈ P.group V)
    (hr : ∀ V : domain A, ∀ x ∈ P.group V, r x ∈ O.group V)
    (he : ∀ x, r (i x) = x) (h : P.Acyclic) : O.Acyclic := by
  obtain ⟨f, hf⟩ := O.represents.comparison i hi
  obtain ⟨g, hg⟩ := P.represents.comparison r hr
  apply f.exact_retract g _ h
  intro W hw
  refine ⟨iso_cycle O.represents O.represents _ ?_ ⟨W, hw⟩, O.represents.exact ⟨W, hw⟩⟩
  intro x
  change O.eval (g.f 0 (f.f 0 x)) = _
  rw [hg, hf, he]

/- Vanishing of the valuation structure sheaf above an affine ring of functions. -/
def Acyclic (A : Set K) : Prop := (Coeff.structureCoeff A).Acyclic

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Pushforward along a field extension -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u

variable {K L : Type u} [Field K] [Field L] {A S T : Set K} {B : Set L}

/- The domain upstairs specified both by `B` and by the images of the tests in `S`. -/
def above (f : K →+* L) (B : Set L) (S : Set K) := f '' S ∪ B

/- Describing the preimage by restriction of valuations. -/
theorem mem_above {f : K →+* L} {W : ValuationSubring L} :
    W ∈ domain (above f B S) ↔ W.comap f ∈ domain S ∧ W ∈ domain B := by
  exact Set.union_subset_iff.trans (and_congr_left' Set.image_subset_iff)

/- Inclusions of domains are preserved on taking inverse images. -/
theorem above_mono {f : K →+* L} (h : domain T ⊆ domain S) :
    domain (above f B T) ⊆ domain (above f B S) := fun _ hw =>
  mem_above.mpr ((mem_above.mp hw).imp_left (fun x => h x))

/- Finitely many upper tests involve only finitely many lower tests. -/
theorem finite_above (f : K →+* L) {U : Set L} (hu : U ⊆ above f B S) (hf : U.Finite) :
    ∃ T ⊆ S, T.Finite ∧ U ⊆ above f B T := by
  let T := f ⁻¹' U ∩ S
  refine ⟨T, Set.inter_subset_right, (hf.preimage f.injective.injOn).inter_of_left _, ?_⟩
  intro x hx
  rcases hu hx with ⟨a, ha, rfl⟩ | hx'
  · exact Or.inl ⟨a, ⟨hx, ha⟩, rfl⟩
  · exact Or.inr hx'

/- Pushforward of a flasque complex to the lower field with additional tests `B` on
the upper field. The global representatives and differentials do not change. -/
def Complex.push (C : Complex.{u, u} L) (f : K →+* L) (B : Set L) : Complex.{u, u} K where
  G := C.G
  d := C.d
  dd := C.dd
  N n S := C.N n (above f B S)
  res h := C.res (above_mono h)
  loc := by
    intro n S x h
    apply C.loc
    intro W hw
    obtain ⟨hc, hb⟩ := mem_above.mp hw
    have ht : W ∈ domain (above f B (W.comap f)) := mem_above.mpr ⟨Set.Subset.rfl, hb⟩
    exact C.res (domain_anti ht) (h _ hc)
  fin := by
    intro n S x h
    obtain ⟨U, hu, hf, hU⟩ := C.fin h
    obtain ⟨T, ht, hg, hT⟩ := finite_above f hu hf
    exact ⟨T, ht, hg, C.res (domain_anti hT) hU⟩
  map h := C.map h
  patch := by
    intro n S T x h
    have he : above f B (S ∪ T) = above f B S ∪ above f B T := by
      unfold above
      rw [Set.image_union]
      ext
      simp only [Set.mem_union]
      tauto
    rw [he] at h
    exact C.patch _ _ h

/- The coefficients obtained by pushing regular functions down. -/
def pushCoeff (f : K →+* L) (A : Set K) (B : Set L) : Coeff A L where
  group W := (regular (above f B W.1)).toAddSubgroup
  spread := by
    intro W x hx
    have hU : ∀ V ∈ domain (above f B W.1), ∃ U : Set L, U ⊆ V ∧ U.Finite ∧
        ∀ Z ∈ domain U, x ∈ Z := by
      intro V hv
      exact ⟨{x}, Set.singleton_subset_iff.mpr (mem_regular.mp hx V hv), Set.finite_singleton _,
        fun _ hz => hz rfl⟩
    obtain ⟨U, hu, hf, h⟩ := shrink hU
    obtain ⟨T, ht, hg, hT⟩ := finite_above f hu hf
    exact ⟨T, ht, hg, fun V hv => mem_regular.mpr fun Z hz =>
      h Z (domain_anti hT (above_mono (domain_anti hv) hz))⟩

lemma reg_of_valuation (V : ValuationSubring K) : regular (V : Set K) = V.toSubring := by
  ext x
  exact ⟨fun h => mem_regular.mp h V Set.Subset.rfl, fun h => mem_regular.mpr fun _ hv => hv h⟩

/- Computation on a subdomain using an arbitrary flasque resolution, including one on
a larger space. -/
theorem Resolves.acyclic_iff [CharZero K] {C : Complex.{u, u} K} {e : C.G 0 →+ K}
    (h : Resolves C A e) (hs : domain S ⊆ domain A) : C.Exact S ↔ Acyclic S := by
  have h' : Represents (Coeff.structureCoeff S) C e := by
    refine ⟨fun V => h.exact _ (hs V.2), ?_, ?_, ?_⟩
    · intro V x hx
      have hV := h.image ((domain_anti V.2).trans hs) x hx
      rwa [reg_of_valuation] at hV
    · intro V x hx
      exact ⟨h.kernel ((domain_anti V.2).trans hs) x hx, fun hx => h.null hx⟩
    · intro V a ha
      exact h.lift ((domain_anti V.2).trans hs) a (by rwa [reg_of_valuation])
  exact h'.acyclic_iff

/- Acyclicity on the preimages of valuation rings suffices to compute the higher
cohomology of the upper domain by the pushed coefficients. -/
theorem acyclic_above_iff [CharZero L] (f : K →+* L)
    (h : ∀ V ∈ domain A, Acyclic (above f B (V : Set K))) :
    Acyclic (above f B A) ↔ (pushCoeff f A B).Acyclic := by
  let O := Coeff.structureCoeff (above f B A)
  let C := O.stage.complex
  have hr : Resolves C (above f B A) O.eval := Coeff.structure_resolves _
  have hs (W : domain A) : domain (above f B W.1) ⊆ domain (above f B A) :=
    above_mono (domain_anti W.2)
  have hp : Represents (pushCoeff f A B) (C.push f B) O.eval := by
    refine ⟨fun W => (hr.acyclic_iff (hs W)).mpr (h W.1 W.2), ?_, ?_, ?_⟩
    · exact fun W x hx => hr.image (hs W) x hx
    · exact fun W x hx => ⟨hr.kernel (hs W) x hx, fun h => hr.null h⟩
    · exact fun W a ha => hr.lift (hs W) a ha
  exact hp.acyclic_iff

/- Acyclicity depends only on which valuation rings contain the given functions. -/
theorem acyclic_congr [CharZero K] (h : domain S = domain T) : Acyclic S ↔ Acyclic T := by
  let C := (Coeff.structureCoeff S).stage.complex
  have he := (Coeff.structure_resolves S).acyclic_iff h.ge
  refine Iff.trans ?_ he
  change C.Exact S ↔ C.Exact T
  have e (n) : C.N n S = C.N n T := le_antisymm (C.res h.ge) (C.res h.le)
  unfold Complex.Exact Complex.ExactAt Complex.Boundary
  simp only [e]

/- Every domain above a valuation ring in an algebraic field extension is acyclic. -/
theorem acyclic_algebraic [Algebra K L] [Algebra.IsAlgebraic K L]
    (V : ValuationSubring K) (h : algebraMap K L '' (V : Set K) ⊆ B) : Acyclic B :=
  (Coeff.structure_resolves B).exact_oriented Set.Subset.rfl (oriented_of_algebraic V h)

/- In an algebraic extension the upper cohomology is the cohomology of the
coefficient system of integral elements, also with extra tests upstairs. -/
theorem acyclic_algebraic_iff [CharZero L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    Acyclic (above (algebraMap K L) B A) ↔ (pushCoeff (algebraMap K L) A B).Acyclic :=
  acyclic_above_iff _ fun V _ => acyclic_algebraic V Set.subset_union_left

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Linear structure of discontinuous resolutions -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

universe u

variable {K R : Type u} [Field K] [CommRing R] {A : Set K}

/- A scalar action compatible with local cycles at each point. -/
structure Stage.Action (R : Type u) [CommRing R] (D : Stage A) where
  [mod : ∀ V, Module R (D.E V)]
  stable : ∀ W r x, x ∈ D.B W → (r : R) • x ∈ D.B W

/- A scalar action preserving domains of vanishing and commuting with differentials. -/
structure Complex.Action (R : Type u) [CommRing R] (C : Complex.{u, u} K) where
  [mod : ∀ n, Module R (C.G n)]
  stable : ∀ {n S} r x, x ∈ C.N n S → (r : R) • x ∈ C.N n S
  linear : ∀ n (r : R) x, C.d n (r • x) = r • C.d n x

namespace Stage.Action

variable {D : Stage A} (b : D.Action R)

/- The local cycles, as a submodule. -/
def cycles (W : domain A) : let := b.mod; Submodule R D.Sections :=
  let := b.mod
  { D.B W with smul_mem' := b.stable W }

/- Scalar action on the next stage via the quotient by the cycles. -/
def next : D.nextStage.Action R := by
  let := b.mod
  let q (W : domain A) : Module R (D.nextStage.E W) :=
    inferInstanceAs (Module R (D.Sections ⧸ b.cycles W))
  refine { mod := q, stable := ?_ }
  rintro W r x ⟨a, ha⟩
  refine ⟨r • a, ha.imp fun V hv => ?_⟩
  change r • x V = _
  rw [hv]
  exact (Submodule.Quotient.mk_smul (b.cycles V) r a).symm

/- Iterated actions. -/
def obj : ∀ n, (D.obj n).Action R
  | 0 => b
  | n + 1 => (obj n).next

/- The action on a single stage induces an action on its entire resolution. -/
def complex : D.complex.Action R := by
  let m (n : ℕ) : Module R (D.complex.G n) :=
    let := (b.obj n).mod
    inferInstanceAs (Module R (D.obj n).Sections)
  refine { mod := m, stable := ?_, linear := ?_ }
  · intro n S r x hx
    let := (b.obj n).mod
    exact Near.imp hx fun V h => by change r • x V = 0; rw [h, smul_zero]
  · intro n r x
    let := (b.obj n).mod
    funext V
    exact Submodule.Quotient.mk_smul ((b.obj n).cycles V) r x

end Stage.Action

/- On the structure sheaf the scalar action is the given one on the function field. -/
def Coeff.structureAction (A : Set K) (R : Type u) [CommRing R] [Algebra R K]
    (ha : ∀ V ∈ domain A, ∀ r : R, algebraMap R K r ∈ V) :
    (structureCoeff A).stage.Action R where
  mod _ := inferInstanceAs (Module R K)
  stable := by
    rintro W r x ⟨hx, h⟩
    constructor
    · let y : K := x (generic A)
      change r • y ∈ W.1
      rw [Algebra.smul_def]
      exact mul_mem (ha _ W.2 _) hx
    · exact h.imp fun V hv => congrArg (fun a : K => r • a) hv

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Flat tensor products of flasque complexes -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open scoped TensorProduct
open LinearMap

universe u

variable {R : Type u} [CommRing R] (B : Type u) [AddCommGroup B] [Module R B]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/- Image of the tensor product with a submodule. -/
def extend (S : Submodule R M) : Submodule R (B ⊗[R] M) := range (S.subtype.lTensor B)

/- A pure tensor over the submodule lies in its extension. -/
theorem extend_tmul (S : Submodule R M) (b : B) {x : M} (hx : x ∈ S) :
    b ⊗ₜ[R] x ∈ extend B S := ⟨b ⊗ₜ[R] (⟨x, hx⟩ : S), rfl⟩

/- Additive induction on an element of an extended submodule. -/
theorem extend_induction {S : Submodule R M} {P : B ⊗[R] M → Prop} {x : B ⊗[R] M}
    (hx : x ∈ extend B S) (tmul : ∀ b a, a ∈ S → P (b ⊗ₜ[R] a))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨x, rfl⟩ := hx
  induction x using TensorProduct.inductionOn with
  | tmul b a => exact tmul _ _ a.2
  | add x y ix iy => rw [map_add]; exact add _ _ ix iy

/- Extension is monotone. -/
theorem extend_mono {S T : Submodule R M} (h : S ≤ T) : extend B S ≤ extend B T := by
  intro x hx
  exact extend_induction B hx (fun b a ha => extend_tmul B T b (h ha))
    (fun _ _ => add_mem)

/- Extension commutes with sums. -/
theorem extend_sup (S T : Submodule R M) : extend B (S ⊔ T) = extend B S ⊔ extend B T := by
  refine le_antisymm ?_ (sup_le (extend_mono B le_sup_left) (extend_mono B le_sup_right))
  intro x hx
  refine extend_induction B hx ?_ (fun _ _ => add_mem)
  intro b y hy
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
  rw [TensorProduct.tmul_add]
  exact Submodule.add_mem_sup (extend_tmul B S b ha) (extend_tmul B T b hc)

/- Extension commutes with the range of a linear map. -/
theorem extend_range (f : M →ₗ[R] N) : extend B (range f) = range (f.lTensor B) := by
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have h := lTensor_surjective B hs
  have e := range_comp_of_range_eq_top ((range f).subtype.lTensor B) (range_eq_top.mpr h)
  rw [← lTensor_comp, subtype_comp_rangeRestrict] at e
  exact e.symm

/- Extension commutes with the image under a linear map. -/
theorem extend_map (f : M →ₗ[R] N) (S : Submodule R M) :
    extend B (S.map f) = (extend B S).map (f.lTensor B) := by
  rw [← S.range_subtype, ← range_comp, extend_range, lTensor_comp, range_comp, extend_range]

variable [Module.Flat R B]

/- Flat extension commutes with kernels. -/
theorem extend_ker (f : M →ₗ[R] N) : extend B (ker f) = ker (f.lTensor B) :=
  (Module.Flat.ker_lTensor_eq R B f).symm

/- Flat extension commutes with preimages. -/
theorem extend_comap (f : M →ₗ[R] N) (T : Submodule R N) :
    extend B (T.comap f) = (extend B T).comap (f.lTensor B) := by
  rw [← T.ker_mkQ, ← ker_comp, extend_ker, lTensor_comp, ker_comp, extend_ker]

/- Flat extension commutes with intersections. -/
theorem extend_inf (S T : Submodule R M) : extend B (S ⊓ T) = extend B S ⊓ extend B T := by
  have he := extend_map B S.subtype (T.comap S.subtype)
  rw [Submodule.map_comap_eq, Submodule.range_subtype, extend_comap,
    Submodule.map_comap_eq] at he
  exact he

namespace Complex.Action

variable {K : Type u} [Field K] {C : Complex.{u, u} K} (a : C.Action R)

/- The vanishing submodule of a linear flasque complex. -/
def sub (n : ℕ) (S : Set K) : let := a.mod; Submodule R (C.G n) :=
  let := a.mod
  { C.N n S with smul_mem' := a.stable }

/- The linear differential. -/
def d (n : ℕ) : let := a.mod; C.G n →ₗ[R] C.G (n + 1) :=
  let := a.mod
  { C.d n with map_smul' := a.linear n }

omit [Module.Flat R B] in
/- Finite witnesses still suffice after scalar extension. -/
theorem finite (n : ℕ) {S : Set K} : let := a.mod
    ∀ x ∈ extend B (a.sub n S), ∃ T ⊆ S, T.Finite ∧ x ∈ extend B (a.sub n T) := by
  intro m x hx
  apply extend_induction B hx
  · intro b y hy
    obtain ⟨T, ht, hf, hT⟩ := C.fin (show y ∈ C.N n S from hy)
    exact ⟨T, ht, hf, extend_tmul B _ b hT⟩
  · rintro u v ⟨T, ht, hf, hu⟩ ⟨U, hu', hg, hv⟩
    refine ⟨T ∪ U, Set.union_subset ht hu', hf.union hg, add_mem ?_ ?_⟩
    · exact extend_mono B (S := a.sub n T) (C.res (domain_anti Set.subset_union_left)) hu
    · exact extend_mono B (S := a.sub n U) (C.res (domain_anti Set.subset_union_right)) hv

/- Pointwise testing of vanishing survives flat extension. -/
theorem localize (n : ℕ) {S : Set K} : let := a.mod
    ∀ x, (∀ V ∈ domain S, x ∈ extend B (a.sub n V)) → x ∈ extend B (a.sub n S) := by
  intro m x hx
  apply induction_cuts (L := Set.univ) (fun T => x ∈ extend B (a.sub n T))
  · intro T _ h
    obtain ⟨U, hu, hf, hU⟩ := a.finite B n x h
    refine ⟨U ∩ T, Set.inter_subset_right, hf.inter_of_left _, fun Z hz _ =>
      extend_mono B (S := a.sub n U) ?_ hU⟩
    apply C.res
    exact domain_anti fun _ h => (hu h).imp_left fun ht => hz ⟨h, ht⟩
  · intro T _ z _ _ h₁ h₂
    have h : a.sub n (insert z (T ∪ S)) ⊓ a.sub n (insert z⁻¹ (T ∪ S)) ≤ a.sub n (T ∪ S) := by
      intro y hy
      apply C.loc
      intro V hv
      rw [← domain_union _ z] at hv
      rcases hv with hv | hv
      · exact C.res (domain_anti hv) hy.1
      · exact C.res (domain_anti hv) hy.2
    apply extend_mono B h
    rw [extend_inf]
    exact ⟨h₁, h₂⟩
  · intro T _ ht
    obtain ⟨V, he⟩ := valuation_of_orientation (A := T ∪ S) (fun z =>
      (ht z trivial trivial).imp Or.inl Or.inl)
    have hv : V ∈ domain (T ∪ S) := by rw [he]; exact Set.Subset.rfl
    exact extend_mono B (S := a.sub n V) (C.res he.le)
      (hx _ (domain_anti Set.subset_union_right hv))

/- Tensoring cochains by a flat module defines a flasque complex. -/
def tensor : Complex.{u, u} K := by
  let := a.mod
  refine {
    G := fun n => B ⊗[R] C.G n
    d := fun n => ((a.d n).lTensor B).toAddMonoidHom
    dd := ?_
    N := fun n S => (extend B (a.sub n S)).toAddSubgroup
    res := ?_
    loc := ?_
    fin := ?_
    map := ?_
    patch := ?_ }
  · intro n x
    change ((a.d (n + 1)).lTensor B ∘ₗ (a.d n).lTensor B) x = 0
    have h : a.d (n + 1) ∘ₗ a.d n = 0 := LinearMap.ext (C.dd n)
    rw [← lTensor_comp, h, lTensor_zero]
    rfl
  · intro n S T h
    exact extend_mono B (S := a.sub n S) (T := a.sub n T) (C.res h)
  · exact fun {n _ x} => a.localize B n x
  · exact fun {n _ x} => a.finite B n x
  · intro n S x hx
    have h : a.sub n S ≤ (a.sub (n + 1) S).comap (a.d n) := fun _ h => C.map h
    have hh := extend_mono B h
    rw [extend_comap] at hh
    exact hh hx
  · intro n S T x hx
    have h : a.sub n (S ∪ T) ≤ a.sub n S ⊔ a.sub n T := by
      intro y hy
      obtain ⟨z, hz, h'⟩ := C.patch S T (show y ∈ C.N n (S ∪ T) from hy)
      exact Submodule.mem_sup.mpr ⟨z, hz, y - z, h', by abel⟩
    have hh := extend_mono B h
    rw [extend_sup] at hh
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hh hx)
    exact ⟨y, hy, by rw [add_sub_cancel_left]; exact hz⟩

/- Exactness at every positive degree over a fixed domain survives flat extension. -/
theorem tensor_exact {S : Set K} (h : C.Exact S) : (a.tensor B).Exact S := by
  let := a.mod
  intro n x hx
  change B ⊗[R] C.G (n + 1) at x
  have he : (a.sub (n + 2) S).comap (a.d (n + 1)) ≤ a.sub (n + 1) S ⊔ range (a.d n) := by
    intro y hy
    obtain ⟨z, hz⟩ := h n y hy
    exact Submodule.mem_sup.mpr ⟨y - C.d n z, hz, C.d n z, ⟨z, rfl⟩, sub_add_cancel ..⟩
  have hh := extend_mono B he
  rw [extend_comap, extend_sup, extend_range] at hh
  obtain ⟨y, hy, _, ⟨z, rfl⟩, heq⟩ := Submodule.mem_sup.mp (hh hx)
  refine ⟨z, ?_⟩
  change x - (a.d n).lTensor B z ∈ extend B (a.sub (n + 1) S)
  rw [← heq, add_sub_cancel_right]
  exact hy

end Complex.Action

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Change of coefficients by a flat module -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open scoped TensorProduct
open LinearMap

universe u

variable {R K : Type u} [CommRing R] [Field K] {A : Set K}
  {B : Type u} [AddCommGroup B] [Module R B] [Module.Flat R B]
  {L : Type u} [AddCommGroup L] [DivisibleBy L ℤ]

lemma change_coefficients {C : Complex.{u, u} K} (a : C.Action R)
    (hc : C.Exact A) (hl : ∀ W : domain A, C.Exact W.1) (P : Coeff A L) [Module R K]
    (j : (B ⊗[R] K) →+ L) (hj : Function.Injective j) : let := a.mod
    ∀ (e : C.G 0 →ₗ[R] K),
      (∀ W : domain A, (a.sub 1 W.1).comap (a.d 0) ⊓ ker e = a.sub 0 W.1) →
      (∀ W : domain A, (extend B (((a.sub 1 W.1).comap (a.d 0)).map e)).toAddSubgroup.map j =
        P.group W) → P.Acyclic := by
  intro m e hk him
  let v := j.comp (e.lTensor B).toAddMonoidHom
  have he (W : domain A) :
      (((extend B (a.sub 1 W.1)).comap ((a.d 0).lTensor B)).map (e.lTensor B)).toAddSubgroup.map j =
        P.group W := by
    rw [← extend_comap, ← extend_map, him]
  have h : Represents P (a.tensor B) v := by
    refine ⟨fun W => a.tensor_exact B (hl W), ?_, ?_, ?_⟩
    · intro W x hx
      rw [← he W]
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · intro W x hx
      have h0 := congrArg (extend B) (hk W)
      rw [extend_inf, extend_ker, extend_comap] at h0
      change B ⊗[R] C.G 0 at x
      change j (e.lTensor B x) = 0 ↔ x ∈ extend B (a.sub 0 W.1)
      rw [← h0]
      exact ⟨fun hz => ⟨hx, hj (hz.trans (map_zero j).symm)⟩,
        fun hz => (congrArg j (mem_ker.mp hz.2)).trans (map_zero _)⟩
    · intro W y hy
      rw [← he W] at hy
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
      exact ⟨x, hx, rfl⟩
  exact h.acyclic_iff.mp (a.tensor_exact B hc)

variable [Algebra R K]

/- The valuation ring of a point as a module over a ring of constants. -/
def centreModule (ha : ∀ V ∈ domain A, ∀ r : R, algebraMap R K r ∈ V) (W : domain A) :
    Submodule R K where
  __ := W.1.toSubring.toAddSubgroup
  smul_mem' r x hx := by rw [Algebra.smul_def]; exact mul_mem (ha _ W.2 r) hx

/- If the coefficient group at every valuation is obtained by a fixed flat extension,
then vanishing for regular functions implies vanishing for those coefficients. -/
theorem acyclic_of_flat (ha : ∀ V ∈ domain A, ∀ r : R, algebraMap R K r ∈ V)
    (P : Coeff A L) (j : (B ⊗[R] K) →+ L) (hj : Function.Injective j)
    (h : ∀ W : domain A, (extend B (centreModule ha W)).toAddSubgroup.map j = P.group W)
    (hc : Acyclic A) : P.Acyclic := by
  let O := Coeff.structureCoeff A
  let a := (Coeff.structureAction A R ha).complex
  let := a.mod
  let e : O.stage.complex.G 0 →ₗ[R] K := { O.eval with map_smul' := fun _ _ => rfl }
  apply change_coefficients a hc O.represents.exact P j hj e
  · intro W
    ext x
    have hk := O.represents.kernel W x
    exact ⟨fun h => (hk h.1).mp h.2,
      fun h => ⟨O.stage.complex.map h, (hk (O.stage.complex.map h)).mpr h⟩⟩
  · intro W
    have he : ((a.sub 1 W.1).comap (a.d 0)).map e = centreModule ha W := by
      ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact O.represents.image W y hy,
        fun hx => O.represents.lift W x hx⟩
    rw [he, h]

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Descent of valuation cohomology along algebraic field extensions -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open Algebra Polynomial

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

lemma integral_image (V : ValuationSubring K) {x : L}
    (hx : x ∈ regular (algebraMap K L '' (V : Set K))) : IsIntegral V x := by
  let f := algebraMap V L
  have hr : algebraMap K L '' (V : Set K) = (f.range : Set L) := by
    ext y
    exact ⟨fun ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩, fun ⟨a, e⟩ => ⟨a, a.2, e⟩⟩
  rw [regular_eq, hr, Subring.closure_eq] at hx
  let := f.rangeRestrict.toAlgebra
  have : IsScalarTower V f.range L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral V f.range := by
    constructor
    intro y
    obtain ⟨z, rfl⟩ := f.rangeRestrict_surjective y
    exact isIntegral_algebraMap
  exact isIntegral_trans (A := f.range) x hx

variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic K L]

omit [CharZero L] in
lemma trace_mem (V : ValuationSubring K) (hv : ∀ n : ℕ, (n : K)⁻¹ ∈ V) {x : L}
    (hx : x ∈ regular (algebraMap K L '' (V : Set K))) : normalizedTrace K L x ∈ V := by
  have hi := integral_image V hx
  rw [normalizedTrace_minpoly, smul_eq_mul]
  apply mul_mem (hv _)
  apply neg_mem
  rw [nextCoeff_of_natDegree_pos (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)),
    minpoly.isIntegrallyClosed_eq_field_fractions' K hi, coeff_map]
  exact ((minpoly V x).coeff _).2

/- Acyclicity descends through any algebraic extension in characteristic zero, if the
valuations in the original domain are trivial on the prime field. -/
theorem acyclic_of_algebraic {A : Set K} (ha : ∀ W ∈ domain A, ∀ n : ℕ, (n : K)⁻¹ ∈ W)
    (h : Acyclic (algebraMap K L '' A)) : Acyclic A := by
  let f := algebraMap K L
  let O := pushCoeff f A ∅
  have ho : O.Acyclic := (acyclic_algebraic_iff (B := ∅) (A := A) (L := L)).mp
    (by simpa only [above, Set.union_empty] using h)
  refine Coeff.acyclic_of_retract (O := Coeff.structureCoeff A) f.toAddMonoidHom
    (normalizedTrace K L).toAddMonoidHom ?_ ?_ (normalizedTrace_algebraMap_apply_eq_self K L) ho
  · intro W x hx
    exact mem_regular.mpr fun V hv => hv (Or.inl ⟨x, hx, rfl⟩)
  · intro W x hx
    change x ∈ regular (above f ∅ W.1) at hx
    rw [above, Set.union_empty] at hx
    exact trace_mem W.1 (ha W.1 W.2) hx

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Acyclicity after adjoining a polynomial variable -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open Polynomial IntermediateField TensorProduct
open scoped TensorProduct

universe u

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
  {t : L} {A : Set K}

def poly (k K : Type u) [Field k] [Field K] [Algebra k K] :
    ((ℕ →₀ k) ⊗[k] K) ≃+ K[X] :=
  (finsuppScalarLeft k K ℕ).toAddEquiv.trans (basisMonomials K).repr.symm.toAddEquiv

lemma poly_coeff (x : (ℕ →₀ k) ⊗[k] K) (i : ℕ) :
    (poly k K x).coeff i = finsuppScalarLeft k K ℕ x i := by
  change (basisMonomials K).repr ((basisMonomials K).repr.symm (finsuppScalarLeft k K ℕ x)) i = _
  rw [LinearEquiv.apply_symm_apply]

lemma mem_poly {S : Submodule k K} {x : (ℕ →₀ k) ⊗[k] K} :
    x ∈ extend (ℕ →₀ k) S ↔ ∀ i, (poly k K x).coeff i ∈ S := by
  simp only [poly_coeff]
  constructor
  · intro hx
    apply extend_induction _ hx
    · intro b a ha i
      rw [finsuppScalarLeft_apply_tmul_apply]
      exact S.smul_mem _ ha
    · intro x y h i n
      rw [map_add, Finsupp.add_apply]
      exact add_mem (h n) (i n)
  · intro h
    let y := finsuppScalarLeft k K ℕ x
    have he : ∑ i ∈ y.support, (Finsupp.single i (1 : k)) ⊗ₜ[k] y i = x := by
      simp_rw [← finsuppScalarLeft_symm_apply_single, ← map_sum]
      exact (congrArg (finsuppScalarLeft k K ℕ).symm y.sum_single).trans
        (LinearEquiv.symm_apply_apply _ _)
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => extend_tmul _ _ _ (h i)

def polyEval (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra K L] (t : L) :
    ((ℕ →₀ k) ⊗[k] K) →+ L where
  toFun x := aeval t (poly k K x)
  map_zero' := by rw [map_zero, map_zero]
  map_add' _ _ := by rw [map_add, map_add]

lemma poly_value (ha : ∀ V ∈ domain A, ∀ r : k, algebraMap k K r ∈ V)
    (ht : Transcendental K t) (hg : K⟮t⟯ = ⊤) (W : domain A) :
    ∀ x, (∃ y ∈ extend (ℕ →₀ k) (centreModule ha W), polyEval k K t y = x) ↔
      x ∈ (pushCoeff (algebraMap K L) A {t}).group W := by
  have he : above (algebraMap K L) {t} W.1 = insert t (algebraMap K L '' (W.1 : Set K)) := by
    simp [above]
  intro x
  change _ ↔ x ∈ regular (above (algebraMap K L) {t} W.1)
  rw [he, polynomial_ring W.1 ht hg]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : poly k K y ∈ lifts (algebraMap W.1 K) :=
      (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_, mem_poly.mp hy i⟩, rfl⟩
    obtain ⟨p, hp⟩ := h
    refine ⟨p, ?_⟩
    change aeval t p = aeval t (poly k K y)
    rw [← hp]
    exact (aeval_map_algebraMap K t p).symm
  · rintro ⟨p, rfl⟩
    let q := p.map (algebraMap W.1 K)
    refine ⟨(poly k K).symm q, mem_poly.mpr ?_, ?_⟩
    · intro i
      rw [AddEquiv.apply_symm_apply, show q = _ from rfl, coeff_map]
      exact (p.coeff i).2
    · change aeval t (poly k K ((poly k K).symm q)) = aeval t p
      rw [AddEquiv.apply_symm_apply]
      exact aeval_map_algebraMap K t p

/- Regular functions on a relative line push down to the polynomial coefficient
system, which is acyclic above any acyclic domain. -/
theorem polynomial_coeff [CharZero L] (ha : ∀ V ∈ domain A, ∀ r : k, algebraMap k K r ∈ V)
    (ht : Transcendental K t) (hg : K⟮t⟯ = ⊤) (h : Acyclic A) :
    (pushCoeff (algebraMap K L) A {t}).Acyclic := by
  exact acyclic_of_flat ha _ (polyEval k K t)
    ((transcendental_iff_injective.mp ht).comp (poly k K).injective)
    (fun W => SetLike.ext (poly_value ha ht hg W)) h

/- Acyclicity of a relative polynomial line when the function field of the base is
algebraically closed. -/
theorem acyclic_polynomial_closed [CharZero L] [IsAlgClosed K]
    (ha : ∀ V ∈ domain A, ∀ r : k, algebraMap k K r ∈ V)
    (ht : Transcendental K t) (hg : K⟮t⟯ = ⊤) (h : Acyclic A) :
    Acyclic (above (algebraMap K L) {t} A) := by
  apply (acyclic_above_iff _ _).mpr (polynomial_coeff ha ht hg h)
  intro W _
  have he : above (algebraMap K L) {t} W = insert t (algebraMap K L '' (W : Set K)) := by
    simp [above]
  rw [he]
  exact (Coeff.structure_resolves _).exact_line W ht hg Set.Subset.rfl

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Passing to the algebraic closure of the constants in a relative affine line -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open IntermediateField

universe u

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
  {t : L} {A : Set K}

lemma scalar_mem {E : Type u} [Field E] [Algebra K E] [Algebra k E]
    [IsScalarTower k K E] (V : ValuationSubring K) (h : ∀ r : k, algebraMap k K r ∈ V)
    (W : ValuationSubring E) (hw : W ∈ domain (algebraMap K E '' (V : Set K))) (r : k) :
    algebraMap k E r ∈ W := by
  rw [IsScalarTower.algebraMap_apply k K E]
  exact hw ⟨_, h r, rfl⟩

lemma inv_nat_mem (V : ValuationSubring K) (h : ∀ r : k, algebraMap k K r ∈ V)
    (W : ValuationSubring L) (hw : W ∈ domain (above (algebraMap K L) {t} V)) (n : ℕ) :
    (n : L)⁻¹ ∈ W := by
  exact hw (Or.inl ⟨_, h (n : k)⁻¹, by simp⟩)

lemma lift_line {E M : Type u} [Field E] [Field M] [Algebra K E] [Algebra E M]
    [Algebra L M] [CharZero L] [CharZero M] [IsAlgClosed E]
    [Algebra.IsAlgebraic K E] [Algebra.IsAlgebraic L M]
    (hc : ∀ x : K, algebraMap E M (algebraMap K E x) = algebraMap L M (algebraMap K L x))
    (V : ValuationSubring K) (h : ∀ r : k, algebraMap k K r ∈ V)
    (ht : Transcendental E (algebraMap L M t)) (hg : E⟮algebraMap L M t⟯ = ⊤) :
    Acyclic (above (algebraMap K L) {t} V) := by
  let := (algebraMap K E).comp (algebraMap k K) |>.toAlgebra
  have : IsScalarTower k K E := .of_algebraMap_eq fun _ => rfl
  have hv : Acyclic (algebraMap K E '' (V : Set K)) := acyclic_algebraic V Set.Subset.rfl
  have he := acyclic_polynomial_closed (scalar_mem V h) ht hg hv
  apply acyclic_of_algebraic (L := M) (inv_nat_mem V h)
  have heq : algebraMap L M '' above (algebraMap K L) {t} V =
      above (algebraMap E M) {algebraMap L M t} (algebraMap K E '' (V : Set K)) := by
    unfold above
    rw [Set.image_union, Set.image_singleton, Set.image_image, Set.image_image]
    simp_rw [hc]
  rw [heq]
  exact he

lemma relative_line_aux {U : Type u} [Field U] [Algebra K U] [Algebra L U]
    [IsScalarTower K L U] [Algebra.IsAlgebraic L U] [IsAlgClosed U] [CharZero U] [CharZero L]
    (V : ValuationSubring K) (h : ∀ r : k, algebraMap k K r ∈ V)
    (ht : Transcendental K t) (hg : K⟮t⟯ = ⊤) : Acyclic (above (algebraMap K L) {t} V) := by
  let E := algebraicClosure K U
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  let u := algebraMap L U t
  let M := E⟮u⟯
  have hm (x : L) : algebraMap L U x ∈ M := by
    have hx : x ∈ K⟮t⟯ := by rw [hg]; exact mem_top ..
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain rfl : x = t := hx; exact mem_adjoin_simple_self E u
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K E U]
      exact M.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  let f : L →+* M := (algebraMap L U).codRestrict M.toSubring hm
  let := f.toAlgebra
  have : IsScalarTower L M U := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.of_injective
    (IsScalarTower.toAlgHom L M U) (algebraMap M U).injective
  apply lift_line (E := E) (M := M) _ V h
  · apply (transcendental_algebraMap_iff (algebraMap M U).injective).mp
    apply (Algebra.IsAlgebraic.transcendental_iff K E).mp
    exact (transcendental_algebraMap_iff (algebraMap L U).injective).mpr ht
  · apply IntermediateField.lift_injective
    rw [lift_adjoin_simple, lift_top]
    rfl
  · intro x
    apply (algebraMap M U).injective
    rw [← IsScalarTower.algebraMap_apply E M U, ← IsScalarTower.algebraMap_apply K E U,
      ← IsScalarTower.algebraMap_apply L M U, ← IsScalarTower.algebraMap_apply K L U]

/- Relative affine lines over valuation rings containing a field of characteristic
zero are acyclic, without an algebraic closedness assumption. -/
theorem acyclic_relative_line [CharZero L] (V : ValuationSubring K)
    (h : ∀ r : k, algebraMap k K r ∈ V) (ht : Transcendental K t) (hg : K⟮t⟯ = ⊤) :
    Acyclic (above (algebraMap K L) {t} V) :=
  relative_line_aux (U := AlgebraicClosure L) V h ht hg

/- Acyclicity is preserved by adjoining a polynomial variable. -/
theorem acyclic_polynomial [CharZero L]
    (ha : ∀ V ∈ domain A, ∀ r : k, algebraMap k K r ∈ V)
    (ht : Transcendental K t) (hg : K⟮t⟯ = ⊤) (h : Acyclic A) :
    Acyclic (above (algebraMap K L) {t} A) :=
  (acyclic_above_iff _ (fun V hv => acyclic_relative_line V (ha V hv) ht hg)).mpr
    (polynomial_coeff ha ht hg h)

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Valuation cohomology under étale extensions -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open scoped TensorProduct
open Algebra.TensorProduct

universe u

section General

variable {L T : Type u} [Field L] [CommRing T]

/- The common ring of a valuation domain defined by a normal subring of its fraction
field is exactly the given subring. -/
theorem normal_image [IsIntegrallyClosed T] (f : T →+* L)
    (hf : Function.Injective f) (hg : ∀ z : L, ∃ x y, z = f x / f y) :
    regular (Set.range f) = f.range := by
  have : IsIntegrallyClosed f.range := IsIntegrallyClosed.of_equiv
    (RingEquiv.ofBijective f.rangeRestrict
      ⟨fun x y h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)
  have : IsFractionRing f.range L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, y, he⟩ := hg z
    exact ⟨f.rangeRestrict x, f.rangeRestrict y, he⟩
  change regular (f.range : Set L) = f.range
  rw [regular_eq, Subring.closure_eq]
  exact SetLike.ext fun x => IsIntegrallyClosed.isIntegral_iff.trans
    ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

lemma normal_etale (P : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    (Q : Type u) [CommRing Q] [IsDomain Q] [Algebra P Q] [Algebra.Etale P Q] :
    IsIntegrallyClosed Q := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ _
  exact (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime P Q p
    (Localization.AtPrime p)).2

end General

variable (R S K L : Type u) [CommRing R] [CommRing S] [Field K] [Field L]
  [Algebra R S] [Algebra R K] [Algebra S L] [Algebra R L] [Algebra K L]
  [IsScalarTower R S L] [IsScalarTower R K L] [IsFractionRing R K] [IsFractionRing S L]

def tensorMap : S ⊗[R] K →ₐ[S] L :=
  lift (Algebra.ofId S L) (IsScalarTower.toAlgHom R K L) (fun _ _ => Commute.all ..)

lemma tensor_inj : Function.Injective (tensorMap R S K L) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) (tensorMap R S K L).toRingHom).mpr
  intro x y
  refine ⟨fun h => congrArg _ h, fun h => ?_⟩
  change tensorMap R S K L (algebraMap S _ x) = tensorMap R S K L (algebraMap S _ y) at h
  rw [AlgHom.commutes, AlgHom.commutes] at h
  rw [IsFractionRing.injective S L h]

variable [Algebra.Etale R S]

include R S in
omit [IsFractionRing R K] in
lemma generic_algebraic : Algebra.IsAlgebraic K L := by
  have := Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  let i : K ⊗[R] S →ₐ[K] L :=
    lift (Algebra.ofId K L) (IsScalarTower.toAlgHom R S L) (fun _ _ => Commute.all ..)
  have h (s : S) : algebraMap S L s ∈ algebraicClosure K L := by
    have h := (IsIntegral.of_finite K ((1 : K) ⊗ₜ[R] s)).isAlgebraic.algHom i
    apply mem_algebraicClosure_iff.mpr
    simpa [i, lift_tmul] using h
  constructor
  intro x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective S x
  exact mem_algebraicClosure_iff.mp (div_mem (h a) (h b))

omit [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L] [IsFractionRing R K]
  [Algebra R K] in
lemma fibre (V : ValuationSubring K) [Algebra R V]
    (f : (V ⊗[R] S) →+* L) (hi : Function.Injective f)
    (he : ∀ (v : V) (s : S), f (v ⊗ₜ[R] s) = algebraMap S L s * algebraMap K L v) :
    regular (above (algebraMap K L) (Set.range (algebraMap S L)) V) = f.range := by
  have : IsDomain (V ⊗[R] S) := hi.isDomain f
  have := normal_etale V (V ⊗[R] S)
  have hg (z : L) : ∃ x y, z = f x / f y := by
    obtain ⟨x, y, -, h⟩ := IsFractionRing.div_surjective S z
    exact ⟨1 ⊗ₜ[R] x, 1 ⊗ₜ[R] y, by
      simpa only [he, OneMemClass.coe_one, map_one, mul_one] using h.symm⟩
  rw [← normal_image f hi hg]
  have hd : domain (above (algebraMap K L) (Set.range (algebraMap S L)) V) =
      domain (Set.range f) := by
    ext W
    constructor
    · rintro hw _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul v s =>
        rw [he]
        exact mul_mem (hw (Or.inr ⟨_, rfl⟩)) (hw (Or.inl ⟨_, v.2, rfl⟩))
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · rintro hw _ (⟨a, ha, rfl⟩ | ⟨s, rfl⟩)
      · exact hw ⟨(⟨a, ha⟩ : V) ⊗ₜ[R] 1, by simp [he]⟩
      · exact hw ⟨(1 : V) ⊗ₜ[R] s, by simp [he]⟩
  ext x
  rw [mem_regular, mem_regular, hd]

lemma etale_value {A : Set K} (ha : ∀ V ∈ domain A, ∀ r : R, algebraMap R K r ∈ V)
    (W : domain A) (x : L) :
    (∃ y ∈ extend S (centreModule ha W), tensorMap R S K L y = x) ↔
      x ∈ (pushCoeff (algebraMap K L) A (Set.range (algebraMap S L))).group W := by
  let V := W.1
  let := ((algebraMap R K).codRestrict V.toSubring (ha V W.2)).toAlgebra
  have : IsScalarTower R V K := .of_algebraMap_eq fun _ => rfl
  let g := IsScalarTower.toAlgHom R V K
  let f : (V ⊗[R] S) →+* L := (tensorMap R S K L).toRingHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id S S) g).toRingHom.comp
      (Algebra.TensorProduct.comm R V S).toRingHom)
  have hi : Function.Injective f := by
    have ht := Module.Flat.lTensor_preserves_injective_linearMap (M := S) g.toLinearMap
      (show Function.Injective g.toLinearMap from IsFractionRing.injective V K)
    exact (tensor_inj R S K L).comp (ht.comp (Algebra.TensorProduct.comm R V S).injective)
  have he (v : V) (s : S) : f (v ⊗ₜ[R] s) = algebraMap S L s * algebraMap K L v := by
    simp [f, comm_tmul, map_tmul, tensorMap, g]
  have hj (s : S) (v : K) : tensorMap R S K L (s ⊗ₜ[R] v) =
      algebraMap S L s * algebraMap K L v := by simp [tensorMap]
  change _ ↔ x ∈ regular (above (algebraMap K L) (Set.range (algebraMap S L)) V)
  rw [fibre R S K L V f hi he]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply extend_induction S hy
    · intro s v hv
      exact ⟨(⟨v, hv⟩ : V) ⊗ₜ[R] s, (he _ _).trans (hj _ _).symm⟩
    · intro a b h₁ h₂
      rw [map_add]
      exact add_mem h₁ h₂
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul v s => exact ⟨_, extend_tmul S (centreModule ha W) s (x := v.1) v.2,
        (hj s v).trans (he v s).symm⟩
    | add a b ia ib =>
      obtain ⟨u, hu, hu'⟩ := ia
      obtain ⟨v, hv, hv'⟩ := ib
      exact ⟨u + v, add_mem hu hv, by rw [map_add, hu', hv', map_add]⟩

/- Étale extensions of integral domains preserve acyclicity in characteristic zero. -/
theorem acyclic_etale [CharZero L] (h : Acyclic (Set.range (algebraMap R K))) :
    Acyclic (Set.range (algebraMap S L)) := by
  have := generic_algebraic R S K L
  let A := Set.range (algebraMap R K)
  let B := Set.range (algebraMap S L)
  have he : above (algebraMap K L) B A = B := by
    apply Set.union_eq_self_of_subset_left
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨algebraMap R S r, by rw [← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]⟩
  change Acyclic B
  rw [← he, acyclic_algebraic_iff]
  have ha : ∀ V ∈ domain A, ∀ r : R, algebraMap R K r ∈ V := fun _ hv r => hv ⟨r, rfl⟩
  exact acyclic_of_flat ha _ (tensorMap R S K L).toAddMonoidHom (tensor_inj R S K L)
    (fun W => SetLike.ext (etale_value R S K L ha W)) h

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Smooth affine charts with acyclic valuation domains -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open IntermediateField Polynomial

universe u

/- Acyclicity in any choice of fraction field of characteristic zero. -/
def RingAcyclic (R : Type u) [CommRing R] : Prop :=
  ∀ (L : Type u) [Field L] [CharZero L] [Algebra R L] [IsFractionRing R L],
    Acyclic (Set.range (algebraMap R L))

variable {R S k : Type u} [CommRing R] [CommRing S] [Field k]

/- Transport across an isomorphism of coordinate rings. -/
theorem RingAcyclic.equiv (h : RingAcyclic R) (e : R ≃+* S) : RingAcyclic S := by
  intro L _ _ _ _
  let f := (algebraMap S L).comp e.toRingHom
  let := f.toAlgebra
  have hf : Function.Injective f := (IsFractionRing.injective S L).comp e.injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr hf
  have : IsFractionRing R L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, y, -, he⟩ := IsFractionRing.div_surjective S z
    refine ⟨e.symm x, e.symm y, ?_⟩
    change z = algebraMap S L (e (e.symm x)) / algebraMap S L (e (e.symm y))
    simpa using he.symm
  have he : Set.range (algebraMap R L) = Set.range (algebraMap S L) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨e a, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨e.symm b, congrArg (algebraMap S L) (e.apply_symm_apply b)⟩
  rw [← he]
  exact h L

lemma ringAcyclic_field (k : Type u) [Field k] : RingAcyclic k := by
  intro L _ _ _ _
  have he : Set.range (algebraMap k L) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective k x
    exact ⟨a / b, map_div₀ ..⟩
  rw [he]
  exact (Coeff.structure_resolves _).exact ⊤ fun _ _ => ValuationSubring.mem_top _

lemma ringAcyclic_polynomial [IsDomain R] [CharZero R] [Algebra k R]
    (h : RingAcyclic R) : RingAcyclic R[X] := by
  intro L _ _ _ _
  let K := FractionRing R
  let t := algebraMap R[X] L X
  let f := (algebraMap R[X] L).comp (algebraMap R R[X])
  have hf : Function.Injective f := (IsFractionRing.injective R[X] L).comp C_injective
  let := f.toAlgebra
  have : IsScalarTower R R[X] L := .of_algebraMap_eq fun _ => rfl
  let := (IsFractionRing.lift (K := K) hf).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap hf r).symm
  have : Algebra.IsAlgebraic R K := by
    constructor
    intro z
    obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective R z
    have hn := mem_nonZeroDivisors_iff_ne_zero.mp hb
    refine ⟨C b * X - C a, ?_, ?_⟩
    · intro h
      have hh := congrArg (fun p : R[X] => p.coeff 1) h
      simp [hn] at hh
    · rw [map_sub, map_mul, aeval_X, aeval_C, aeval_C, ← he, mul_div_cancel₀ _
        ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hn), sub_self]
  have ht : Transcendental K t := Transcendental.extendScalars K
    ((transcendental_algebraMap_iff (IsFractionRing.injective R[X] L)).mpr (transcendental_X R))
  let A := Set.range (algebraMap R K)
  let B := above (algebraMap K L) {t} A
  have he (r : R) : algebraMap R[X] L (C r) = algebraMap K L (algebraMap R K r) :=
    IsScalarTower.algebraMap_apply R K L r
  have hp (P : Subring L) (hp : B ⊆ P) (p : R[X]) : algebraMap R[X] L p ∈ P := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, he]
      exact mul_mem (hp (Or.inl ⟨_, ⟨a, rfl⟩, rfl⟩)) (pow_mem (hp (Or.inr rfl)) _)
  have hg : K⟮t⟯ = ⊤ := by
    apply top_unique
    intro x _
    have hu : B ⊆ K⟮t⟯.toSubring := by
      rintro _ (⟨c, -, rfl⟩ | rfl)
      · exact K⟮t⟯.algebraMap_mem c
      · exact mem_adjoin_simple_self K t
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R[X] x
    exact div_mem (hp _ hu a) (hp _ hu b)
  have hd : domain (Set.range (algebraMap R[X] L)) = domain B := by
    ext W
    constructor
    · rintro hw _ (⟨_, ⟨a, rfl⟩, rfl⟩ | rfl)
      · exact hw ⟨C a, he a⟩
      · exact hw ⟨X, rfl⟩
    · rintro hw _ ⟨p, rfl⟩
      exact hp _ hw p
  apply (acyclic_congr hd).mpr
  let := ((algebraMap R K).comp (algebraMap k R)).toAlgebra
  have ha (V : ValuationSubring K) (hv : V ∈ domain A) (r : k) : algebraMap k K r ∈ V :=
    hv ⟨algebraMap k R r, rfl⟩
  exact acyclic_polynomial ha ht hg (h K)

/- Valuation acyclicity of polynomial rings over a field of characteristic zero. -/
theorem ringAcyclic_mvPolynomial (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    RingAcyclic (MvPolynomial (Fin n) k) := by
  induction n with
  | zero =>
    exact (ringAcyclic_field k).equiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    exact (ringAcyclic_polynomial (k := k) ih).equiv
      (MvPolynomial.finSuccEquiv k n).symm.toRingEquiv

/- Étale domain algebras over an acyclic domain are acyclic. -/
theorem RingAcyclic.etale (h : RingAcyclic R) (S : Type u) [CommRing S] [IsDomain R]
    [CharZero R] [IsDomain S] [Algebra R S] [Algebra.Etale R S] : RingAcyclic S := by
  intro L _ _ _ _
  let K := FractionRing R
  let f := (algebraMap S L).comp (algebraMap R S)
  have hf : Function.Injective f := (IsFractionRing.injective S L).comp
    (FaithfulSMul.algebraMap_injective R S)
  let := f.toAlgebra
  have : IsScalarTower R S L := .of_algebraMap_eq fun _ => rfl
  let := (IsFractionRing.lift (K := K) hf).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap hf r).symm
  exact acyclic_etale R S K L (h K)

/- A smooth algebra of finite presentation over a field of characteristic zero is
covered by principal opens whose rings have acyclic valuation domains. -/
theorem smooth_neighbourhood (k : Type u) [Field k] [CharZero k] [IsDomain R] [Algebra k R]
    [Algebra.Smooth k R] (p : Ideal R) [p.IsPrime] :
    ∃ f ∉ p, RingAcyclic (Localization.Away f) := by
  obtain ⟨f, hf, n, a, ht, he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  have hn : f ≠ 0 := fun h => hf (h ▸ p.zero_mem)
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  exact ⟨f, hf, (ringAcyclic_mvPolynomial k n).etale _⟩

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Centres of valuations on separated models -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace

universe u

variable {K k : Type u} [Field K] [Field k] {X Y : Scheme.{u}} {A : Set K}

/- Inclusion of the generic point of the spectrum of a valuation ring. -/
def inclusion (V : ValuationSubring K) : Spec (.of K) ⟶ Spec (.of V) :=
  Spec.map (CommRingCat.ofHom (algebraMap V K))

lemma dominant_inclusion (V : ValuationSubring K) : IsDominant (inclusion V) := by
  rw [isDominant_iff]
  change DenseRange (PrimeSpectrum.comap (algebraMap V K))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective V K)]
  exact bot_le

/- The valuations over `A` which admit a centre in the open `U`. -/
def centres (A : Set K) (η : Spec (.of K) ⟶ Y) (U : Y.Opens) : Set (domain A) :=
  {V | ∃ f : Spec (.of V.1) ⟶ Y, inclusion V.1 ≫ f = η ∧ f (IsLocalRing.closedPoint V.1) ∈ U}

section Centres

variable {η : Spec (.of K) ⟶ Y} {U T : Y.Opens}

/- The set of centres grows with the open. -/
theorem centres_mono (h : U ≤ T) : centres A η U ⊆ centres A η T := by
  rintro V ⟨f, hf, hv⟩
  exact ⟨f, hf, h hv⟩

/- A separated model has at most one centre of a given valuation. -/
theorem centres_inf [Y.IsSeparated] : centres A η (U ⊓ T) = centres A η U ∩ centres A η T := by
  refine Set.Subset.antisymm (Set.subset_inter (centres_mono inf_le_left)
    (centres_mono inf_le_right)) ?_
  rintro V ⟨⟨f, hf, hu⟩, ⟨g, hg, ht⟩⟩
  have := dominant_inclusion V.1
  obtain rfl : f = g := ext_of_isDominant (inclusion V.1) (hf.trans hg.symm)
  exact ⟨f, hf, hu, ht⟩

/- At a union of opens the set of centres is the union of the respective sets. -/
theorem centres_iSup {ι : Type u} (U : ι → Y.Opens) :
    centres A η (⨆ i, U i) = ⋃ i, centres A η (U i) := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => centres_mono (le_iSup U i))
  rintro V ⟨f, hf, hu⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hu
  exact Set.mem_iUnion.mpr ⟨i, f, hf, hi⟩

/- Properness makes the centre tests over the base independent of the model. -/
theorem centres_preimage (f : Y ⟶ X) [IsProper f] (U : X.Opens) :
    centres A η (f ⁻¹ᵁ U) = centres A (η ≫ f) U := by
  ext V
  constructor
  · rintro ⟨g, hg, hu⟩
    exact ⟨g ≫ f, by rw [← Category.assoc, hg], hu⟩
  · rintro ⟨g, hg, hu⟩
    have hv : ValuativeCriterion.Existence f := by
      have h : UniversallyClosed f := inferInstance
      rw [UniversallyClosed.eq_valuativeCriterion] at h
      exact h.1
    obtain ⟨l, hl, he⟩ := (hv {
      R := V.1
      K := K
      i₁ := η
      i₂ := g
      commSq := ⟨hg.symm⟩ }).exists_lift
    refine ⟨l, hl, ?_⟩
    change (l ≫ f) (IsLocalRing.closedPoint V.1) ∈ U
    rwa [he]

end Centres

section Generic

variable [IsIntegral Y] (e : Y.functionField ≅ CommRingCat.of K)

/- A generic point expressed in the chosen common field. -/
def genericMap : Spec (.of K) ⟶ Y := Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y)

/- Evaluation of regular functions in the common function field. -/
def value (U : Y.Opens) [Nonempty U] : Γ(Y, U) →+* K :=
  (Y.germToFunctionField U ≫ e.hom).hom

/- Evaluation is injective on every nonempty open. -/
theorem value_injective (U : Y.Opens) [Nonempty U] : Function.Injective (value e U) :=
  (ConcreteCategory.bijective_of_isIso e.hom).1.comp (Y.germToFunctionField_injective U)

/- Evaluation is unchanged by restriction. -/
theorem value_res {U T : Y.Opens} [Nonempty U] [Nonempty T] (i : T ≤ U) (x : Γ(Y, U)) :
    value e T ((Y.presheaf.map (homOfLE i).op).hom x) = value e U x := by
  change ((Y.presheaf.map (homOfLE i).op ≫ Y.germToFunctionField T) ≫ e.hom).hom x = _
  rw [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
  rfl

/- Evaluation on an affine open identifies the common field with a fraction field. -/
theorem value_fraction {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    let := (value e U).toAlgebra; IsFractionRing Γ(Y, U) K := by
  let := (value e U).toAlgebra
  have h := functionField_isFractionRing_of_isAffineOpen Y U hu
  have : FaithfulSMul Γ(Y, U) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (value_injective e U)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective Γ(Y, U) z
  exact ⟨a, b, map_div₀ e.hom.hom _ _⟩

lemma spec_value {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (value e U)) ≫ hu.fromSpec = genericMap e := by
  change Spec.map (Y.germToFunctionField U ≫ e.hom) ≫ hu.fromSpec = _
  rw [Spec.map_comp, Category.assoc]
  exact congrArg (Spec.map e.hom ≫ ·) (hu.fromSpecStalk_eq_fromSpecStalk
    (x := genericPoint Y) ((genericPoint_specializes _).mem_open U.2 (Classical.arbitrary U).2))

/- A valuation has centre in an affine open exactly when it contains its coordinate ring. -/
theorem centres_affine {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U) (V : domain A) :
    V ∈ centres A (genericMap e) U ↔ Set.range (value e U) ⊆ V.1 := by
  constructor
  · rintro ⟨f, hf, h⟩
    have hs : Set.range f ⊆ Set.range hu.fromSpec := by
      rw [hu.range_fromSpec]
      rintro _ ⟨x, rfl⟩
      change x ∈ f ⁻¹ᵁ U
      rw [Scheme.preimage_eq_top_of_closedPoint_mem f h]
      trivial
    obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift hu.fromSpec f hs)
    have he : g ≫ CommRingCat.ofHom (algebraMap V.1 K) = CommRingCat.ofHom (value e U) := by
      apply Spec.map_injective
      rw [← cancel_mono hu.fromSpec, Spec.map_comp_assoc, hg, IsOpenImmersion.lift_fac,
        spec_value]
      exact hf
    rintro _ ⟨x, rfl⟩
    have he' : (g.hom x : K) = value e U x := congrArg (fun a : Γ(Y, U) ⟶ CommRingCat.of K =>
      a.hom x) he
    exact he' ▸ (g.hom x).2
  · intro h
    let g : Γ(Y, U) ⟶ CommRingCat.of V.1 :=
      CommRingCat.ofHom ((value e U).codRestrict V.1.toSubring fun x => h ⟨x, rfl⟩)
    refine ⟨Spec.map g ≫ hu.fromSpec, ?_, ?_⟩
    · rw [inclusion, ← Spec.map_comp_assoc]
      exact spec_value e hu
    · rw [← SetLike.mem_coe, ← hu.range_fromSpec]
      exact ⟨_, rfl⟩

end Generic

/- A smooth model with a fixed identification of the generic point over the field. -/
structure Model (i : k →+* K) (Y : Scheme.{u}) [IsIntegral Y] where
  s : Y ⟶ Spec (.of k)
  [smooth : Smooth s]
  e : Y.functionField ≅ CommRingCat.of K
  over : genericMap e ≫ s = Spec.map (CommRingCat.ofHom i)

attribute [instance] Model.smooth

namespace Model

variable [IsIntegral Y] {i : k →+* K} (m : Model i Y)

/- Valuations of the common field containing the constants and centred in `U`. -/
abbrev overOpen (U : Y.Opens) := centres (Set.range i) (genericMap m.e) U

lemma constants {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    ∃ b : CommRingCat.of k ⟶ Γ(Y, U), b.hom.FiniteType ∧
      ∀ a : k, value m.e U (b.hom a) = i a := by
  obtain ⟨b, hb⟩ := Spec.map_surjective (hu.fromSpec ≫ m.s)
  have he : b ≫ CommRingCat.ofHom (value m.e U) = CommRingCat.ofHom i := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, spec_value, m.over]
  refine ⟨b, ?_, fun a => congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of K => f.hom a) he⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
  infer_instance

/- The domain of an affine chart lies over the fixed constants. -/
theorem over_constants {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    domain (Set.range (value m.e U)) ⊆ domain (Set.range i) := by
  obtain ⟨b, -, hb⟩ := m.constants hu
  apply domain_anti
  rintro _ ⟨a, rfl⟩
  exact ⟨b.hom a, hb a⟩

lemma finite_domain {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    ∃ T ⊆ Set.range (value m.e U), T.Finite ∧
      ∀ V : domain (Set.range i), T ⊆ V.1 → V ∈ m.overOpen U := by
  obtain ⟨b, hb, he⟩ := m.constants hu
  let := b.hom.toAlgebra
  have : Algebra.FiniteType k Γ(Y, U) := hb
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := Γ(Y, U))
  refine ⟨value m.e U '' (s : Set Γ(Y, U)), Set.image_subset_range .., s.finite_toSet.image _, ?_⟩
  intro V hv
  apply (centres_affine m.e hu V).mpr
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ Algebra.adjoin k (s : Set Γ(Y, U)) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x h => exact hv ⟨_, h, rfl⟩
  | algebraMap r => exact V.2 ⟨r, (he r).symm⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/- Vanishing near an affine domain can be checked directly on the points over it. -/
theorem near_iff {U : Y.Opens} [Nonempty U] (hu : IsAffineOpen U)
    {P : domain (Set.range i) → Prop} :
    Near (Set.range i) (Set.range (value m.e U)) P ↔ ∀ V ∈ m.overOpen U, P V := by
  obtain ⟨T, ht, hf, hT⟩ := m.finite_domain hu
  exact ⟨fun h V hv => h.at_point V ((centres_affine m.e hu V).mp hv),
    fun h => ⟨T, ht, hf, fun V hv => h V (hT V hv)⟩⟩

/- Centre in an open is an open condition on valuations. -/
theorem open_test (U : Y.Opens) (V : domain (Set.range i)) (hv : V ∈ m.overOpen U) :
    Near (Set.range i) V.1 (fun W => W ∈ m.overOpen U) := by
  obtain ⟨g, hg, hx⟩ := hv
  obtain ⟨P, hp, hx', hpu⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
  have : Nonempty P := ⟨⟨_, hx'⟩⟩
  have ht := (centres_affine m.e hp V).mp ⟨g, hg, hx'⟩
  exact Near.res ((m.near_iff hp).mpr (fun _ hw => centres_mono hpu hw)) (domain_anti ht)

include m in
/- A smooth model has a basis of nonempty affine charts with acyclic valuation domains. -/
theorem basis [CharZero k] :
    Opens.IsBasis {U : Y.Opens | IsAffineOpen U ∧ Nonempty U ∧ RingAcyclic Γ(Y, U)} := by
  rw [Opens.isBasis_iff_nbhd]
  intro T x hx
  obtain ⟨U, hu, hux, hut⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
  have hu : IsAffineOpen U := hu
  have : Nonempty U := ⟨⟨_, hux⟩⟩
  let g := (Scheme.ΓSpecIso (.of k)).inv ≫ m.s.appLE ⊤ U le_top
  let := g.hom.toAlgebra
  have : Algebra.Smooth k Γ(Y, U) := by
    change g.hom.Smooth
    rw [CommRingCat.hom_comp, RingHom.Smooth.respectsIso.cancel_left_isIso]
    exact m.s.smooth_appLE (isAffineOpen_top _) hu le_top
  let y : U := ⟨x, hux⟩
  obtain ⟨f, hf, h⟩ := smooth_neighbourhood k (hu.primeIdealOf y).asIdeal
  have hm : x ∈ Y.basicOpen f := (hu.mem_basicOpen_iff_notMem_primeIdealOf y f).mpr hf
  have := hu.isLocalization_basicOpen f
  exact ⟨Y.basicOpen f, ⟨hu.basicOpen f, ⟨⟨_, hm⟩⟩,
    h.equiv (IsLocalization.algEquiv (Submonoid.powers f) _ _).toRingEquiv⟩, hm,
    (Y.basicOpen_le f).trans hut⟩

end Model

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Sheaves of discontinuous families indexed by the centres of valuations -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Opposite

universe u

variable {K k : Type u} [Field K] [Field k] {i : k →+* K}
  {Y : Scheme.{u}} [IsIntegral Y] {A : Set K}

namespace Stage

variable (D : Stage A)

/- Arbitrary cochains on a subset of the valuation domain. -/
abbrev Family (P : Set (domain A)) := ∀ V : P, D.E V.1

/- Restriction from the full valuation domain to a subset. -/
def cut (P : Set (domain A)) : D.Sections →+ D.Family P where
  toFun x V := x V.1
  map_zero' := rfl
  map_add' _ _ := rfl

/- Every family extends to the full domain. -/
theorem cut_surjective (P : Set (domain A)) : Function.Surjective (D.cut P) := by
  classical
  intro x
  refine ⟨fun V => if h : V ∈ P then x ⟨V, h⟩ else 0, ?_⟩
  funext V
  exact dite_eq_left V.2

/- An extension operator, only used when followed by restriction to the original open. -/
def lift (P : Set (domain A)) : D.Family P →+ D.Sections where
  toFun x V := by classical exact if h : V ∈ P then x ⟨V, h⟩ else 0
  map_zero' := by funext V; dsimp; split <;> rfl
  map_add' := by intro x y; funext V; simp; split <;> simp

/- Extending a family then restricting it gives the original family. -/
theorem cut_lift (P : Set (domain A)) (x : D.Family P) : D.cut P (D.lift P x) = x := by
  funext V
  exact dite_eq_left V.2

/- Differential followed by restriction. -/
def onFamily (P : Set (domain A)) : D.Family P →+ D.nextStage.Family P :=
  (D.nextStage.cut P).comp (D.diff.comp (D.lift P))

/- The differential on a valuation-open set only depends on values there. -/
theorem onFamily_cut {P : Set (domain A)} (hp : ∀ V ∈ P, Near A V.val (fun W => W ∈ P))
    (x : D.Sections) : D.onFamily P (D.cut P x) = D.nextStage.cut P (D.diff x) := by
  funext V
  have h : D.lift P (D.cut P x) - x ∈ D.B V.1 := by
    apply D.vanish
    apply (hp _ V.2).imp
    intro W hw
    exact sub_eq_zero.mpr (congrFun (D.cut_lift P (D.cut P x)) ⟨W, hw⟩)
  have he := (D.diff_zero _ _).mpr h
  rw [map_sub, Pi.sub_apply] at he
  exact sub_eq_zero.mp he

end Stage

namespace Model

variable (m : Model i Y) (D : Stage (Set.range i))

/- The presheaf of all families over valuations with centre in the argument. -/
def cochainPre : TopCat.Presheaf Ab.{u} Y where
  obj U := AddCommGrpCat.of (D.Family (m.overOpen U.unop))
  map {_U _V} j := AddCommGrpCat.ofHom {
    toFun := fun x W => x ⟨W.1, centres_mono j.unop.le W.2⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Y.IsSeparated]

/- Arbitrary families glue since a valuation has at most one centre. -/
theorem cochainPre_sheaf : (m.cochainPre D).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab.{u}) _).mpr ?_
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ ?_
  intro ι U sf hsf
  change ∀ j, D.Family (m.overOpen (U j)) at sf
  have compat (a b : ι) (V : domain (Set.range i)) (ha : V ∈ m.overOpen (U a))
      (hb : V ∈ m.overOpen (U b)) : sf a ⟨V, ha⟩ = sf b ⟨V, hb⟩ := by
    have hm : V ∈ m.overOpen (U a ⊓ U b) := by
      rw [overOpen, centres_inf]; exact ⟨ha, hb⟩
    exact congrFun (hsf a b) ⟨V, hm⟩
  have hex (V : m.overOpen (iSup U)) : ∃ j, V.1 ∈ m.overOpen (U j) := by
    have h : V.1 ∈ centres (Set.range i) (genericMap m.e) (iSup U) := V.2
    rw [centres_iSup] at h
    exact Set.mem_iUnion.mp h
  choose idx hi using hex
  refine ⟨fun V => sf (idx V) ⟨V.1, hi V⟩, ?_, ?_⟩
  · intro j
    funext V
    exact compat _ j V.1 _ V.2
  · intro y hy
    funext V
    exact congrFun (hy (idx V)) ⟨V.1, hi V⟩

/- The sheaf of discontinuous cochains on a model. -/
def cochain : TopCat.Sheaf Ab.{u} Y := ⟨m.cochainPre D, m.cochainPre_sheaf D⟩

/- The cochain sheaves are flasque. -/
theorem cochain_flasque : TopCat.Sheaf.IsFlasque (m.cochain D) where
  epi {U T} j := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨y, rfl⟩ := D.cut_surjective (m.overOpen T.unop) x
    exact ⟨D.cut (m.overOpen U.unop) y, rfl⟩

/- The quotient differentials give maps of sheaves on the model. -/
def differential : m.cochain D ⟶ m.cochain D.nextStage :=
  (CategoryTheory.Sheaf.homEquiv).symm {
    app := fun U => AddCommGrpCat.ofHom (D.onFamily (m.overOpen U.unop))
    naturality := by
      intro U T j
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      obtain ⟨y, rfl⟩ := D.cut_surjective (m.overOpen U.unop) x
      change D.onFamily (m.overOpen T.unop) (D.cut _ y) =
        (m.cochainPre D.nextStage).map j (D.onFamily (m.overOpen U.unop) (D.cut _ y))
      rw [D.onFamily_cut (m.open_test _), D.onFamily_cut (m.open_test _)]
      rfl }

/- Differential of a section given by a full family. -/
theorem differential_cut (U : Y.Opens) (x : D.Sections) :
    (m.differential D).hom.app (op U) (D.cut (m.overOpen U) x) =
      D.nextStage.cut (m.overOpen U) (D.diff x) := D.onFamily_cut (m.open_test _) x

/- Consecutive differentials have zero composite. -/
theorem differential_comp : m.differential D ≫ m.differential D.nextStage = 0 := by
  ext U x
  obtain ⟨y, rfl⟩ := D.cut_surjective (m.overOpen U.unop) x
  change (m.differential D.nextStage).hom.app (op U.unop)
    ((m.differential D).hom.app (op U.unop) (D.cut _ y)) = 0
  rw [differential_cut]
  refine (m.differential_cut D.nextStage U.unop (D.diff y)).trans ?_
  exact (congrArg (D.nextStage.nextStage.cut (m.overOpen U.unop)) (D.complex.dd 0 y)).trans
    (map_zero _)

end Model

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## Cycles and local lifting for valuation cochains -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace Opposite

universe u

section Abelian

variable {X : TopCat.{u}} {F G H : TopCat.Sheaf Ab.{u} X}

/- The local lifting test for epimorphisms of sheaves of abelian groups. -/
theorem epi_iff (f : F ⟶ G) : Epi f ↔ ∀ U : Opens X, ∀ x : G.obj.obj (op U), ∀ p ∈ U,
    ∃ V : Opens X, ∃ h : V ≤ U, p ∈ V ∧ ∃ y, f.hom.app (op V) y = G.obj.map (homOfLE h).op x := by
  have : ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization Ab.{u} :=
    ⟨⟨ConcreteCategory.functorialSurjectiveInjectiveFactorizationData _⟩⟩
  rw [← Sheaf.isLocallySurjective_iff_epi' Ab.{u} f]
  constructor
  · intro h U x p hp
    obtain ⟨V, j, ⟨y, hy⟩, hv⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
      f.hom (U := op U) x p hp
    exact ⟨V, j.le, hv, y, hy⟩
  · intro h
    refine ⟨fun {U} x p hp => ?_⟩
    obtain ⟨V, i, hv, y, he⟩ := h U x p hp
    exact ⟨V, homOfLE i, ⟨y, he⟩, hv⟩

/- A section in the kernel of a sheaf map is a section of the categorical kernel. -/
theorem kernel_section (f : F ⟶ G) (U : Opens X) (x : F.obj.obj (op U))
    (hx : f.hom.app (op U) x = 0) : ∃ y, (kernel.ι f).hom.app (op U) y = x := by
  let ev := sheafToPresheaf (Opens.grothendieckTopology X) Ab.{u} ⋙
    (evaluation _ Ab.{u}).obj (op U)
  have h := (ShortComplex.exact_kernel f).map_of_mono_of_preservesKernel ev
    (inferInstanceAs (Mono (kernel.ι f))) (inferInstanceAs (PreservesLimit (parallelPair f 0) ev))
  exact (ShortComplex.ab_exact_iff _).mp h x hx

/- The inclusion of a kernel is injective on sections. -/
theorem kernel_injective (f : F ⟶ G) (U : Opens X) :
    Function.Injective ((kernel.ι f).hom.app (op U)) := by
  have : Mono (kernel.ι f).hom := (sheafToPresheaf _ _).map_mono _
  exact (AddCommGrpCat.mono_iff_injective _).mp (inferInstanceAs (Mono ((kernel.ι f).hom.app _)))

/- Computing the vanishing of a composite on a single section. -/
theorem comp_zero_section (f : F ⟶ G) (g : G ⟶ H) (h : f ≫ g = 0) (U : Opens X)
    (x : F.obj.obj (op U)) : g.hom.app (op U) (f.hom.app (op U) x) = 0 :=
  ConcreteCategory.congr_hom (congrArg (fun k : F ⟶ H => k.hom.app (op U)) h) x

/- Inclusion of a lifted section in a kernel recovers the original section. -/
theorem lift_section (f : F ⟶ G) (g : G ⟶ H) (h : f ≫ g = 0) (U : Opens X)
    (x : F.obj.obj (op U)) : (kernel.ι g).hom.app (op U)
      ((kernel.lift g f h).hom.app (op U) x) = f.hom.app (op U) x :=
  ConcreteCategory.congr_hom
    (congrArg (fun k : F ⟶ G => k.hom.app (op U)) (kernel.lift_ι g f h)) x

/- Pulling a kernel inclusion through restriction. -/
theorem kernel_res (f : F ⟶ G) {V U : Opens X} (i : V ≤ U)
    (x : (kernel f).obj.obj (op U)) :
    (kernel.ι f).hom.app (op V) ((kernel f).obj.map (homOfLE i).op x) =
      F.obj.map (homOfLE i).op ((kernel.ι f).hom.app (op U) x) :=
  ConcreteCategory.congr_hom ((kernel.ι f).hom.naturality (homOfLE i).op) x

end Abelian

variable {K k : Type u} [Field K] [Field k] {i : k →+* K}
  {Y X : Scheme.{u}} [IsIntegral Y] [Y.IsSeparated]

/- Lifting of cycles, written entirely in terms of the family of subsets of valuation
space indexed by opens of the base. -/
def CanLift {A : Set K} (D : Stage A) (P : X.Opens → Set (domain A)) : Prop :=
  ∀ (U : X.Opens) (x : D.nextStage.Sections), D.nextStage.nextStage.cut (P U)
    (D.nextStage.diff x) = 0 → ∀ p ∈ U, ∃ V : X.Opens, V ≤ U ∧ p ∈ V ∧
      ∃ y : D.Sections, D.nextStage.cut (P V) (D.diff y) = D.nextStage.cut (P V) x

namespace Model

variable (m : Model i Y) (D : Stage (Set.range i))

/- Cochains mapping to cycles in the next cochain sheaf. -/
def toCycles : m.cochain D ⟶ kernel (m.differential D.nextStage) :=
  kernel.lift _ (m.differential D) (m.differential_comp D)

/- The epimorphism test for the direct image of the cochain map to cycles. -/
theorem epi_push_iff (f : Y ⟶ X) :
    Epi ((TopCat.Sheaf.pushforward Ab.{u} f.base).map (m.toCycles D)) ↔
      CanLift (X := X) D (fun U => m.overOpen (f ⁻¹ᵁ U)) := by
  rw [epi_iff]
  let g := m.differential D.nextStage
  constructor
  · intro h U x hx p hp
    have hz : g.hom.app (op (f ⁻¹ᵁ U)) (D.nextStage.cut (m.overOpen _) x) = 0 :=
      (m.differential_cut _ _ _).trans hx
    obtain ⟨t, ht⟩ := kernel_section g _ _ hz
    obtain ⟨V, i, hv, y, hy⟩ := h U t p hp
    obtain ⟨z, rfl⟩ := D.cut_surjective (m.overOpen (f ⁻¹ᵁ V)) y
    refine ⟨V, i, hv, z, ?_⟩
    have he := congrArg (fun a => (kernel.ι g).hom.app (op (f ⁻¹ᵁ V)) a) hy
    change (kernel.ι g).hom.app _ ((m.toCycles D).hom.app _ (D.cut _ z)) =
      (kernel.ι g).hom.app _ ((kernel g).obj.map (homOfLE (f.preimage_mono i)).op t) at he
    have hl := (lift_section (m.differential D) g (m.differential_comp D) (f ⁻¹ᵁ V)
      (D.cut _ z)).trans (m.differential_cut D _ z)
    have hr := (kernel_res g (f.preimage_mono i) t).trans
      (congrArg ((m.cochain D.nextStage).obj.map (homOfLE (f.preimage_mono i)).op) ht)
    exact hl.symm.trans (he.trans hr)
  · intro h U t p hp
    obtain ⟨x, hx⟩ := D.nextStage.cut_surjective (m.overOpen (f ⁻¹ᵁ U))
      ((kernel.ι g).hom.app (op (f ⁻¹ᵁ U)) t)
    have hz : D.nextStage.nextStage.cut (m.overOpen (f ⁻¹ᵁ U)) (D.nextStage.diff x) = 0 := by
      rw [← m.differential_cut, hx]
      exact comp_zero_section _ _ (kernel.condition g) _ t
    obtain ⟨V, i, hv, y, hy⟩ := h U x hz p hp
    refine ⟨V, i, hv, D.cut (m.overOpen (f ⁻¹ᵁ V)) y, ?_⟩
    apply kernel_injective g (f ⁻¹ᵁ V)
    change (kernel.ι g).hom.app _ ((m.toCycles D).hom.app _ (D.cut _ y)) =
      (kernel.ι g).hom.app _ ((kernel g).obj.map (homOfLE (f.preimage_mono i)).op t)
    have hl := (lift_section (m.differential D) g (m.differential_comp D) (f ⁻¹ᵁ V)
      (D.cut _ y)).trans (m.differential_cut D _ y)
    have hr := (kernel_res g (f.preimage_mono i) t).trans
      (congrArg ((m.cochain D.nextStage).obj.map (homOfLE (f.preimage_mono i)).op) hx.symm)
    exact hl.trans (hy.trans hr.symm)

/- The short sequence of cycles, cochains and cycles one degree higher. -/
def row : ShortComplex (TopCat.Sheaf Ab.{u} Y) :=
  ShortComplex.mk (kernel.ι (m.differential D)) (m.toCycles D) (by
    rw [← cancel_mono (kernel.ι (m.differential D.nextStage)), Category.assoc, zero_comp,
      toCycles, kernel.lift_ι, kernel.condition])

lemma row_exact : (m.row D).Exact := by
  apply ShortComplex.exact_of_f_is_kernel
  have : Mono (m.row D).f := inferInstanceAs (Mono (kernel.ι (m.differential D)))
  apply KernelFork.IsLimit.ofι'
  intro Z k hk
  change Z ⟶ m.cochain D at k
  have he : k ≫ m.differential D = 0 := by
    change k ≫ kernel.lift _ (m.differential D) (m.differential_comp D) = 0 at hk
    rw [← kernel.lift_ι _ (m.differential D) (m.differential_comp D), ← Category.assoc, hk,
      zero_comp]
  exact ⟨kernel.lift _ k he, kernel.lift_ι ..⟩

/- The fixed flasque resolution of regular functions over the constants. -/
abbrev start (i : k →+* K) := (Coeff.structureCoeff (Set.range i)).stage

include m in
omit [Y.IsSeparated] in
lemma can_lift [CharZero k] [CharZero K] (n : ℕ) :
    CanLift (X := Y) ((start i).obj n) m.overOpen := by
  let C := (start i).complex
  intro U x hx p hp
  obtain ⟨V, ⟨hv, hn, ha⟩, hpv, h⟩ := Opens.isBasis_iff_nbhd.mp m.basis hp
  have hv : IsAffineOpen V := hv
  let := (value m.e V).toAlgebra
  have := value_fraction m.e hv
  have he : C.Exact (Set.range (value m.e V)) :=
    ((Coeff.structure_resolves _).acyclic_iff (m.over_constants hv)).mpr (ha K)
  have hz : C.d (n + 1) x ∈ C.N (n + 2) (Set.range (value m.e V)) := by
    apply (m.near_iff hv (P := fun W => C.d (n + 1) x W = 0)).mpr
    intro W hw
    exact congrFun hx ⟨W, centres_mono h hw⟩
  obtain ⟨y, hy⟩ := he n x hz
  refine ⟨V, h, hpv, y, ?_⟩
  funext W
  change C.G (n + 1) at x
  have hz' := (m.near_iff hv (P := fun Z => (x - C.d n y) Z = 0)).mp hy W.1 W.2
  exact (sub_eq_zero.mp hz').symm

/- On a smooth model the cochains of the valuation resolution map onto the next
cycles as sheaves, so that the cycle sequences are short exact. -/
theorem row_shortExact [CharZero k] [CharZero K] (n : ℕ) :
    (m.row ((start i).obj n)).ShortExact := by
  let B := (start i).obj n
  have h := (m.epi_push_iff B (𝟙 Y)).mpr (m.can_lift n)
  exact ShortComplex.ShortExact.mk' (m.row_exact B)
    (inferInstanceAs (Mono (kernel.ι (m.differential B)))) h

end Model

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

/-! ## The structure sheaf as the degree-zero cycles of the valuation complex -/

namespace MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains.Model

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RationalResolution
open MathlibExt.AlgebraicGeometry.FlasqueModules

universe u

variable {K k : Type u} [Field K] [Field k] {i : k →+* K} {Y : Scheme.{u}} [IsIntegral Y]
  (m : Model i Y) {U : Y.Opens}

/- A valuation centred in an open supplies a point of that open. -/
theorem inhabited (V : m.overOpen U) : Nonempty U := by
  obtain ⟨g, -, h⟩ := V.2
  exact ⟨⟨_, h⟩⟩

lemma value_mem [Nonempty U] (x : Γ(Y, U)) (V : m.overOpen U) :
    value m.e U x ∈ V.1.1 := by
  obtain ⟨g, hg, hx⟩ := V.2
  obtain ⟨T, ht, hT, h⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
  have : Nonempty T := ⟨⟨_, hT⟩⟩
  exact (centres_affine m.e ht V.1).mp ⟨g, hg, hT⟩ ⟨_, value_res m.e h x⟩

/- A regular function defines a family taking its generic value at every valuation
centred in the open. -/
def family (U : Y.Opens) : Γ(Y, U) →+ (start i).Family (m.overOpen U) where
  toFun x V := let := m.inhabited V; value m.e U x
  map_zero' := by funext V; let := m.inhabited V; exact map_zero (value m.e U)
  map_add' x y := by funext V; let := m.inhabited V; exact map_add (value m.e U) x y

variable [Y.IsSeparated]

/- Augmentation of the cochain complex by the underlying additive structure sheaf. -/
def augment : (toAb Y).obj (structureModule Y) ⟶ m.cochain (start i) :=
  (CategoryTheory.Sheaf.homEquiv).symm {
    app := fun U => AddCommGrpCat.ofHom (m.family U.unop)
    naturality := by
      intro U T j
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      funext V
      have := m.inhabited V
      have := m.inhabited (U := U.unop) ⟨V.1, centres_mono j.unop.le V.2⟩
      exact value_res m.e j.unop.le x }

/- Regular functions are cycles. -/
theorem augment_comp : m.augment ≫ m.differential (start i) = 0 := by
  ext U x
  change (m.differential (start i)).hom.app (op U.unop) (m.family _ x) = 0
  by_cases hU : Nonempty U.unop
  · let c : (start i).Sections := fun _ => value m.e U.unop x
    change (m.differential (start i)).hom.app (op U.unop) ((start i).cut _ c) = 0
    rw [differential_cut]
    funext V
    exact ((start i).diff_zero c V.1).mpr ⟨m.value_mem x V, Near.all fun _ => rfl⟩
  · funext V
    exact (hU (m.inhabited V)).elim

/- The augmentation with codomain restricted to the first kernel. -/
def toKernel : (toAb Y).obj (structureModule Y) ⟶ kernel (m.differential (start i)) :=
  kernel.lift _ m.augment m.augment_comp

lemma toKernel_injective [Nonempty U] (hu : IsAffineOpen U) :
    Function.Injective (m.toKernel.hom.app (op U)) := by
  intro x y h
  have he := congrArg ((kernel.ι (m.differential (start i))).hom.app (op U)) h
  have hxy : m.family U x = m.family U y :=
    (lift_section _ _ m.augment_comp U x).symm.trans
      (he.trans (lift_section _ _ m.augment_comp U y))
  let W := Coeff.generic (Set.range i)
  have hw : W ∈ m.overOpen U := (centres_affine m.e hu W).mpr fun _ _ =>
    ValuationSubring.mem_top _
  exact value_injective m.e U (congrFun hxy ⟨W, hw⟩)

omit [Y.IsSeparated] in
lemma regular_range [Nonempty U] (hn : IsNormalIntegral Y) (hu : IsAffineOpen U) :
    regular (Set.range (value m.e U)) = (value m.e U).range := by
  have := isIntegrallyClosed_of_isIntegrallyClosed_stalk U fun x _ => hn x
  let := (value m.e U).toAlgebra
  have := value_fraction m.e hu
  apply normal_image _ (value_injective m.e U)
  intro z
  obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective Γ(Y, U) z
  exact ⟨a, b, h.symm⟩

lemma toKernel_surjective [Nonempty U] (hn : IsNormalIntegral Y) (hu : IsAffineOpen U) :
    Function.Surjective (m.toKernel.hom.app (op U)) := by
  intro t
  let D := start i
  let g := m.differential D
  obtain ⟨x, hx⟩ := D.cut_surjective (m.overOpen U) ((kernel.ι g).hom.app (op U) t)
  have hz : D.nextStage.cut (m.overOpen U) (D.diff x) = 0 := by
    rw [← m.differential_cut, hx]
    exact comp_zero_section _ _ (kernel.condition g) _ t
  have hb (V : m.overOpen U) : x ∈ D.B V.1 := (D.diff_zero x V.1).mp (congrFun hz V)
  let c : K := x (Coeff.generic (Set.range i))
  have hr : c ∈ regular (Set.range (value m.e U)) := by
    apply mem_regular.mpr
    intro W hw
    let V : domain (Set.range i) := ⟨W, m.over_constants hu hw⟩
    exact (hb ⟨V, (centres_affine m.e hu V).mpr hw⟩).1
  rw [regular_range m hn hu] at hr
  obtain ⟨a, ha⟩ := hr
  refine ⟨a, kernel_injective g U ?_⟩
  refine (lift_section _ _ m.augment_comp U a).trans (Eq.trans ?_ hx)
  funext V
  exact ha.trans (((hb V).2.at_point V.1 Set.Subset.rfl).symm)

/- On a normal model the degree-zero cycles are the additive structure sheaf. -/
theorem toKernel_iso (hn : IsNormalIntegral Y) : IsIso m.toKernel := by
  let B := {U : Y.Opens // IsAffineOpen U ∧ Nonempty U}
  have hb : Opens.IsBasis (Set.range (fun U : B => U.1)) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨V, hv, hvx, h⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
    exact ⟨V, ⟨⟨V, hv, ⟨⟨_, hvx⟩⟩⟩, rfl⟩, hvx, h⟩
  apply TopCat.Sheaf.isIso_iff_isIso_basis hb
  intro U
  have := U.2.2
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨m.toKernel_injective U.2.1, m.toKernel_surjective hn U.2.1⟩

end MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains.Model

/-! ## Comparison with the derived functors on module sheaves -/

namespace WantedExt.AlgebraicGeometry.RationalResolutionWanted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.BirationalResolution
open MathlibExt.AlgebraicGeometry.RationalResolution

universe u

open CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

section DegreeZero

variable {Y X : Scheme.{u}} (f : Y ⟶ X)

lemma generic_lift [IsIntegral X] [IsIntegral Y] (hf : IsBirationalMorphism f) :
    f (genericPoint Y) = genericPoint X ∧ IsIso (f.stalkMap (genericPoint Y)) := by
  obtain ⟨p, hp⟩ := hf
  have : Nonempty p.source := p.dense_source.nonempty.to_subtype
  have : IsOpenImmersion (p.source.ι ≫ f) := by
    rw [← hp, Category.comp_id]
    infer_instance
  let z := genericPoint p.source.toScheme
  have hz : p.source.ι z = genericPoint Y := genericPoint_eq_of_isOpenImmersion p.source.ι
  rw [← hz]
  refine ⟨genericPoint_eq_of_isOpenImmersion (p.source.ι ≫ f), ?_⟩
  rw [← isIso_comp_right_iff _ (p.source.ι.stalkMap z), ← Scheme.Hom.stalkMap_comp]
  exact (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion (p.source.ι ≫ f)›).2 z

set_option backward.isDefEq.respectTransparency false in
lemma integral_app [IsProper f] (U : X.Opens) (hU : IsAffineOpen U) :
    (f.app U).hom.IsIntegral := by
  have : IsAffine U := hU
  have h := isIntegral_appTop_of_universallyClosed (f ∣_ U)
  rw [morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.isIntegral_respectsIso.cancel_right_isIso] at h
  change (f.app (U.ι ''ᵁ ⊤)).hom.IsIntegral at h
  rwa [Scheme.Opens.ι_image_top] at h

lemma bijective_of_integral {A B K : CommRingCat.{u}}
    [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
    (g : A ⟶ B) (i : B ⟶ K) (hi : Function.Injective i.hom)
    (h : (g ≫ i).hom = algebraMap A K) (hg : g.hom.IsIntegral) :
    Function.Bijective g.hom := by
  constructor
  · have inj : Function.Injective (g ≫ i).hom := h.symm ▸ IsFractionRing.injective A K
    exact Function.Injective.of_comp (f := i.hom) inj
  · intro b
    have hb := (hg b).map i.hom
    rw [← CommRingCat.hom_comp, h] at hb
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb
    exact ⟨a, hi (show (g ≫ i).hom a = i.hom b by rw [h, ha])⟩

lemma bijective_app [IsIntegral X] [IsIntegral Y] [IsProper f]
    (hf : IsBirationalMorphism f) (hX : IsNormalIntegral X)
    (U : X.Opens) (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) :
    Function.Bijective (f.app U).hom := by
  have : Nonempty U := hne.to_subtype
  have := isIntegrallyClosed_of_isIntegrallyClosed_stalk U fun x _ => hX x
  let y := genericPoint Y
  obtain ⟨hy, hiso⟩ := generic_lift f hf
  change f y = genericPoint X at hy
  have hmem : f y ∈ U := by
    rw [hy]
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hne)
  let A := (X.presheaf.germ U (f y) hmem).hom.toAlgebra
  have frac : IsFractionRing Γ(X, U) (X.presheaf.stalk (f y)) := by
    revert hmem
    rw [hy]
    intro _
    exact functionField_isFractionRing_of_isAffineOpen X U hU
  let e := Y.presheaf.germ (f ⁻¹ᵁ U) y hmem ≫ inv (f.stalkMap y)
  refine bijective_of_integral (f.app U) e ?_ ?_ (integral_app f U hU)
  · exact (ConcreteCategory.bijective_of_isIso (inv (f.stalkMap y))).1.comp
      (germ_injective_of_isIntegral Y y (U := f ⁻¹ᵁ U) hmem)
  · dsimp only [e]
    rw [← Category.assoc, ← Scheme.Hom.germ_stalkMap, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
    rfl

lemma structureUnit_eq : structureUnit f =
    SheafOfModules.unitToPushforwardObjUnit (F := Opens.map f.base) f.toRingCatSheafHom := by
  have : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (F := Opens.map f.base) f.toRingCatSheafHom

lemma structureUnit_iso [IsIntegral X] [IsIntegral Y] [IsProper f]
    (hf : IsBirationalMorphism f) (hX : IsNormalIntegral X) : IsIso (structureUnit f) := by
  let B := {U : X.Opens // IsAffineOpen U ∧ (U : Set X).Nonempty}
  have hb : Opens.IsBasis (Set.range (fun U : B => U.1)) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    exact ⟨V, ⟨⟨V, hV, ⟨x, hxV⟩⟩, rfl⟩, hxV, hVU⟩
  have h : IsIso f.toRingCatSheafHom := by
    refine TopCat.Sheaf.isIso_iff_isIso_basis (φ := f.toRingCatSheafHom) hb fun U => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_app f hf hX U.1 U.2.1 U.2.2
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  rw [ConcreteCategory.isIso_iff_bijective, structureUnit_eq]
  have : IsIso f.toRingCatSheafHom.hom :=
    (sheafToPresheaf _ _).map_isIso f.toRingCatSheafHom
  exact ConcreteCategory.bijective_of_isIso (f.toRingCatSheafHom.hom.app (op U))

lemma normal_localization_of_smooth (k : Type u) [Field k] (S : Type u)
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] (p : Ideal S) [p.IsPrime] (L : Type u)
    [CommRing L] [Algebra S L] [IsLocalization.AtPrime L p] : IsIntegrallyClosed L := by
  obtain ⟨f, hf, n, a, ht, he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let q := p.map (algebraMap S (Localization.Away f))
  have hd := (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ p inferInstance hd
  have hq : q.under S = p :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) _ inferInstance hd
  have : IsLocalization.AtPrime (Localization.AtPrime q) p := by
    have h := IsLocalization.isLocalization_atPrime_localization_atPrime (.powers f) q
    change IsLocalization.AtPrime (Localization.AtPrime q) (q.under S) at h
    simpa only [hq] using h
  have := (Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
    (MvPolynomial (Fin n) k) (Localization.Away f) q (Localization.AtPrime q)).2
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime q) L).toRingEquiv

lemma normal_of_smooth {k : Type u} [Field k] [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [Smooth s] : IsNormalIntegral X := by
  intro x
  obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
  have hU : IsAffineOpen U := hU
  let g := (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U le_top
  let A : Algebra k Γ(X, U) := g.hom.toAlgebra
  have : Algebra.Smooth k Γ(X, U) := by
    change g.hom.Smooth
    rw [CommRingCat.hom_comp, RingHom.Smooth.respectsIso.cancel_left_isIso]
    exact s.smooth_appLE (isAffineOpen_top _) hU le_top
  let y : U := ⟨x, hx⟩
  let A' := (X.presheaf.germ U y y.2).hom.toAlgebra
  have := hU.isLocalization_stalk y
  exact normal_localization_of_smooth k Γ(X, U) (hU.primeIdealOf y).asIdeal (X.presheaf.stalk y)

end DegreeZero

section DimensionShift

variable {A B : Type*} [Category* A] [Category* B]
  [Abelian A] [Abelian B] [EnoughInjectives A]

def vanishes (F : A ⥤ B) [F.Additive] (M : A) : Prop :=
  ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj M)

lemma vanishes_injective (F : A ⥤ B) [F.Additive] (M : A) [Injective M] :
    vanishes F M := fun n => F.isZero_rightDerived_obj_injective_succ n M

lemma shift_criterion (F : A ⥤ B) [F.Additive] {S : ShortComplex A}
    (hS : S.ShortExact) (hI : vanishes F S.X₂) (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj S.X₁) ↔ Epi ((F.rightDerived n).map S.g) := by
  let H := Functor.RightDerived.HorseshoeData.ofEndpoints S hS
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  have h := H.longSequence_exact F n (n + 1) rfl
  let δ := H.delta F n (n + 1) rfl
  have hδ : Epi δ := (h.exact 2).epi_f ((hI n).eq_zero_of_tgt _)
  have hiff : Epi ((F.rightDerived n).map S.g) ↔ δ = 0 := (h.exact 1).epi_f_iff
  rw [hiff]
  exact ⟨fun hzero => hzero.eq_zero_of_tgt _, IsZero.of_epi_eq_zero δ⟩

lemma shift_first (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    {S : ShortComplex A} (hS : S.ShortExact) (hI : vanishes F S.X₂) :
    IsZero ((F.rightDerived 1).obj S.X₁) ↔ Epi (F.map S.g) := by
  rw [shift_criterion F hS hI 0]
  let e := F.rightDerivedZeroIsoSelf
  constructor
  · intro h
    have eq : F.map S.g = e.inv.app S.X₂ ≫ (F.rightDerived 0).map S.g ≫ e.hom.app S.X₃ :=
      by simp [e]
    rw [eq]
    infer_instance
  · intro h
    have eq : (F.rightDerived 0).map S.g = e.hom.app S.X₂ ≫ F.map S.g ≫ e.inv.app S.X₃ :=
      by simp [e]
    rw [eq]
    infer_instance

lemma shift_succ (F : A ⥤ B) [F.Additive] {S : ShortComplex A}
    (hS : S.ShortExact) (hI : vanishes F S.X₂) (n : ℕ) :
    IsZero ((F.rightDerived (n + 2)).obj S.X₁) ↔
      IsZero ((F.rightDerived (n + 1)).obj S.X₃) := by
  rw [shift_criterion F hS hI (n + 1)]
  exact ⟨fun _ => IsZero.of_epi_eq_zero ((F.rightDerived (n + 1)).map S.g)
    ((hI n).eq_zero_of_src _), fun hz => hz.epi _⟩

lemma vanishes_congr (F : A ⥤ B) [F.Additive] {M N : A} (e : M ≅ N) :
    vanishes F M ↔ vanishes F N := by
  exact ⟨fun h n => (h n).of_iso ((F.rightDerived (n + 1)).mapIso e.symm),
    fun h n => (h n).of_iso ((F.rightDerived (n + 1)).mapIso e)⟩
end DimensionShift

open MathlibExt.AlgebraicGeometry.FlasqueModules
open MathlibExt.AlgebraicGeometry.RationalResolutionIndependence.Domains

section Additive

local instance additive_push {X Y : TopCat.{u}} (f : Y ⟶ X) :
    (TopCat.Sheaf.pushforward Ab.{u} f).Additive where
  map_add := rfl

def injRow {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] (M : A) :
    ShortComplex A := ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M))
  (cokernel.condition _)

lemma injRow_exact {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] (M : A) :
    (injRow M).ShortExact := by
  unfold injRow
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

lemma vanishes_flasque {Y X : TopCat.{u}} (f : Y ⟶ X) (M : TopCat.Sheaf Ab.{u} Y)
    (h : TopCat.Sheaf.IsFlasque M) : vanishes (TopCat.Sheaf.pushforward Ab.{u} f) M := by
  let F := TopCat.Sheaf.pushforward Ab.{u} f
  intro n
  induction n generalizing M with
  | zero =>
    have : TopCat.Sheaf.IsFlasque (injRow M).X₁ := h
    apply (shift_first F (injRow_exact M) (vanishes_injective F (Injective.under M))).mpr
    apply (epi_iff _).mpr
    intro U t x hx
    have he := TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := (Opens.map f).obj U) (injRow_exact M)
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective _).mp he t
    refine ⟨U, le_rfl, hx, y, ?_⟩
    rw [show homOfLE (le_refl U) = 𝟙 U from rfl, op_id, CategoryTheory.Functor.map_id]
    exact hy
  | succ n ih =>
    have : TopCat.Sheaf.IsFlasque (injRow M).X₁ := h
    have : TopCat.Sheaf.IsFlasque (injRow M).X₂ :=
      MathlibExt.Topology.Sheaves.injective_isFlasque (Injective.under M)
    exact (shift_succ F (injRow_exact M) (vanishes_injective F (Injective.under M)) n).mpr
      (ih _ (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (injRow_exact M)))

variable {Y X : Scheme.{u}}

lemma push_epi_iff (f : Y ⟶ X) {M N : Y.Modules} (g : M ⟶ N) :
    Epi ((Scheme.Modules.pushforward f).map g) ↔
      Epi ((TopCat.Sheaf.pushforward Ab.{u} f.base).map ((toAb Y).map g)) := by
  rw [Scheme.Modules.Hom.epi_iff_locallySurjective, epi_iff]
  rfl

lemma forget_coefficients (f : Y ⟶ X) (M : Y.Modules) :
    vanishes (Scheme.Modules.pushforward f) M ↔
      vanishes (TopCat.Sheaf.pushforward Ab.{u} f.base) ((toAb Y).obj M) := by
  let F := Scheme.Modules.pushforward f
  let G := TopCat.Sheaf.pushforward Ab.{u} f.base
  have hI (N : Y.Modules) : vanishes G ((toAb Y).obj (injRow N).X₂) :=
    vanishes_flasque _ _ ((flq_iff _).mp (flq_of_injective (Injective.under N)))
  apply forall_congr'
  intro n
  induction n generalizing M with
  | zero =>
    exact (shift_first F (injRow_exact M) (vanishes_injective F (Injective.under M))).trans
      ((push_epi_iff f (injRow M).g).trans
        (shift_first G (shortExact_toAb (injRow_exact M)) (hI M)).symm)
  | succ n ih =>
    exact (shift_succ F (injRow_exact M) (vanishes_injective F (Injective.under M)) n).trans
      ((ih _).trans (shift_succ G (shortExact_toAb (injRow_exact M)) (hI M) n).symm)

variable {K k : Type u} [Field K] [Field k] [CharZero k] [CharZero K]
  {i : k →+* K} [IsIntegral Y] [Y.IsSeparated]

lemma shifted_row (m : Model i Y) (f : Y ⟶ X) (n j : ℕ) :
    IsZero (((TopCat.Sheaf.pushforward Ab.{u} f.base).rightDerived (n + 1)).obj
      (m.row ((Model.start i).obj j)).X₁) ↔
    Epi ((TopCat.Sheaf.pushforward Ab.{u} f.base).map
      (m.toCycles ((Model.start i).obj (j + n)))) := by
  let F := TopCat.Sheaf.pushforward Ab.{u} f.base
  induction n generalizing j with
  | zero => exact shift_first F (m.row_shortExact j) (vanishes_flasque _ _ (m.cochain_flasque _))
  | succ n ih =>
    rw [show j + (n + 1) = j + 1 + n by omega]
    exact (shift_succ F (m.row_shortExact j) (vanishes_flasque _ _ (m.cochain_flasque _)) n).trans
      (ih (j + 1))

lemma valuation_test (m : Model i Y) (f : Y ⟶ X) [IsProper f] :
    vanishes (Scheme.Modules.pushforward f) (structureModule Y) ↔
      ∀ n, CanLift (X := X) ((Model.start i).obj n)
        (centres (Set.range i) (genericMap m.e ≫ f)) := by
  have := m.toKernel_iso (normal_of_smooth m.s)
  rw [forget_coefficients, vanishes_congr _ (asIso m.toKernel)]
  apply forall_congr'
  intro n
  have h := shifted_row m f n 0
  rw [zero_add] at h
  refine h.trans ((m.epi_push_iff _ _).trans ?_)
  have he : (fun U => m.overOpen (f ⁻¹ᵁ U)) = centres (Set.range i) (genericMap m.e ≫ f) :=
    funext fun U => centres_preimage f U
  rw [he]

end Additive

variable {W Y : Scheme.{u}}

lemma generic_iso [IsIntegral W] [IsIntegral Y] (w : W ⟶ Y) (hw : IsBirationalMorphism w) :
    ∃ e : Y.functionField ≅ W.functionField,
      Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y) = W.fromSpecStalk (genericPoint W) ≫ w := by
  obtain ⟨hη, hiso⟩ := generic_lift w hw
  change ∃ e : Y.presheaf.stalk (genericPoint Y) ≅ W.functionField,
      Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y) = W.fromSpecStalk (genericPoint W) ≫ w
  rw [← hη]
  exact ⟨asIso (w.stalkMap _), Scheme.SpecMap_stalkMap_fromSpecStalk w⟩

section Comparison

attribute [local instance] ResolutionModel.integral ResolutionModel.proper ResolutionModel.smooth

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

lemma rational_iff_vanishes [IsIntegral X.left] (hX : IsNormalIntegral X.left)
    (R : ResolutionModel X) : IsRationalResolution R ↔
      vanishes (Scheme.Modules.pushforward R.morphism.left) (structureModule R.source.left) := by
  refine ⟨fun h n => h.2 _ (Nat.succ_pos n), fun h =>
    ⟨structureUnit_iso R.morphism.left R.birational hX, ?_⟩⟩
  rintro (_ | n) hi
  · exact (Nat.lt_irrefl _ hi).elim
  · exact h n

lemma resolution_test [CharZero k] [IsIntegral X.left] [IsSeparated X.hom]
    (hX : IsNormalIntegral X.left) {K : Type u} [Field K] (i : k →+* K)
    (d : X.left.functionField ≅ CommRingCat.of K)
    (hi : Spec.map (CommRingCat.ofHom i) = genericMap d ≫ X.hom) (R : ResolutionModel X) :
    IsRationalResolution R ↔ ∀ n, CanLift (X := X.left) ((Model.start i).obj n)
      (centres (Set.range i) (genericMap d)) := by
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (R := k)
    (i.injective (by rwa [map_natCast, map_natCast]))⟩
  have : R.source.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (R.morphism.left ≫ X.hom)]
    infer_instance
  obtain ⟨e, he⟩ := generic_iso R.morphism.left R.birational
  have hη : genericMap (e.symm ≪≫ d) ≫ R.morphism.left = genericMap d := by
    unfold genericMap
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he, ← Spec.map_comp_assoc,
      Iso.hom_inv_id_assoc]
  let m : Model i R.source.left := {
    e := e.symm ≪≫ d
    s := R.source.hom
    over := by rw [← R.morphism.w, ← Category.assoc, hη, hi] }
  have hη' : genericMap m.e ≫ R.morphism.left = genericMap d := hη
  rw [rational_iff_vanishes hX, valuation_test m R.morphism.left, hη']

/- Both models satisfy the same lifting criterion. The comparison does not require
algebraic closedness of the field, or finite type or quasi-compactness of the base scheme. -/
lemma rational_iff [CharZero k] [IsIntegral X.left] [IsSeparated X.hom]
    (hX : IsNormalIntegral X.left) (R T : ResolutionModel X) :
    IsRationalResolution R ↔ IsRationalResolution T := by
  let d : X.left.functionField ≅ CommRingCat.of X.left.functionField := Iso.refl _
  obtain ⟨i, hi⟩ := Spec.map_surjective (genericMap d ≫ X.hom)
  exact (resolution_test hX i.hom d hi R).trans (resolution_test hX i.hom d hi T).symm

/-- Rationality does not depend on the resolution: let $k$ be an algebraically closed field of
characteristic zero and $X$ a normal integral $k$-scheme that is separated, locally of finite type
and quasi-compact. If one resolution $f : Y \to X$ (a proper, locally projective, birational
morphism from a smooth integral $k$-scheme that is an isomorphism over every open subset of $X$
smooth over $k$) is rational, that is, $\mathcal{O}_X \to f_* \mathcal{O}_Y$ is an isomorphism and
$R^i f_* \mathcal{O}_Y = 0$ for $i > 0$, then every resolution of $X$ is rational. -/
public theorem resolution_independence (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (.of k))) [IsIntegral X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (hX : IsNormalIntegral X.left)
    (R T : ResolutionModel X) (hR : IsRationalResolution R) :
    IsRationalResolution T := by
  exact (rational_iff hX R T).mp hR

end Comparison

end WantedExt.AlgebraicGeometry.RationalResolutionWanted
