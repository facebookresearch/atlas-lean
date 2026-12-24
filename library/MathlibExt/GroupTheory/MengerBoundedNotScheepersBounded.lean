/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Menger-bounded groups need not be Scheepers-bounded under CH

We use the two-generator idea of Machura, Shelah and Tsaban. The preservation argument here
uses Baire category: in the space of choices of a linear equation at each coordinate, each
requirement on a single linear combination is open dense. This gives the bound `n` on infinitely
many prefixes of length `n`. A pair of generators, on the other hand, can escape any prescribed
sequence of bounds at every coordinate.

## References

* [B. Tsaban, *Selection principles and special sets of reals*
  (Problem 10.2(1), Update 15)][tsaban2011selection].
* [M. Machura, S. Shelah and B. Tsaban, *Squares of Menger-bounded groups*
  (Definition 1, Theorems 7 and 8)][machura2010squares].
-/

namespace MathlibExt.GroupTheory.MengerBoundedNotScheepersBoundedAMR133Problem0039Wanted

@[expose] public section

/-!
Source: B. Tsaban, Selection principles and special sets of reals, in Open Problems in Topology II
(E. Pearl, ed.), Elsevier 2007, 91-108; revised version arXiv:math/0609601, Problem 10.2, part (1)
(M. Machura and B. Tsaban). UnsolvedMath record UM-00800613 (`AMR-133-0039`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`S_fin(O_nbd, O)` is Menger-boundedness and `S₁(Ω_nbd, Ω)` Scheepers-boundedness, stated as in
Machura, Shelah and Tsaban, Definition 1 (Okunev, Kočinac): for every sequence of neighbourhoods
`Uₙ` of the unit there are finite `Fₙ ⊆ G` with `G = ⋃ₙ Fₙ Uₙ`, respectively with every finite
subset of `G` inside some `Fₙ Uₙ`. The source's `Ω_nbd` excludes neighbourhoods `U` with `F U = G`
for a finite `F`; such a `Uₙ` makes `Fₙ Uₙ = G` available in the Kočinac form, so the two forms
agree. CH is `𝔠 = ℵ₁`. Groups are types in `Type` with group, topology and topological-group
structure bound by the existential. `IsMengerBounded` has the same body as `IsMengerBounded` in the
OpenConjectures entry `AMR133Problem38` (WantedExt cannot import OpenConjectures).
-/

open scoped Pointwise Topology

/-- `G` is Menger-bounded (Okunev's `o`-boundedness, `S_fin(O_nbd, O)`): for every sequence of
neighbourhoods `Uₙ` of `1` there are finite sets `Fₙ ⊆ G` with `G = ⋃ₙ Fₙ Uₙ`. -/
def IsMengerBounded (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) →
    ∃ F : ℕ → Finset G, ⋃ n, (F n : Set G) * U n = Set.univ

/-- `G` is Scheepers-bounded (Kočinac, `S₁(Ω_nbd, Ω)`): for every sequence of neighbourhoods `Uₙ`
of `1` there are finite sets `Fₙ ⊆ G` such that every finite subset of `G` lies in some `Fₙ Uₙ`. -/
def IsScheepersBounded (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) →
    ∃ F : ℕ → Finset G, ∀ E : Finset G, ∃ n, (E : Set G) ⊆ (F n : Set G) * U n

/-- Tsaban, Problem 10.2(1) (Machura and Tsaban): the Continuum Hypothesis implies that some
separable metrizable group is Menger-bounded but not Scheepers-bounded. -/
def chMengerBoundedNotScheepersBounded : Prop :=
  (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1 →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      TopologicalSpace.SeparableSpace G ∧ TopologicalSpace.MetrizableSpace G ∧
        IsMengerBounded G ∧ ¬ IsScheepersBounded G

end

open Set Filter Topology PiNat
open scoped Pointwise

-- The invariant on individual elements, and the obstruction witnessed by a pair.
private def SmallPrefixes (g : ℕ → ℤ) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, ∀ i < n, (g i).natAbs ≤ n

private def Escapes (H : AddSubgroup (ℕ → ℤ)) (d : ℕ → ℕ) : Prop :=
  ∃ x ∈ H, ∃ y ∈ H, ∀ i, d i < (x i).natAbs ∨ d i < (y i).natAbs

private lemma large_solution (d : ℕ) (p : ℤ × ℤ) :
    ∃ q : ℤ × ℤ, p.1 * q.1 + p.2 * q.2 = 0 ∧ (d < q.1.natAbs ∨ d < q.2.natAbs) := by
  by_cases h : p.2 = 0
  · exact ⟨(0, (d : ℤ) + 1), by simp [h], Or.inr (by dsimp; omega)⟩
  refine ⟨(p.2 * (d + 1), -(p.1 * (d + 1))), ?_, Or.inl ?_⟩
  · dsimp
    rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_comm p.1, add_neg_cancel]
  · dsimp
    rw [Int.natAbs_mul]
    have hp : 1 ≤ p.2.natAbs := Int.natAbs_pos.mpr h
    exact lt_of_lt_of_le (by omega : d < ((d : ℤ) + 1).natAbs)
      (Nat.le_mul_of_pos_left _ hp)

-- A choice of coefficients at coordinate i designates the combination that vanishes there.
-- For a given requirement, keep any prescribed prefix of choices and use its coefficients
-- everywhere else. The old element then supplies good lengths beyond any finite prefix bound.
private lemma choose_pair (H : AddSubgroup (ℕ → ℤ)) [Countable H]
    (hH : ∀ g ∈ H, SmallPrefixes g) (d : ℕ → ℕ) :
    ∃ x y : ℕ → ℤ, (∀ i, d i < (x i).natAbs ∨ d i < (y i).natAbs) ∧
      ∀ g ∈ H, ∀ a b : ℤ, SmallPrefixes (g + (a • x + b • y)) := by
  choose sol hsol hlarge using fun i => large_solution (d i)
  let value (g : H) (p : ℤ × ℤ) (i : ℕ) (q : ℤ × ℤ) :=
    (g.val i + (p.1 * (sol i q).1 + p.2 * (sol i q).2)).natAbs
  -- The triple consists of the old element, the coefficients of the new pair, and a
  -- lower bound on the length of the next good prefix.
  let U (r : H × (ℤ × ℤ) × ℕ) : Set (ℕ → ℤ × ℤ) :=
    {w | ∃ n ≥ r.2.2, ∀ i < n, value r.1 r.2.1 i (w i) ≤ n}
  have hopen (r) : IsOpen (U r) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro w ⟨n, hn, hw⟩
    refine mem_of_superset ((isOpen_cylinder (fun _ => ℤ × ℤ) w n).mem_nhds
      (self_mem_cylinder w n)) fun v hv => ⟨n, hn, fun i hi => ?_⟩
    rw [mem_cylinder_iff.mp hv i hi]
    exact hw i hi
  have hdense (r) : Dense (U r) := by
    apply (isTopologicalBasis_cylinders (fun _ => ℤ × ℤ)).dense_iff.mpr
    rintro _ ⟨w, k, rfl⟩ -
    let f (i : ℕ) := value r.1 r.2.1 i (w i)
    obtain ⟨n, hn, hg⟩ := hH r.1 r.1.property (max r.2.2 ((Finset.range k).sup f))
    obtain ⟨hm, hb⟩ := max_le_iff.mp hn
    refine ⟨fun i => if i < k then w i else r.2.1, mem_cylinder_iff.mpr ?_,
      n, hm, fun i hi => ?_⟩
    · exact fun i hi => ite_eq_left hi
    · dsimp only
      split
      next hk => exact (Finset.le_sup (f := f) (Finset.mem_range.mpr hk)).trans hb
      next => simpa only [value, hsol, add_zero] using hg i hi
  obtain ⟨w, hw⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨fun i => (sol i (w i)).1, fun i => (sol i (w i)).2, fun i => hlarge i (w i), ?_⟩
  intro g hg a b m
  obtain ⟨n, hn, hv⟩ := mem_iInter.mp hw (⟨g, hg⟩, (a, b), m)
  refine ⟨n, hn, fun i hi => ?_⟩
  simpa only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul (α := ℤ), Int.cast_id, value]
    using hv i hi

private def Admissible (H : AddSubgroup (ℕ → ℤ)) : Prop :=
  Countable H ∧ ∀ g ∈ H, SmallPrefixes g

private lemma extend (H : AddSubgroup (ℕ → ℤ)) (d : ℕ → ℕ) (h : Admissible H) :
    ∃ K : AddSubgroup (ℕ → ℤ), Admissible K ∧ H ≤ K ∧ Escapes K d := by
  have hcount : Countable H := h.1
  obtain ⟨x, y, hlarge, hsmall⟩ := choose_pair H h.2 d
  let K := H ⊔ (AddSubgroup.zmultiples x ⊔ AddSubgroup.zmultiples y)
  let f (r : H × ℤ × ℤ) := r.1.val + (r.2.1 • x + r.2.2 • y)
  have hK : (K : Set (ℕ → ℤ)) ⊆ range f := by
    intro g hg
    obtain ⟨z, hz, t, ht, rfl⟩ := AddSubgroup.mem_sup.mp hg
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp ht
    obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    exact ⟨(⟨z, hz⟩, a, b), rfl⟩
  refine ⟨K, ⟨(countable_range f).mono hK, ?_⟩, le_sup_left, x, ?_, y, ?_, hlarge⟩
  · intro g hg
    obtain ⟨⟨z, a, b⟩, rfl⟩ := hK hg
    exact hsmall z z.property a b
  · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples x))
  · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y))

private lemma admissible_iSup {I : Type} [LinearOrder I] [Countable I]
    {S : I → AddSubgroup (ℕ → ℤ)} (hm : Monotone S) (hv : ∀ i, Admissible (S i)) :
    Admissible (⨆ i, S i) := by
  rcases isEmpty_or_nonempty I with h | h
  · rw [iSup_of_empty]
    refine ⟨inferInstance, fun g hg m => ⟨m, le_rfl, ?_⟩⟩
    simp [AddSubgroup.mem_bot.mp hg]
  · constructor
    · change (↑(⨆ i, S i) : Set (ℕ → ℤ)).Countable
      rw [AddSubgroup.coe_iSup_of_directed hm.directed_le]
      exact countable_iUnion fun i => (hv i).1
    · intro g hg
      obtain ⟨i, hi⟩ := (AddSubgroup.mem_iSup_of_directed hm.directed_le).mp hg
      exact (hv i).2 g hi

open Cardinal in
private lemma exists_subgroup (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ H : AddSubgroup (ℕ → ℤ), (∀ g ∈ H, SmallPrefixes g) ∧ ∀ d, Escapes H d := by
  classical
  -- Enumerate the bounds in order type ω₁, so each stage has countably many predecessors.
  let D := (ℵ₁ : Cardinal.{0}).ord.ToType
  obtain ⟨b⟩ : Nonempty (D ≃ (ℕ → ℕ)) := by
    apply Cardinal.eq.mp
    rw [← power_def, mk_nat, aleph0_power_aleph0, ch]
    exact mk_ord_toType _
  have hne : Nonempty D := ⟨b.symm 0⟩
  have hcount (d : D) : Countable (Iio d) := by
    apply mk_le_aleph0_iff.mp
    apply lt_aleph_one_iff.mp
    simpa [D] using mk_Iio_lt d (by simp [D])
  -- Each stage adjoins a pair to the union of all earlier stages.
  choose! step hstep using extend
  let F (d : D) (f : ∀ e : D, e < d → AddSubgroup (ℕ → ℤ)) :=
    step (⨆ e : Iio d, f e e.property) (b d)
  let S : D → AddSubgroup (ℕ → ℤ) := wellFounded_lt.fix F
  have spec (d : D) : Admissible (S d) ∧ (∀ e < d, S e ≤ S d) ∧ Escapes (S d) (b d) := by
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      let T (e : Iio d) := S e
      have hm : Monotone T := by
        intro i j hij
        rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (ih j j.property).2.1 i hlt
      have hv := admissible_iSup hm (fun e => (ih e e.property).1)
      have heq : S d = step (⨆ e, T e) (b d) := wellFounded_lt.fix_eq F d
      rw [heq]
      obtain ⟨h, hl, he⟩ := hstep _ (b d) hv
      exact ⟨h, fun e he => (le_iSup T ⟨e, he⟩).trans hl, he⟩
  have hm : Monotone S := monotone_iff_forall_lt.mpr fun _ j hij => (spec j).2.1 _ hij
  refine ⟨⨆ d, S d, ?_, ?_⟩
  · intro g hg
    obtain ⟨d, hd⟩ := (AddSubgroup.mem_iSup_of_directed hm.directed_le).mp hg
    exact (spec d).1.2 g hd
  · intro f
    obtain ⟨d, rfl⟩ := b.surjective f
    obtain ⟨x, hx, y, hy, hxy⟩ := (spec d).2.2
    exact ⟨x, le_iSup S d hx, y, le_iSup S d hy, hxy⟩

-- Restrict a neighbourhood to a cylinder. One representative of each bounded prefix
-- suffices to cover all elements with that prefix.
private lemma finite_cover (H : AddSubgroup (ℕ → ℤ)) (U : Set (Multiplicative H))
    (hU : U ∈ 𝓝 1) :
    ∃ k : ℕ, ∀ b : ℕ, ∃ F : Finset (Multiplicative H), ∀ g : Multiplicative H,
      (∀ i < k, (g.toAdd.val i).natAbs ≤ b) → g ∈ (F : Set (Multiplicative H)) * U := by
  classical
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype (H : Set (ℕ → ℤ)) (0 : H) U).mp hU
  obtain ⟨_, ⟨z, k, rfl⟩, hz, hsub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℤ)).mem_nhds_iff.mp hV
  refine ⟨k, fun b => ?_⟩
  let p (g : Multiplicative H) : Fin k → ℤ := fun i => g.toAdd.val i
  have hf : {v : Fin k → ℤ | ∀ i, v i ∈ Icc (-(b : ℤ)) (b : ℤ)}.Finite :=
    Set.Finite.pi' fun _ => finite_Icc _ _
  refine ⟨hf.toFinset.image (Function.invFun p), fun g hg => ?_⟩
  let a := Function.invFun p (p g)
  have ha : p a = p g := Function.invFun_eq ⟨g, rfl⟩
  refine Set.mem_mul.mpr ⟨a, Finset.mem_image.mpr ⟨p g, hf.mem_toFinset.mpr ?_, rfl⟩,
    a⁻¹ * g, hVU (hsub ?_), mul_inv_cancel_left a g⟩
  · intro i
    change g.toAdd.val i ∈ Icc (-(b : ℤ)) (b : ℤ)
    rw [mem_Icc]
    have := hg i i.isLt
    omega
  · refine mem_cylinder_iff.mpr fun i hi => ?_
    rw [← mem_cylinder_iff.mp hz i hi]
    change -a.toAdd.val i + g.toAdd.val i = 0
    rw [show a.toAdd.val i = g.toAdd.val i from congrFun ha ⟨i, hi⟩, neg_add_cancel]

private lemma menger (H : AddSubgroup (ℕ → ℤ)) (hH : ∀ g ∈ H, SmallPrefixes g) :
    IsMengerBounded (Multiplicative H) := by
  intro U hU
  choose k hk using fun n => finite_cover H (U n) (hU n)
  -- A good length m between l n and l (n+1) bounds the first k n entries by l (n+1).
  -- It suffices that l tends to infinity; it need not be monotone.
  let l (n : ℕ) := k n + n
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (k n)) tendsto_id
  choose F hF using fun n => hk n (l (n + 1))
  refine ⟨F, eq_univ_of_forall fun g => ?_⟩
  obtain ⟨m, hm, hg⟩ := hH _ g.toAdd.property (l 0)
  obtain ⟨n, -, hn, hn'⟩ := hl.exists_le_lt_succ hm
  refine mem_iUnion.mpr ⟨n, hF n g fun i hi => ?_⟩
  exact (hg i (hi.trans_le ((Nat.le_add_right _ _).trans hn))).trans hn'.le

private lemma not_scheepers (H : AddSubgroup (ℕ → ℤ)) (hH : ∀ d, Escapes H d) :
    ¬ IsScheepersBounded (Multiplicative H) := by
  classical
  let U (n : ℕ) : Set (Multiplicative H) := {g | g.toAdd.val n = 0}
  have hu (n : ℕ) : U n ∈ 𝓝 1 := by
    have ho : IsOpen (U n) :=
      (isOpen_discrete ({0} : Set ℤ)).preimage
        ((continuous_apply n).comp (continuous_subtype_val (p := fun x => x ∈ H)))
    exact ho.mem_nhds rfl
  intro hs
  obtain ⟨F, hF⟩ := hs U hu
  let d (n : ℕ) := (F n).sup fun g => (g.toAdd.val n).natAbs
  obtain ⟨x, hx, y, hy, hxy⟩ := hH d
  let a := Multiplicative.ofAdd (⟨x, hx⟩ : H)
  let b := Multiplicative.ofAdd (⟨y, hy⟩ : H)
  obtain ⟨n, hn⟩ := hF {a, b}
  have bound (g : Multiplicative H) (hg : g ∈ ({a, b} : Finset (Multiplicative H))) :
      (g.toAdd.val n).natAbs ≤ d n := by
    obtain ⟨f, hf, u, hu, rfl⟩ := Set.mem_mul.mp (hn hg)
    change (f.toAdd.val n + u.toAdd.val n).natAbs ≤ d n
    rw [show u.toAdd.val n = 0 from hu, add_zero]
    exact Finset.le_sup (f := fun g => (g.toAdd.val n).natAbs) hf
  exact (hxy n).elim (not_lt_of_ge (bound a (by simp))) (not_lt_of_ge (bound b (by simp)))

/--
**Under CH, Menger-bounded groups need not be Scheepers-bounded.**
If the Continuum Hypothesis $\mathfrak{c} = \aleph_1$ holds, there exists a separable metrizable
topological group $G$ that is Menger-bounded but not Scheepers-bounded.

Menger-boundedness means that for every sequence $(U_n)_{n \in \mathbb{N}}$ of neighbourhoods of
the identity there are finite $F_n \subseteq G$ with $G = \bigcup_n F_n U_n$. Scheepers-boundedness
means that for every such sequence one can choose finite $F_n \subseteq G$ so that each finite
subset of $G$ lies in some $F_n U_n$. Here $F_n U_n = \{fu : f \in F_n,\ u \in U_n\}$.

Source:
- [B. Tsaban, *Selection principles and special sets of reals*, arXiv:math/0609601v5 (2011)
  (Problem 10.2(1) and Update 15, p. 16)][tsaban2011selection].
- [M. Machura, S. Shelah and B. Tsaban, *Squares of Menger-bounded groups*,
  arXiv:math/0611353v4 (2010) (Definition 1 and Theorems 4 and 8)][machura2010squares].
-/
public theorem chMengerBoundedNotScheepersBounded_holds : chMengerBoundedNotScheepersBounded := by
  intro ch
  obtain ⟨H, hsmall, hlarge⟩ := exists_subgroup ch
  exact ⟨Multiplicative H, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (TopologicalSpace.SeparableSpace (H : Set (ℕ → ℤ))),
    inferInstanceAs (TopologicalSpace.MetrizableSpace (H : Set (ℕ → ℤ))),
    menger H hsmall, not_scheepers H hlarge⟩

end MathlibExt.GroupTheory.MengerBoundedNotScheepersBoundedAMR133Problem0039Wanted
