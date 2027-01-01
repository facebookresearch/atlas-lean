/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.CoreEnumeration
public import Domains.Biology.Phylogenetics.FewReticulation.Series
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Weighted enumeration of core decorations

An ordinary binary fork contributes one half in a plane presentation. For a prescribed reduced
core, each chain contributes an inverse square root and each free subtree contributes the actual
binary-tree series.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalDecorSeries
open NormalPruning NormalCoreCensus NormalSeries NormalKernel PowerSeries

/-- Number of all vertices of a free, plane binary tree. -/
def plainSize : Plain Unit → ℕ
  | .leaf _ => 1
  | .fork _ l r => 1 + (plainSize l + plainSize r)

/-- Each unordered bifurcation accounts for a factor of one half in a plane presentation. -/
noncomputable def plainWeight : Plain Unit → ℝ
  | .leaf _ => 1
  | .fork _ l r => 1/2 * (plainWeight l * plainWeight r)

/-- All free binary trees up to a height bound. -/
noncomputable def bounded : ℕ → Finset (Plain Unit)
  | 0 => {Plain.leaf ()}
  | d+1 => by classical exact insert (.leaf ()) <| (bounded d ×ˢ bounded d).image (fun p =>
    .fork () p.1 p.2)

/-- A size bound is also a height bound for a free tree. -/
theorem bounded_mem (d : ℕ) (t : Plain Unit) (h : plainSize t ≤ d) : t ∈ bounded d := by
  classical
  induction d generalizing t with
  | zero => cases t <;> simp [plainSize] at h
  | succ d ih =>
    cases t with
    | leaf v => cases v; simp [bounded]
    | fork v l r =>
      cases v
      change 1 + (plainSize l + plainSize r) ≤ d+1 at h
      rw [bounded]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(l,r),Finset.mem_product.mpr
        ⟨ih l (by omega), ih r (by omega)⟩,rfl⟩)

/-- The graded class of plain tree decorations. -/
noncomputable def plain : Class (Plain Unit) := by
  classical
  refine ⟨plainSize,plainWeight,fun n => (bounded n).filter fun t => plainSize t = n, ?_⟩
  intro n
  ext t
  change t ∈ (bounded n).filter (fun v => plainSize v = n) ↔ plainSize t = n
  rw [Finset.mem_filter,and_iff_right_of_imp]
  exact fun eq => bounded_mem _ _ eq.le

private theorem plain_quad : series plain = X + C (1/2 : ℝ) * X * (series plain)^2 := by
  let e : Plain Unit ≃ Unit ⊕ (Unit × (Plain Unit × Plain Unit)) :=
    { toFun := fun | .leaf u => .inl u | .fork u l r => .inr (u,l,r)
      invFun := fun | .inl u => .leaf u | .inr (u,l,r) => .fork u l r
      left_inv := by intro t; cases t <;> rfl
      right_inv := by rintro (u | ⟨u,l,r⟩) <;> rfl }
  have h := series_congr plain (sum (atoms Unit 1 1) (prod (atoms Unit 1 (1/2)) (prod plain
    plain))) e
    (by intro t; cases t <;> rfl) (by intro t; cases t <;> rfl)
  simpa only [series_sum,series_prod,series_atoms,Fintype.card_unit,Nat.cast_one,one_mul,
    monomial_eq_C_mul_X_pow,pow_one,map_one, sq] using h

private theorem rad_rep (a : ℝ) : radical a = expand 2 (by decide)
    (rescale (-2 : ℝ) (PowerSeries.binomialSeries ℝ a)) := by
  unfold radical
  congr 1
  ext n
  simp [smul_eq_mul,mul_comm]

private theorem rad_mul (a b : ℝ) : radical a * radical b = radical (a+b) := by
  simp only [rad_rep,PowerSeries.binomialSeries_add,map_mul]

private theorem rad_inv : radical (1/2) * radical (-(1/2)) = 1 := by
  rw [rad_mul,add_neg_cancel,rad_rep]
  simp

private theorem square_rad : radical (1/2)^2 = 1 - 2 * X^2 := by
  rw [sq,rad_mul,show (1:ℝ)/2+1/2 = (1:ℕ) by norm_num,rad_rep,PowerSeries.binomialSeries_nat]
  simp only [pow_one, map_add, map_one, rescale_X, map_neg, neg_mul, map_mul, expand_X, expand_C]
  rw [show C (2 : ℝ) = (2 : PowerSeries ℝ) from map_ofNat C 2]
  ring

private theorem plain_equation : 1 - X * series plain = radical (1/2) := by
  have half : (2 : PowerSeries ℝ) * C (1/2 : ℝ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have sqr : (1-X*series plain)^2 = radical (1/2)^2 := by
    rw [square_rad]
    linear_combination -2 * X * plain_quad - X^2 * (series plain)^2 * half
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with ok | bad
  · exact ok
  · have h := congrArg (constantCoeff (R := ℝ)) bad
    norm_num [radical] at h

/-- Multiplying the tree series by the vertex marking removes the removable singularity. -/
theorem X_mul_tree : X * series plain = 1 - radical (1/2) := by
  linear_combination -plain_equation

/-- A chain element carries one fork, a side choice, and a plain tree. -/
noncomputable def stepClass : Class (Step Unit) :=
  prod (atoms Unit 1 (1/2)) (prod (atoms Bool 0 1) plain)

/-- Every chain step has positive size. -/
theorem positive_step (a : Step Unit) : 0 < stepClass.size a := by
  change 0 < 1 + _; omega

/-- The size-graded class of all ordered chains, not a formal inverse by definition. -/
noncomputable def chains := lists stepClass positive_step

private theorem series_step : series stepClass = X * series plain := by
  simp only [stepClass,series_prod,series_atoms,Fintype.card_unit,Fintype.card_bool,Nat.cast_one,
    Nat.cast_ofNat,one_mul,mul_one,monomial_eq_C_mul_X_pow,pow_zero,pow_one]
  have half : C (1/2 : ℝ) * C (2 : ℝ) = (1 : PowerSeries ℝ) := by rw [←map_mul]; norm_num
  linear_combination X * series plain * half

/-- The chain series is exactly the inverse radical used in the analytic kernel. -/
theorem series_chains : series chains = radical (-(1/2)) := by
  have recu := series_lists stepClass positive_step
  change series chains = 1 + series stepClass * series chains at recu
  rw [series_step] at recu
  have one : radical (1/2) * series chains = 1 := by
    rw [← plain_equation]; linear_combination recu
  calc series chains = 1 * series chains := (one_mul _).symm
    _ = (radical (1/2) * radical (-(1/2))) * series chains := by rw [rad_inv]
    _ = (radical (1/2) * series chains) * radical (-(1/2)) := by ring
    _ = _ := by rw [one,one_mul]

/-- The labelled-vertex positions are filled by `Unit` here; weights account for the binary
child-order multiplicities. -/
noncomputable def bodyClass {M : Type*} : (c : Core M) → Class (Body Unit c)
  | .tip _ => prod (atoms Unit 1 1) plain
  | .mark _ c => prod (atoms Unit 1 1) (prod chains (bodyClass c))
  | .fork l r => prod (atoms Unit 1 (1/2))
      (prod (prod chains (bodyClass l)) (prod chains (bodyClass r)))

/-- All path and full-binary-tree decorations on one prescribed, ordered core. -/
noncomputable def decorClass {M : Type*} (c : Core M) : Class (Decor Unit c) :=
  prod chains (bodyClass c)

/-- Include the free binary tree used by a component with no marks. -/
def SlotDecor {M : Type*} : Option (Core M) → Type
  | none => Plain Unit
  | some c => Decor Unit c

/-- The graded class for an arbitrary slot. -/
noncomputable def slotClass {M : Type*} : (c : Option (Core M)) → Class (SlotDecor c)
  | none => plain
  | some c => decorClass c

private theorem atom_vertex (w : ℝ) : series (atoms Unit 1 w) = C w * X := by
  rw [series_atoms,monomial_eq_C_mul_X_pow]; simp

/-- Size-graded census of all actual decorations of an ordered component, including the fork
weights but not any factor for ordering the component's parent marks. -/
theorem series_slot {M : Type*} (c : Option (Core M)) : series (slotClass c) =
    (X * radical (-(1/2))) ^ ((componentNames c).length + componentBranches c) *
    series plain ^ (componentBranches c + 1) * C (1/2 : ℝ) ^ componentBranches c := by
  have main (t : Core M) : series (decorClass t) =
      (X * radical (-(1/2))) ^ ((names t).length + branches t) *
      series plain ^ (branches t + 1) * C (1/2 : ℝ) ^ branches t := by
    induction t with
    | tip i =>
      change series (prod chains (prod (atoms Unit 1 1) plain)) = _
      rw [series_prod,series_prod,series_chains,atom_vertex]
      simp [names, branches, mul_assoc, mul_comm, mul_left_comm]
    | mark i t ih =>
      calc series (decorClass (.mark i t)) = (X * radical (-(1/2))) * series (decorClass t) := by
             change series (prod chains (prod (atoms Unit 1 1) (decorClass t))) = _
             rw [series_prod,series_prod,series_chains,atom_vertex,map_one,one_mul]; ring
           _ = _ := by rw [ih]; simp only [names,List.length_cons,branches,pow_add,pow_one]; ring
    | fork l r hl hr =>
      calc series (decorClass (.fork l r)) = X * radical (-(1/2)) * C (1/2 : ℝ) *
                 (series (decorClass l) * series (decorClass r)) := by
             change series (prod chains (prod (atoms Unit 1 (1/2)) (prod (decorClass l)
               (decorClass r)))) = _
             rw [series_prod,series_prod,series_prod,series_chains,atom_vertex]; ring
           _ = _ := by rw [hl,hr]; simp only [names,List.length_append,branches,pow_add,
             pow_one]; ring
  cases c with
  | none =>
    change series plain = _
    simp [componentNames,componentBranches]
  | some t => exact main t

end NormalDecorSeries

namespace NormalFamilySeries
open NormalPruning NormalCoreCensus NormalForestCensus NormalSeries NormalKernel NormalDecorSeries
open PowerSeries

/-- The degree counts both anchor vertices and all vertices in actual decorated components. -/
noncomputable def ensemble {k : ℕ} (f : Forest k) : Class (∀ j, SlotDecor (f j)) :=
  shift k (slotProduct (fun j => slotClass (f j)))

/-- The total number of essential forks of an ordered core forest. -/
def forks {k : ℕ} (f : Forest k) := ∑ j, componentBranches (f j)

private theorem numMarks {k : ℕ} {f : Forest k} (ok : Admissible f) :
    ∑ j, (componentNames (f j)).length = 2*k := by
  classical
  let S (j : Slot k) := (componentNames (f j)).toFinset
  have nd (j) : (S j).card = (componentNames (f j)).length := List.toFinset_card_of_nodup (ok.1 j)
  have mem (m : Mark k) (j) : m ∈ S j ↔ (sig (f j)).occurs m := List.mem_toFinset.trans
    sig_occurs.symm
  have un : Finset.univ.biUnion S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro m
    obtain ⟨j,hj,-⟩ := ok.2.1 m
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,(mem ..).2 hj⟩
  have dj : (↑(Finset.univ : Finset (Slot k)) : Set (Slot k)).PairwiseDisjoint S := by
    intro j _ l _ ne
    exact Finset.disjoint_left.mpr fun m hj hl => ne ((ok.2.1 m).unique ((mem ..).1 hj) ((mem
      ..).1 hl))
  simp_rw [← nd]
  rw [← Finset.card_biUnion dj,un,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,mul_comm]

/-- Independently of the finite table, the actual size-graded decoration fibre of every valid
ordered core has exactly its claimed formal power series, divided by `2^b` for its `b` ordered
core forks. -/
theorem series_ensemble {k : ℕ} (hk : 0 < k) {f : Forest k} (ok : Admissible f) :
    series (ensemble f) = C (1/2 : ℝ) ^ forks f * core k (forks f) := by
  classical
  let b := forks f
  let L := radical (-(1/2))
  let H := C (1/2 : ℝ)
  let B := series plain
  have slots : series (slotProduct (fun j => slotClass (f j))) =
      (X*L)^(2*k+b) * B^(k+1+b) * H^b := by
    rw [(slotProduct_laws _).1]
    simp only [series_slot,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      Finset.sum_add_distrib,
      numMarks ok,Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
        nsmul_eq_mul,mul_one]
    change _ * _ ^ (b + (k+1)) * _ = _
    rw [Nat.add_comm b (k+1)]
    rfl
  rw [ensemble,series_shift,slots,core,← X_mul_tree]
  change X^k * ((X*L)^(2*k+b) * B^(k+1+b) * H^b) = H^b * (X^(2*k-1) * (X*B)^(k+1+b) * L^(2*k+b))
  have powers : (X (R := ℝ))^k * X^(2*k+b) = X^(2*k-1) * X^(k+1+b) := by
    rw [← pow_add,← pow_add,show k+(2*k+b) = 2*k-1+(k+1+b) by omega]
  simp only [mul_pow]
  linear_combination L^(2*k+b) * B^(k+1+b) * H^b * powers

end NormalFamilySeries

end Domains.Biology.Phylogenetics.FewReticulation
