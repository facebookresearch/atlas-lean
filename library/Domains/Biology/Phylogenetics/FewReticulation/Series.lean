/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Tactic

/-!
# Generating series for normal-network enumerators

Finite size fibres implement products and sequences by the Cauchy product. The binomial series
converges to the square-root factors throughout the real interval $2z^2<1$.

## References

* [M. Fuchs, B. Gittenberger and M. Mansouri, *Counting phylogenetic networks with few
reticulation vertices: exact enumeration and corrections* (Eq. (5), Theorem
2)][fuchs2021fewreticulations]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalKernel
open PowerSeries

/-- Actual convergence at `z` of the coefficient series. -/
def Sums (z : ℝ) (f : PowerSeries ℝ) (v : ℝ) : Prop :=
  HasSum (fun n => f.coeff n * z ^ n) v

private theorem sums_monomial (d : ℕ) (a z : ℝ) : Sums z (monomial d a) (a * z ^ d) := by
  unfold Sums
  have h := hasSum_single (f := fun n => ((monomial d a).coeff n) * z ^ n) d
    (fun n hn => by simp [coeff_monomial, hn])
  simpa [coeff_monomial] using h

private theorem sums_one (z : ℝ) : Sums z 1 1 := by
  simpa [PowerSeries.monomial_zero_eq_C] using sums_monomial 0 1 z

private theorem sums_X (z : ℝ) : Sums z X z := by
  have h : (monomial 1 (1 : ℝ)) = X := by
    ext n
    simp [coeff_X, coeff_monomial]
  simpa [h] using sums_monomial 1 1 z

private theorem Sums.sub {z a b : ℝ} {f g : PowerSeries ℝ} (hf : Sums z f a) (hg : Sums z g b) :
    Sums z (f - g) (a - b) := by
  simpa only [Sums, map_sub, sub_mul] using (HasSum.sub hf hg)

private theorem Sums.mul {z a b : ℝ} {f g : PowerSeries ℝ} (hf : Sums z f a) (hg : Sums z g b) :
    Sums z (f * g) (a * b) := by
  let F (n : ℕ) := f.coeff n * z ^ n
  let G (n : ℕ) := g.coeff n * z ^ n
  have hF : Summable F := HasSum.summable hf
  have hG : Summable G := HasSum.summable hg
  have h := summable_sum_mul_antidiagonal_of_summable_norm' hF.norm hF hG.norm hG
  have val := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF.norm hG.norm
  rw [HasSum.tsum_eq hf, HasSum.tsum_eq hg] at val
  refine (val.symm ▸ h.hasSum).congr_fun ?_
  intro n
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
  simp only [F, G]
  ring

private theorem Sums.pow {z a : ℝ} {f : PowerSeries ℝ} (h : Sums z f a) (d : ℕ) :
    Sums z (f ^ d) (a ^ d) := by
  induction d with
  | zero => simpa using sums_one z
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- Formal expansion of `(1-2z²)^a` in powers of `z`. -/
noncomputable def radical (a : ℝ) : PowerSeries ℝ :=
  expand 2 (by decide) (PowerSeries.mk fun n => Ring.choose a n * (-2) ^ n)

private theorem sums_radical (a z : ℝ) (hz : 2 * z ^ 2 < 1) :
    Sums z (radical a) ((1 - 2 * z ^ 2) ^ a) := by
  have ht : (-2 * z ^ 2) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq, abs_mul, abs_of_nonneg (sq_nonneg z)] using hz
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum ht
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at hs
  have inj : Function.Injective (fun n : ℕ => 2 * n) := by
    intro x y e
    change 2 * x = 2 * y at e
    omega
  unfold Sums
  apply (inj.hasSum_iff ?_).mp
  · rw [show 1 + -2 * z ^ 2 = 1 - 2 * z ^ 2 by ring] at hs
    apply hs.congr_fun
    intro n
    simp only [Function.comp_apply, radical, coeff_expand_mul, coeff_mk, mul_pow, pow_mul]
    ring
  · intro n hn
    have hd : ¬ 2 ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    simp [radical, coeff_expand_of_not_dvd _ _ _ hd]

/-- Contribution of one reduced forest with `k` reticulations and `b` branch vertices,
with named reticulations and ordered parents. -/
noncomputable def core (k b : ℕ) : PowerSeries ℝ :=
  X ^ (2 * k - 1) * (1 - radical (1 / 2)) ^ (k + 1 + b) * radical (-(1 / 2)) ^ (2 * k + b)

/-- Every such term actually converges, including at zero and for negative `z`. -/
theorem sums_core (k b : ℕ) (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    Sums z (core k b) (z ^ (2 * k - 1) * (1 - Real.sqrt (1 - 2 * z ^ 2)) ^ (k + 1 + b) *
      (Real.sqrt (1 - 2 * z ^ 2))⁻¹ ^ (2 * k + b)) := by
  have h := sums_radical (1 / 2) z hz
  rw [← Real.sqrt_eq_rpow] at h
  have hi := sums_radical (-(1 / 2)) z hz
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 - 2 * z ^ 2), ← Real.sqrt_eq_rpow] at hi
  exact (((sums_X z).pow _).mul (((sums_one z).sub h).pow _)).mul (hi.pow _)

private theorem Sums.add {z a b : ℝ} {f g : PowerSeries ℝ} (hf : Sums z f a) (hg : Sums z g b) :
    Sums z (f + g) (a + b) := by
  simpa only [Sums, map_add, add_mul] using (HasSum.add hf hg)

/-- Sum of contributions, with consecutive split counts starting at `b`. -/
noncomputable def total (k b : ℕ) : List ℕ → PowerSeries ℝ
  | [] => 0
  | m :: ms => C ((m : ℝ) / (k.factorial * 2 ^ k)) * core k b + total k (b + 1) ms

private noncomputable def value (z s : ℝ) (k b : ℕ) : List ℕ → ℝ
  | [] => 0
  | m :: ms => (m : ℝ) / (k.factorial * 2 ^ k) * (z ^ (2 * k - 1) *
      (1 - s) ^ (k + 1 + b) * s⁻¹ ^ (2 * k + b)) + value z s k (b + 1) ms

private theorem sums_total (z : ℝ) (hz : 2 * z ^ 2 < 1) (k b : ℕ) (weights : List ℕ) :
    Sums z (total k b weights) (value z (Real.sqrt (1 - 2 * z ^ 2)) k b weights) := by
  induction weights generalizing b with
  | nil => simp [total, value, Sums, hasSum_zero]
  | cons m ms ih =>
    have const (a : ℝ) : Sums z (C a) a := by
      simpa [monomial_zero_eq_C] using sums_monomial 0 a z
    exact ((const _).mul (sums_core k b z hz)).add (ih _)

private theorem half_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) / 2) = Real.sqrt x ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- The single-split kernel for one reticulation converges to the first closed form. -/
theorem one (z : ℝ) (hz : 2 * z ^ 2 < 1) : Sums z (total 1 1 [1])
    (z * ((2 - 3 * z ^ 2) - (2 - z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2)) := by
  have h := sums_total z hz 1 1 [1]
  have hr := half_exp (x := 1 - 2*z^2) (by linarith) 3
  norm_num only [Nat.cast_ofNat] at hr
  rw [hr]
  set s := Real.sqrt (1 - 2 * z ^ 2) with hs
  have hp : s ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hx : z ^ 2 = (1 - s ^ 2) / 2 := by linarith [Real.sq_sqrt (show 0 ≤ 1-2*z^2 by linarith)]
  convert h using 1
  norm_num [value, Nat.factorial]
  rw [hx]
  field_simp
  ring

/-- The three split counts in the two-reticulation kernel give the second closed form. -/
theorem two (z : ℝ) (hz : 2 * z ^ 2 < 1) : Sums z (total 2 1 [16, 42, 15])
    (z * ((11 * (z ^ 2) ^ 4 - 66 * (z ^ 2) ^ 3 + 50 * (z ^ 2) ^ 2 - 8 * z ^ 2) -
          (-28 * (z ^ 2) ^ 3 + 42 * (z ^ 2) ^ 2 - 8 * z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2)) := by
  have h := sums_total z hz 2 1 [16, 42, 15]
  have hr := half_exp (x := 1 - 2*z^2) (by linarith) 7
  norm_num only [Nat.cast_ofNat] at hr
  rw [hr]
  set s := Real.sqrt (1 - 2 * z ^ 2)
  have hp : s ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hx : z ^ 2 = (1 - s ^ 2) / 2 := by linarith [Real.sq_sqrt (show 0 ≤ 1-2*z^2 by linarith)]
  convert h using 1
  norm_num [value, Nat.factorial]
  rw [show z ^ 3 = z * z ^ 2 by ring, hx]
  field_simp
  ring

/-- The five split counts in the three-reticulation kernel give the third closed form. -/
theorem three (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    Sums z (total 3 1 [768, 5016, 8682, 5049, 945])
      (z * ((877 * (z ^ 2) ^ 6 - 3065 * (z ^ 2) ^ 5 + 2392 * (z ^ 2) ^ 4 - 628 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) -
          (110 * (z ^ 2) ^ 6 - 1455 * (z ^ 2) ^ 5 + 1860 * (z ^ 2) ^ 4 - 564 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2)) := by
  have h := sums_total z hz 3 1 [768, 5016, 8682, 5049, 945]
  have hr := half_exp (x := 1 - 2*z^2) (by linarith) 11
  norm_num only [Nat.cast_ofNat] at hr
  rw [hr]
  set s := Real.sqrt (1 - 2 * z ^ 2)
  have hp : s ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hx : z ^ 2 = (1 - s ^ 2) / 2 := by linarith [Real.sq_sqrt (show 0 ≤ 1-2*z^2 by linarith)]
  convert h using 1
  norm_num [value, Nat.factorial]
  rw [show z ^ 5 = z * (z ^ 2) ^ 2 by ring, hx]
  field_simp
  ring

end NormalKernel

namespace NormalSeries
open PowerSeries

/-- A size and a weight with finite exact-size fibres. -/
structure Class (A : Type*) where
  /-- Number of vertices used. -/
  size : A → ℕ
  /-- Weight after canonicalizing child orders. -/
  wt : A → ℝ
  /-- Enumerated fibre. -/
  atSize : ℕ → Finset A
  /-- Exactness of the fibre enumeration. -/
  fibre (n : ℕ) : (↑(atSize n) : Set A) = {a | size a = n}

variable {A B : Type*}

/-- Membership in the enumerator is exactly equality of degrees. -/
theorem Class.mem {C : Class A} {a : A} {n : ℕ} : a ∈ C.atSize n ↔ C.size a = n :=
   Set.ext_iff.mp (C.fibre n) a

/-- The coefficient of degree `n` sums weights over the size-`n` fibre. -/
noncomputable def series (C : Class A) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ a ∈ C.atSize n, C.wt a

/-- Reindexing the fibre by a size- and weight-preserving bijection does not change the series. -/
theorem series_congr (C : Class A) (D : Class B) (e : A ≃ B) (size : ∀ a, D.size (e a) = C.size a)
    (wt : ∀ a, D.wt (e a) = C.wt a) : series C = series D := by
  ext n
  simp only [series,coeff_mk]
  apply Finset.sum_equiv e
  · intro a; simp only [Class.mem, size]
  · intro a _; exact (wt a).symm

/-- A finite class of equally sized and equally weighted atoms. -/
noncomputable def atoms (A : Type*) [Fintype A] (d : ℕ) (w : ℝ) : Class A where
  size _ := d
  wt _ := w
  atSize n := if d=n then Finset.univ else ∅
  fibre := by intro n; ext a; by_cases h : d=n <;> simp [h]

/-- The series for a finite constant-size class is a monomial. -/
theorem series_atoms (A : Type*) [Fintype A] (d : ℕ) (w : ℝ) :
    series (atoms A d w) = monomial d (Fintype.card A * w) := by
  ext n
  by_cases h : d=n
  · subst n; simp [series,atoms]
  · simp [series,atoms,coeff_monomial,h,Ne.symm h]

/-- Product of two graded classes. -/
noncomputable def prod (C : Class A) (D : Class B) : Class (A × B) := by
  classical
  refine ⟨fun p => C.size p.1 + D.size p.2, fun p => C.wt p.1 * D.wt p.2,
    fun n => (Finset.antidiagonal n).biUnion (fun ij => C.atSize ij.1 ×ˢ D.atSize ij.2), ?_⟩
  intro n
  ext ⟨a,b⟩
  change (a,b) ∈ (Finset.antidiagonal n).biUnion (fun ij => C.atSize ij.1 ×ˢ D.atSize ij.2) ↔ _
  simp only [Finset.mem_biUnion,Prod.exists,Finset.mem_antidiagonal,Finset.mem_product,Class.mem]
  grind

/-- The product of classes implements the Cauchy product of the actual fibre sums. -/
theorem series_prod (C : Class A) (D : Class B) : series (prod C D) = series C * series D := by
  classical
  ext n
  simp only [series,coeff_mk,coeff_mul]
  change (∑ p ∈ (Finset.antidiagonal n).biUnion (fun ij => C.atSize ij.1 ×ˢ D.atSize ij.2),
    C.wt p.1 * D.wt p.2) = _
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro ij _
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum]
  · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h h'
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
    obtain ⟨hu',hv'⟩ := Finset.mem_product.mp h'
    exact ne (Prod.ext (((Class.mem (C := C)).mp hu).symm.trans ((Class.mem (C := C)).mp hu'))
      (((Class.mem (C := D)).mp hv).symm.trans ((Class.mem (C := D)).mp hv')))

/-- Disjoint union of alternatives. -/
noncomputable def sum (C : Class A) (D : Class B) : Class (A ⊕ B) where
  size := Sum.elim C.size D.size
  wt := Sum.elim C.wt D.wt
  atSize n := (C.atSize n).disjSum (D.atSize n)
  fibre := by intro n; ext a; cases a <;> simp [Class.mem]

/-- Disjoint alternatives add. -/
theorem series_sum (C : Class A) (D : Class B) : series (sum C D) = series C + series D := by
  ext n
  simp [series,sum,Finset.sum_disjSum]

/-- Enumerate sequences of a prescribed total size by removing their head. -/
noncomputable def listEnum (C : Class A) : ℕ → Finset (List A)
  | n => by
    classical
    exact (if n = 0 then {[]} else ∅) ∪ (Finset.range n).attach.biUnion (fun j =>
      ((C.atSize (n-j.val)) ×ˢ listEnum C j.val).image (fun p => p.1 :: p.2))
  decreasing_by exact Finset.mem_range.mp j.property

/-- The list enumerator includes exactly the sequences of the required total size. -/
theorem listEnum_mem {C : Class A} (positive : ∀ a, 0 < C.size a) {l : List A} {n : ℕ} :
    l ∈ listEnum C n ↔ (l.map C.size).sum = n := by
  classical
  induction l generalizing n with
  | nil =>
    rw [listEnum]
    by_cases e : n=0 <;> simp [e,eq_comm,Finset.mem_image]
  | cons a l ih =>
    rw [listEnum]
    have hn : a :: l ∉ (if n=0 then {[]} else (∅ : Finset (List A))) := by split <;> simp
    simp only [Finset.mem_union,or_iff_right hn,Finset.mem_biUnion,Finset.mem_attach,true_and,
      Finset.mem_image,Prod.exists,Finset.mem_product,Class.mem,List.cons.injEq,List.map_cons,
        List.sum_cons]
    constructor
    · rintro ⟨j,u,v,⟨hu,hv⟩,rfl,rfl⟩
      have hj := Finset.mem_range.mp j.2
      rw [ih] at hv
      omega
    · intro total
      have lt : (l.map C.size).sum < n := by have pos := positive a; omega
      exact ⟨⟨_,Finset.mem_range.mpr lt⟩,a,l,
        ⟨by change C.size a = n - (l.map C.size).sum; omega,ih.mpr rfl⟩,rfl,rfl⟩

/-- Finite sequences of objects of positive size. -/
noncomputable def lists (C : Class A) (positive : ∀ a, 0 < C.size a) : Class (List A) where
  size l := (l.map C.size).sum
  wt l := (l.map C.wt).prod
  atSize := listEnum C
  fibre _ := Set.ext fun _ => listEnum_mem (C := C) positive

/-- A sequence is empty or a head followed by a sequence. -/
theorem series_lists (C : Class A) (positive : ∀ a, 0 < C.size a) :
    series (lists C positive) = 1 + series C * series (lists C positive) := by
  let L := lists C positive
  let e : List A ≃ Unit ⊕ (A × List A) :=
    { toFun := fun | [] => .inl () | a :: l => .inr (a,l)
      invFun := fun | .inl _ => [] | .inr (a,l) => a :: l
      left_inv := by intro t; cases t <;> rfl
      right_inv := by rintro (⟨⟩ | ⟨a,l⟩) <;> rfl }
  have h := series_congr L (sum (atoms Unit 0 1) (prod C L)) e
    (by intro t; cases t <;> rfl) (by intro t; cases t <;> rfl)
  rw [series_sum,series_prod,series_atoms] at h
  simpa only [Fintype.card_unit,Nat.cast_one,mul_one,monomial_zero_eq_C,map_one] using h

/-- Transport the enumeration along a bijection onto a known class. -/
noncomputable def pull (e : A ≃ B) (D : Class B) : Class A where
  size a := D.size (e a)
  wt a := D.wt (e a)
  atSize n := (D.atSize n).map e.symm.toEmbedding
  fibre := by intro n; ext a; simp [Class.mem]

/-- Transport does not change any coefficient. -/
theorem series_pull (e : A ≃ B) (D : Class B) : series (pull e D) = series D :=
  series_congr _ _ e (fun _ => rfl) (fun _ => rfl)

/-- There is one family indexed by the empty finite ordinal. -/
def emptyFin (T : Fin 0 → Type*) : (∀ i, T i) ≃ Unit where
  toFun _ := ()
  invFun _ := fun i => Fin.elim0 i
  left_inv f := by funext i; exact Fin.elim0 i
  right_inv _ := rfl

/-- Finite, dependent products of graded classes. -/
noncomputable def finClasses : (n : ℕ) → {T : Fin n → Type} → ((i : Fin n) → Class (T i)) →
  Class ((i : Fin n) → T i)
  | 0, T, _ => pull (emptyFin T) (atoms Unit 0 1)
  | n+1, T, C => pull (Fin.consEquiv T).symm (prod (C 0) (finClasses n (fun i => C i.succ)))

private theorem finClasses_laws (n : ℕ) {T : Fin n → Type} (C : (i : Fin n) → Class (T i)) :
    series (finClasses n C) = ∏ i, series (C i) ∧
    ∀ f, (finClasses n C).size f = ∑ i, (C i).size (f i) ∧
      (finClasses n C).wt f = ∏ i, (C i).wt (f i) := by
  induction n with
  | zero =>
    constructor
    · rw [finClasses,series_pull,series_atoms]; simp [monomial_zero_eq_C]
    · intro f; simp [finClasses,pull,atoms]
  | succ n ih =>
    obtain ⟨hS,hF⟩ := ih (fun i => C i.succ)
    constructor
    · rw [finClasses,series_pull,series_prod,hS,Fin.prod_univ_succ]
    · intro f
      change (C 0).size _ + (finClasses n _).size _ = _ ∧ (C 0).wt _ * (finClasses n _).wt _ = _
      rw [(hF _).1,(hF _).2,Fin.sum_univ_succ,Fin.prod_univ_succ]
      exact ⟨rfl,rfl⟩

/-- The product class indexed by an optional reticulation number. -/
noncomputable def slotProduct {k : ℕ} {T : Option (Fin k) → Type} (C : ∀ i, Class (T i)) :=
  pull (Equiv.piOptionEquivProd (β := T)) (prod (C none) (finClasses k (fun i => C (some i))))

/-- Component products implement the full Cauchy product, including the root component. -/
theorem slotProduct_laws {k : ℕ} {T : Option (Fin k) → Type} (C : ∀ i, Class (T i)) :
    series (slotProduct C) = ∏ i, series (C i) ∧
    ∀ f, (slotProduct C).size f = ∑ i, (C i).size (f i) ∧
      (slotProduct C).wt f = ∏ i, (C i).wt (f i) := by
  obtain ⟨hs,hf⟩ := finClasses_laws k (fun i => C (some i))
  constructor
  · simp only [slotProduct,series_pull,series_prod,hs,Fintype.prod_option]
  · intro f
    change _ + (finClasses k _).size _ = _ ∧ _ * (finClasses k _).wt _ = _
    rw [(hf _).1,(hf _).2,Fintype.sum_option,Fintype.prod_option]
    exact ⟨rfl,rfl⟩

/-- Add a fixed number of independent vertex positions. -/
noncomputable def shift (k : ℕ) (C : Class A) : Class A :=
  pull (⟨fun a => ((),a),Prod.snd,fun _ => rfl,
    fun _ => rfl⟩ : A ≃ Unit × A) (prod (atoms Unit k 1) C)

/-- Marking a fixed `k` vertices multiplies the series by `X^k`. -/
theorem series_shift (k : ℕ) (C : Class A) : series (shift k C) = X^k * series C := by
  rw [shift,series_pull,series_prod,series_atoms]
  simp [monomial_eq_C_mul_X_pow]

end NormalSeries

end Domains.Biology.Phylogenetics.FewReticulation
