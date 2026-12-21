/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The degree lost on passing to the radical of a polynomial

Group the distinct monic irreducibles of a monic polynomial by multiplicity. The degrees of the
resulting squarefree factors give an integer partition of the original degree. The number of
parts is the degree of the radical, weighting each irreducible by its degree rather than by one.
-/

namespace Polynomial.FactorIndex

open UniqueFactorizationMonoid

private abbrev Ix (n : ℕ) := ↥(Finset.Icc 1 n)
private abbrev Profile (n : ℕ) := {d : Ix n → ℕ // ∑ j, j.val * d j = n}

private lemma count_parts {n : ℕ} (d : Ix n → ℕ) (j : Ix n) :
    (∑ i : Ix n, Multiset.replicate (d i) i.val).count j.val = d j := by
  classical
  rw [Multiset.count_sum']; simp_rw [Multiset.count_replicate, ← Subtype.ext_iff]; simp

private noncomputable def profiles (n : ℕ) : Nat.Partition n ≃ Profile n := by
  classical
  let h (P : Nat.Partition n) : ∑ j : Ix n, j.val * P.parts.count j.val = n := by
    calc
      _ = ∑ j ∈ Finset.Icc 1 n, j * P.parts.count j := Finset.sum_coe_sort ..
      _ = P.parts.sum := by
        rw [Finset.sum_multiset_count_of_subset P.parts (Finset.Icc 1 n) (by
          intro j hj; have hj' := Multiset.mem_toFinset.mp hj
          exact Finset.mem_Icc.mpr ⟨P.parts_pos hj', P.le_of_mem_parts hj'⟩)]
        exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm ..
      _ = n := P.parts_sum
  let make (d : Profile n) : Nat.Partition n := {
    parts := ∑ j : Ix n, Multiset.replicate (d.val j) j.val
    parts_pos := by
      intro x hx; obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hx
      exact (Multiset.eq_of_mem_replicate hj) ▸ (Finset.mem_Icc.mp j.prop).1
    parts_sum := by
      change (Multiset.sumAddMonoidHom : Multiset ℕ →+ ℕ)
        (∑ j : Ix n, Multiset.replicate (d.val j) j.val) = n
      rw [map_sum]; simp only [Multiset.coe_sumAddMonoidHom, Multiset.sum_replicate, nsmul_eq_mul];
      exact (Finset.sum_congr rfl (fun (j : Ix n) _ => Nat.mul_comm (d.val j) j.val)).trans d.prop }
  refine {
    toFun P := ⟨fun j => P.parts.count j.val, h P⟩
    invFun := make
    right_inv d := by apply Subtype.ext; funext j; exact count_parts d.val j
    left_inv P := Nat.Partition.ext (Multiset.ext.mpr fun i => ?_) }
  by_cases hi : i ∈ Finset.Icc 1 n
  · exact count_parts _ ⟨i, hi⟩
  · have hz (Q : Nat.Partition n) : Q.parts.count i = 0 :=
      Multiset.count_eq_zero.mpr fun hm =>
        hi (Finset.mem_Icc.mpr ⟨Q.parts_pos hm, Q.le_of_mem_parts hm⟩)
    rw [hz, hz]

variable {K : Type*} [Field K] [DecidableEq K]
private noncomputable abbrev fac (f : K[X]) := normalizedFactors f
private noncomputable abbrev order (f h : K[X]) := (fac f).count h
private noncomputable abbrev layer (f : K[X]) (j : ℕ) :=
  (primeFactors f).filter (fun h => order f h = j)
private noncomputable abbrev piece (f : K[X]) (j : ℕ) := ∏ h ∈ layer f j, h

private theorem properties {f h : K[X]} (hf : f.Monic) (hh : h ∈ primeFactors f) :
    Irreducible h ∧ h.Monic ∧ h ∣ f := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
      (mem_primeFactors.mp hh)

private theorem piece_monic {f : K[X]} (hf : f.Monic) (j : ℕ) : (piece f j).Monic :=
  monic_prod_of_monic _ _ fun _ hh => (properties hf (Finset.mem_filter.mp hh).1).2.1

private theorem piece_fac {f : K[X]} (hf : f.Monic) (j : ℕ) :
    fac (piece f j) = (layer f j).val := by
  let S := layer f j
  change normalizedFactors (S.prod id) = S.val
  rw [← Finset.prod_val]
  rw [normalizedFactors_prod_eq _ (fun h hh => (properties hf (Finset.mem_filter.mp hh).1).1)]
  refine (Multiset.map_congr rfl (fun h hh => ?_)).trans (Multiset.map_id _)
  exact (normalize_eq_self_iff_monic (properties hf (Finset.mem_filter.mp hh).1).1.ne_zero).mpr
    (properties hf (Finset.mem_filter.mp hh).1).2.1

private theorem order_bounds {f : K[X]} (hf : f.Monic) {h : K[X]} (hm : h ∈ primeFactors f) :
    order f h ∈ Finset.Icc 1 f.natDegree := by
  have hs := Finset.sum_multiset_map_count (fac f) natDegree
  rw [toFinset_normalizedFactors, sum_natDegree_normalizedFactors] at hs
  have hle := Finset.single_le_sum (f := fun p => order f p • p.natDegree)
    (fun _ _ => Nat.zero_le _) hm
  have hd := (properties hf hm).1.natDegree_pos
  exact Finset.mem_Icc.mpr ⟨Multiset.count_pos.mpr (mem_primeFactors.mp hm),
    (Nat.le_mul_of_pos_right _ hd).trans (hle.trans_eq hs.symm)⟩

private theorem products {f : K[X]} (hf : f.Monic) :
    (∏ j : Ix f.natDegree, piece f j.val ^ j.val) = f ∧
      (∏ j : Ix f.natDegree, piece f j.val) = radical f := by
  have fit := fun h (hh : h ∈ primeFactors f) => order_bounds hf hh
  constructor
  · rw [Finset.prod_coe_sort (Finset.Icc 1 f.natDegree) (fun j => piece f j ^ j)]
    calc
      _ = ∏ j ∈ Finset.Icc 1 f.natDegree, ∏ h ∈ layer f j, h ^ order f h := by
        apply Finset.prod_congr rfl; intro j _; rw [piece, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun h hh => congrArg (h ^ ·) (Finset.mem_filter.mp hh).2.symm
      _ = ∏ h ∈ primeFactors f, h ^ order f h := Finset.prod_fiberwise_of_maps_to fit _
      _ = (fac f).prod := by rw [Finset.prod_multiset_count, toFinset_normalizedFactors]
      _ = f := by
        simpa only [hf.leadingCoeff, C_1, one_mul] using leadingCoeff_mul_prod_normalizedFactors f
  · rw [Finset.prod_coe_sort (Finset.Icc 1 f.natDegree) (piece f)]
    exact Finset.prod_fiberwise_of_maps_to fit id

private abbrev Valid {n : ℕ} (f : K[X]) (g : Ix n → K[X]) :=
  (∀ j, (g j).Monic ∧ Squarefree (g j)) ∧ Pairwise (fun i j => IsRelPrime (g i) (g j)) ∧
    (∏ j, g j ^ j.val) = f

private theorem valid {f : K[X]} (hf : f.Monic) :
    Valid f (fun j : Ix f.natDegree => piece f j.val) := by
  refine ⟨fun j => ⟨piece_monic hf _,
    (squarefree_iff_nodup_normalizedFactors (piece_monic hf _).ne_zero).mpr ?_⟩,
    fun i j hij => ?_, (products hf).1⟩
  · rw [← fac, piece_fac hf]; exact Finset.nodup _
  · apply IsRelPrime.prod_left; intro x hx; apply IsRelPrime.prod_right; intro y hy
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx; obtain ⟨hy, hyj⟩ := Finset.mem_filter.mp hy
    apply pairwise_primeFactors_isRelPrime hx hy; intro he
    exact hij (Subtype.ext (hxi.symm.trans ((congrArg (order f) he).trans hyj)))

private theorem order_product {ι : Type*} (s : Finset ι) (g : ι → K[X]) (w : ι → ℕ)
    (hg : ∀ i ∈ s, (g i).Monic) (h : K[X]) :
    order (∏ i ∈ s, g i ^ w i) h = ∑ i ∈ s, w i * order (g i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [order, fac]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, order, fac, normalizedFactors_mul
      (pow_ne_zero _ (hg i (Finset.mem_insert_self ..)).ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun j hj =>
        pow_ne_zero _ (hg j (Finset.mem_insert_of_mem hj)).ne_zero),
      Multiset.count_add, normalizedFactors_pow, Multiset.count_nsmul]
    exact congrArg (_ + ·) (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

private theorem unique {f : K[X]} (hf : f.Monic) {g : Ix f.natDegree → K[X]} (hg : Valid f g) :
    g = fun j => piece f j.val := by
  classical
  obtain ⟨hm, hr, hprod⟩ := hg
  have total (h : K[X]) : order f h = ∑ i, i.val * order (g i) h :=
    by
      conv_lhs => rw [← hprod]
      exact order_product Finset.univ g Subtype.val (fun i _ => (hm i).1) h
  have atIndex {i} {h : K[X]} (hh : h ∈ fac (g i)) : order f h = i.val := by
    rw [total, Finset.sum_eq_single i]
    · have hd := (squarefree_iff_nodup_normalizedFactors (hm i).1.ne_zero).mp (hm i).2
      rw [order, Multiset.count_eq_one_of_mem hd hh, mul_one]
    · intro j _ hj; have hdis := disjoint_normalizedFactors (hr hj)
      have hnot : h ∉ fac (g j) := fun hj' => (Multiset.disjoint_left.mp hdis) hj' hh
      rw [order, Multiset.count_eq_zero.mpr hnot, mul_zero]
    · simp
  funext j
  apply eq_of_monic_of_associated (hm j).1 (piece_monic hf _)
  apply (associated_iff_normalizedFactors_eq_normalizedFactors (hm j).1.ne_zero
    (piece_monic hf _).ne_zero).mpr
  change fac (g j) = fac (piece f j.val); rw [piece_fac hf]
  have hd := (squarefree_iff_nodup_normalizedFactors (hm j).1.ne_zero).mp (hm j).2
  apply (Multiset.Nodup.ext hd (Finset.nodup _)).mpr; intro h
  change h ∈ fac (g j) ↔ h ∈ layer f j.val; rw [layer, Finset.mem_filter]
  constructor
  · intro hh; have eq := atIndex hh
    have pos : 0 < order f h := eq.symm ▸ (Finset.mem_Icc.mp j.prop).1
    exact ⟨mem_primeFactors.mpr (Multiset.count_pos.mp pos), eq⟩
  · rintro ⟨hmem, eq⟩
    have someI : ∃ i, h ∈ fac (g i) := by
      by_contra! contra
      have hz : order f h = 0 := by
        rw [total]; apply Finset.sum_eq_zero; intro i _
        rw [order, Multiset.count_eq_zero.mpr (contra i), mul_zero]
      exact (Multiset.count_pos.mpr (mem_primeFactors.mp hmem)).ne' hz
    obtain ⟨i, hi⟩ := someI
    have hij : i = j := Subtype.ext ((atIndex hi).symm.trans eq)
    exact hij ▸ hi

private abbrev Mon (K : Type*) [Field K] (n : ℕ) := {f : K[X] // f.Monic ∧ f.natDegree = n}

private noncomputable def coords (K : Type*) [Field K] (n : ℕ) : Mon K n ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

private noncomputable abbrev G {n : ℕ} (f : Mon K n) (j : Ix n) := piece f.val j.val

private theorem rebuild {n : ℕ} (f : Mon K n) :
    (∏ j : Ix n, G f j ^ j.val) = f.val ∧ ∏ j : Ix n, G f j = radical f.val := by
  obtain ⟨f, hf, rfl⟩ := f; exact products hf

private noncomputable def shape {n : ℕ} (f : Mon K n) : Profile n :=
  ⟨fun j => (G f j).natDegree, by
    have h := congrArg natDegree (rebuild f).1
    rw [natDegree_prod_of_monic _ _ (fun j _ => (piece_monic f.prop.1 j.val).pow _), f.prop.2] at h
    simpa only [natDegree_pow, Nat.mul_comm] using h⟩

private theorem radical_degree {n : ℕ} (f : Mon K n) :
    ∑ j, (shape f).val j = (radical f.val).natDegree := by
  rw [← (rebuild f).2, natDegree_prod_of_monic _ _ (fun j _ => piece_monic f.prop.1 j.val)]; rfl

private abbrev Tail (K : Type*) [Field K] [DecidableEq K] (n k : ℕ) :=
  {f : K[X] // f.Monic ∧ f.natDegree = n ∧ k ≤ n - (radical f).natDegree}
private abbrev Short (n k : ℕ) := {d : Profile n // ∑ j, d.val j ≤ n - k}
private abbrev Data (K : Type*) [Field K] (n k : ℕ) := Σ d : Short n k, ∀ j, Mon K (d.val.val j)

private noncomputable def encode {n k : ℕ} (f : Tail K n k) : Data K n k := by
  let F : Mon K n := ⟨f.val, f.prop.1, f.prop.2.1⟩
  have h : ∑ j, (shape F).val j ≤ n - k := by
    rw [radical_degree]; have h₀ := f.prop.2.2
    have h₁ := natDegree_le_of_dvd (radical_dvd_self (a := f.val)) f.prop.1.ne_zero
    change (radical f.val).natDegree ≤ n - k; rw [f.prop.2.1] at h₁; omega
  exact ⟨⟨shape F, h⟩, fun j => ⟨G F j, piece_monic F.prop.1 _, rfl⟩⟩

private theorem decode_encode {n k : ℕ} (f : Tail K n k) :
    (∏ j : Ix n, ((encode f).2 j).val ^ j.val) = f.val :=
  (rebuild (⟨f.val, f.prop.1, f.prop.2.1⟩ : Mon K n)).1

private theorem tail_bound (K : Type*) [Field K] [Finite K] [DecidableEq K] (n k : ℕ) :
    Nat.card (Tail K n k) ≤ Nat.card (Nat.Partition n) * Nat.card K ^ (n - k) := by
  classical
  have : Finite (Profile n) := Finite.of_equiv (Nat.Partition n) (profiles n)
  let _ := Fintype.ofFinite (Short n k)
  let fm (j : ℕ) : Finite (Mon K j) := Finite.of_equiv (Fin j → K) (coords K j).symm
  let fs (d : Short n k) : Finite (∀ j, Mon K (d.val.val j)) := by
    let _ (j : Ix n) : Finite (Mon K (d.val.val j)) := fm _
    infer_instance
  let _ (d : Short n k) : Fintype (∀ j, Mon K (d.val.val j)) := Fintype.ofFinite _
  let _ : Fintype (Data K n k) := by unfold Data; infer_instance
  have mono : Function.Injective (encode (K := K) (n := n) (k := k)) := by
    intro a b h; apply Subtype.ext
    exact (decode_encode a).symm.trans ((congrArg (fun z : Data K n k =>
      ∏ j : Ix n, (z.2 j).val ^ j.val) h).trans (decode_encode b))
  refine (Nat.card_le_card_of_injective _ mono).trans ?_
  rw [Nat.card_sigma]
  have hp : Nat.card (Short n k) ≤ Nat.card (Nat.Partition n) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
      (Nat.card_congr (profiles n).symm)
  calc
    _ ≤ ∑ _d : Short n k, Nat.card K ^ (n - k) := by
      apply Finset.sum_le_sum; intro d _; rw [Nat.card_pi]
      calc
        _ = ∏ j, Nat.card K ^ d.val.val j := Finset.prod_congr rfl fun j _ =>
          (Nat.card_congr (coords K _)).trans (by simp [Nat.card_fun])
        _ = _ := Finset.prod_pow_eq_pow_sum ..
        _ ≤ _ := Nat.pow_le_pow_right Nat.card_pos d.prop
    _ = Nat.card (Short n k) * Nat.card K ^ (n - k) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hp

end Polynomial.FactorIndex

namespace Polynomial

open UniqueFactorizationMonoid FactorIndex

/-- **Unique decomposition by irreducible-factor multiplicity.** Let $f$ be monic of degree $n$
over a field. There is a unique family of monic squarefree, pairwise relatively prime
polynomials $g_1,\ldots,g_n$ with $f=\prod_{j=1}^n g_j^j$. An empty multiplicity class gives
the polynomial one. The product of the $g_j$ without powers is the radical of $f$.

Source: T. C. Anderson and E. M. O'Dorney, *Galois groups of random integer matrices*,
[arXiv:2506.06463v2](https://arxiv.org/pdf/2506.06463v2#page=10) (2025), definition of the index
preceding Lemma 6.2, p. 10. The authors cite Bhargava [Bha25, Proposition 21] (as attributed,
not read) for the index definition, which weights the distinct irreducible factors by degree.
The grouped decomposition and its uniqueness over any field are proved here. -/
public theorem existsUnique_monic_squarefree_multiplicity_decomposition {K : Type*} [Field K]
    [DecidableEq K] {f : K[X]} (hf : f.Monic) :
    let V := fun g : ↥(Finset.Icc 1 f.natDegree) → K[X] =>
      (∀ j, (g j).Monic ∧ Squarefree (g j)) ∧ Pairwise (fun i j => IsRelPrime (g i) (g j)) ∧
        (∏ j, g j ^ j.val) = f
    (∃! g, V g) ∧ ∀ g, V g → ∏ j, g j = radical f := by
  classical
  refine ⟨⟨_, valid hf, fun _ hg => unique hf hg⟩, fun g hg => ?_⟩
  rw [unique hf hg]; exact (products hf).2

/-- **Partitions as multiplicity-degree profiles.** Integer partitions of $n$ are in bijection
with vectors of natural numbers $(d_1,\ldots,d_n)$ satisfying $\sum_{j=1}^n j d_j=n$. The
coordinate $d_j$ counts the parts equal to $j$.

Source: T. C. Anderson and E. M. O'Dorney, *Galois groups of random integer matrices*,
[arXiv:2506.06463v2](https://arxiv.org/pdf/2506.06463v2#page=10) (2025), p. 10, weights each
irreducible by its degree in the index. The multiplicity-degree profile and its bijection with
integer partitions are proved here. -/
public theorem exists_partition_equiv_multiplicity_profiles (n : ℕ) :
    ∃ e : Nat.Partition n ≃ {d : ↥(Finset.Icc 1 n) → ℕ // ∑ j, j.val * d j = n},
      ∀ P j, (e P).val j = P.parts.count j.val := ⟨profiles n, fun _ _ => rfl⟩

/-- **Monic polynomials of large factorization index.** Over a finite field of order $q$, the
index of a monic polynomial $f$ of degree $n$ is $n-\deg(\operatorname{rad} f)$, where the
radical is the product of its distinct monic irreducible divisors. For every $k\ge 0$, the number
of monic degree-$n$ polynomials of index at least $k$ is at most $P(n)q^{n-k}$, where $P(n)$ is
the number of integer partitions of $n$ and subtraction in the exponent is truncated at zero.

Source: T. C. Anderson and E. M. O'Dorney, *Galois groups of random integer matrices*,
[arXiv:2506.06463v2](https://arxiv.org/pdf/2506.06463v2#page=10) (2025), Lemma 6.3, p. 10. They
state an $O_n(p^{-k})$ bound for the fraction over a prime field, citing Bhargava [Bha25,
Proposition 21] (as attributed, not independently read). The explicit partition constant and the
bound over every finite field are derived here. -/
public theorem natCard_monic_polynomials_factorIndex_ge_le (K : Type*) [Field K] [Finite K]
    [DecidableEq K] (n k : ℕ) : Nat.card {f : K[X] // f.Monic ∧ f.natDegree = n ∧
      k ≤ n - (radical f).natDegree} ≤ Nat.card (Nat.Partition n) * Nat.card K ^ (n - k) :=
  tail_bound K n k

end Polynomial
