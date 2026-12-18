/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Colimit.RationalSubgroupTower
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.RingTheory.Localization.AsSubring
import MathlibExt.GroupTheory.ScottishBook62
import Mathlib.Tactic.FieldSimp

/-!
# Denominators in towers of positive degrees

Compare embedded colimits, not just the abstract isomorphism types of their underlying groups.
In particular the class of the integer one at stage zero always represents the rational one.
-/

public noncomputable section

open CategoryTheory Limits AddSubgroup
open scoped nonZeroDivisors

namespace IntegerDegreeTower

open MathlibExt.GroupTheory.ScottishBook62Wanted

variable (d : ℕ → ℕ)

def denominator (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, d i

lemma denominator_next (n : ℕ) : denominator d (n + 1) = denominator d n * d n :=
  Finset.prod_range_succ ..

lemma denominator_const (a n : ℕ) : denominator (fun _ => a) n = a ^ n := by
  simp [denominator]

private lemma den_pos (hd : ∀ n, 0 < d n) (n : ℕ) : 0 < denominator d n :=
  Finset.prod_pos fun i _ => hd i

abbrev fractions := ⨆ n : ℕ, zmultiples (denominator d n : ℚ)⁻¹

private lemma lattices_mono (hd : ∀ n, 0 < d n) : Monotone fun n =>
    zmultiples (denominator d n : ℚ)⁻¹ := by
  apply monotone_nat_of_le_succ; intro n; apply zmultiples_le.mpr
  refine ⟨(d n : ℤ), ?_⟩
  change (d n : ℚ) * (denominator d (n + 1) : ℚ)⁻¹ = _
  rw [denominator_next, Nat.cast_mul]
  have h : (d n : ℚ) ≠ 0 := by exact_mod_cast (hd n).ne'
  field_simp

/-- **Which fractions occur in a degree tower.** With positive integer multipliers $d_i$,
a rational belongs to the embedded colimit precisely when its reduced denominator divides
some finite initial product of the multipliers. The empty product is one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, for the constant-prime and
factorial examples. The reduced-denominator test for a variable sequence is derived here. -/
theorem mem_fractions (hd : ∀ n, 0 < d n) (q : ℚ) :
    q ∈ fractions d ↔ ∃ n, q.den ∣ denominator d n := by
  rw [fractions, AddSubgroup.mem_iSup_of_directed (lattices_mono d hd).directed_le]
  exact exists_congr fun n => mem_zmultiples_inv_natCast_iff (den_pos d hd n).ne'

private lemma unit_mem (n : ℕ) : (denominator d n : ℚ)⁻¹ ∈ fractions d :=
  (le_iSup (fun j => zmultiples (denominator d j : ℚ)⁻¹) n) (mem_zmultiples _)

def fractionTower (hd : ∀ n, 0 < d n) : Coordinates (fractions d) where
  degree n := d n
  generator n := ⟨_, unit_mem d n⟩
  next n := by
    apply Subtype.ext
    change (d n : ℚ) * (denominator d (n + 1) : ℚ)⁻¹ = _
    rw [denominator_next, Nat.cast_mul]; have h : (d n : ℚ) ≠ 0 := by exact_mod_cast (hd n).ne'
    field_simp
  covers x := by
    obtain ⟨n, hn⟩ := (mem_fractions d hd x).mp x.property
    obtain ⟨z, hz⟩ := (mem_zmultiples_inv_natCast_iff (den_pos d hd n).ne' (x := x.val)).mpr hn
    exact ⟨n, z, Subtype.ext hz⟩
  kill n h := by
    have hf := den_pos d hd n
    have e : (denominator d n : ℚ)⁻¹ = 0 := congrArg Subtype.val h
    simp [hf.ne'] at e

def fractionIso (hd : ∀ n, 0 < d n) : colimit (diagram (fun n => (d n : ℤ))) ≅
    ModuleCat.of ℤ (fractions d) := (fractionTower d hd).iso

lemma fractionIso_read (hd : ∀ n, 0 < d n) (n : ℕ) (z : ℤ) :
    ((fractionIso d hd).hom (colimit.ι (diagram (fun j => (d j : ℤ))) n z) : ℚ) =
      (z : ℚ) / denominator d n := congrArg Subtype.val ((fractionTower d hd).iso_stage n z)

/-- **Comparison of embedded positive degree colimits.** One such subgroup of the rationals
is contained in another if and only if each initial denominator product of the first divides
some initial product of the second. The inclusions in this criterion use the marked stage-zero
unit; it is not a classification up to unmarked group isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, for subgroups presented by
degree towers. This comparison of the marked subgroups is derived here. -/
theorem fractions_le_iff (hd : ∀ n, 0 < d n) (e : ℕ → ℕ) (he : ∀ n, 0 < e n) :
    fractions d ≤ fractions e ↔ ∀ n, ∃ j, denominator d n ∣ denominator e j := by
  constructor
  · intro h n; have hm := (mem_fractions e he _).mp (h (unit_mem d n))
    rwa [Rat.inv_natCast_den_of_pos (den_pos d hd n)] at hm
  · intro h q hq
    obtain ⟨n, hn⟩ := (mem_fractions d hd q).mp hq
    obtain ⟨j, hj⟩ := h n
    exact (mem_fractions e he q).mpr ⟨j, hn.trans hj⟩

variable (p : ℕ) [NeZero p]

abbrev away := Localization.subalgebra.ofField ℚ (Submonoid.powers (p : ℤ))
  (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr
    (Int.natCast_ne_zero.mpr (NeZero.ne p))))

private lemma away_mem (q : ℚ) : q ∈ away p ↔ ∃ (n : ℕ) (z : ℤ), q = z * ((p : ℚ) ^ n)⁻¹ := by
  change (∃ (a s : ℤ) (_ : s ∈ Submonoid.powers (p : ℤ)), q = _ * _⁻¹) ↔ _
  constructor
  · rintro ⟨a, _, ⟨n, rfl⟩, he⟩; exact ⟨n, a, by simpa using he⟩
  · rintro ⟨n, a, he⟩; exact ⟨a, (p : ℤ) ^ n, ⟨n, rfl⟩, by simpa using he⟩

private lemma constant_gen (n : ℕ) : ((p : ℚ) ^ n)⁻¹ ∈ away p :=
  (away_mem p _).mpr ⟨n, 1, by simp⟩

/-- **Coordinates of the constant degree tower.** For a positive integer $p$, the tower in
which every map is multiplication by $p$ gets coordinates in the additive group of $\mathbb
Z[1/p]\subseteq\mathbb Q$: the stage-$n$ generator is $1/p^n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, which identifies the direct limit
for prime $p$ with $\mathbb Z[1/p]$, the rationals with denominator a power of $p$. The stage
formula $z/p^n$ and the case of an arbitrary positive integer are derived here. -/
def powerTower : Coordinates (away p).toSubring.toAddSubgroup where
  degree _ := p
  generator n := ⟨_, constant_gen p n⟩
  next n := by
    apply Subtype.ext; change (p : ℚ) * ((p : ℚ) ^ (n + 1))⁻¹ = _
    rw [pow_succ]; have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
    field_simp
  covers x := by
    obtain ⟨n, z, he⟩ := (away_mem p x).mp x.property
    exact ⟨n, z, Subtype.ext he.symm⟩
  kill n h := by
    have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have e : ((p : ℚ) ^ n)⁻¹ = 0 := congrArg Subtype.val h
    simp [hp] at e

lemma powerTower_gen (n : ℕ) : ((powerTower p).generator n : ℚ) = ((p : ℚ) ^ n)⁻¹ := by rfl

def powerIso : colimit (diagram (fun _ => (p : ℤ))) ≅ ModuleCat.of ℤ (away p) :=
  (powerTower p).iso

/-- **Stage formula for the constant degree tower.** For a positive integer $p$ and the tower
in which every map is multiplication by $p$, the comparison isomorphism from the colimit to
the additive group of $\mathbb Z[1/p]\subseteq\mathbb Q$ sends the integer $z$ at stage $n$ to
$z/p^n$. -/
lemma powerIso_read (n : ℕ) (z : ℤ) :
    ((powerIso p).hom (colimit.ι (diagram (fun _ => (p : ℤ))) n z) : ℚ) =
      (z : ℚ) / (p : ℚ) ^ n := congrArg Subtype.val ((powerTower p).iso_stage n z)

lemma mem_away_iff (q : ℚ) : q ∈ away p ↔ ∃ n : ℕ, q.den ∣ p ^ n := by
  rw [away_mem]; apply exists_congr; intro n
  rw [← mem_zmultiples_inv_natCast_iff (pow_ne_zero n (NeZero.ne p)) (x := q)]
  change (∃ z : ℤ, q = _) ↔ ∃ z : ℤ, z • _ = q
  simp only [zsmul_eq_mul, Nat.cast_pow]; exact exists_congr fun _ => eq_comm

/-- **Denominators after inverting a prime.** For prime $p$, a rational lies in $\mathbb
Z[1/p]$ exactly when its reduced denominator is a power of $p$. -/
theorem prime_denominator (hp : p.Prime) (q : ℚ) : q ∈ away p ↔ ∃ k, q.den = p ^ k := by
  rw [mem_away_iff]; constructor
  · rintro ⟨n, h⟩; obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp h; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, hk ▸ dvd_refl _⟩

private lemma factorial_gen (n : ℕ) : (n.factorial : ℚ)⁻¹ ∈ (⊤ : AddSubgroup ℚ) := trivial

/-- **Coordinates of the increasing degree tower.** For the tower in which the map from stage
$n$ to stage $n+1$ is multiplication by $n+1$ (stages numbered from $0$), the stage-$n$
generator in the additive group of $\mathbb Q$ is $1/n!$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, for the colimit with
successive degrees $1,2,3,\ldots$. The zero-based stage formula is derived here. -/
def factorialTower : Coordinates ⊤ where
  degree n := n + 1
  generator n := ⟨_, factorial_gen n⟩
  next n := by
    apply Subtype.ext; change (((n : ℤ) + 1 : ℤ) : ℚ) * ((n + 1).factorial : ℚ)⁻¹ = _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; push_cast; field_simp
  covers x := by
    obtain ⟨z, hz⟩ :=
      (mem_zmultiples_inv_natCast_iff (Nat.factorial_ne_zero x.val.den) (x := x.val)).mpr
      (Nat.dvd_factorial x.val.den_pos le_rfl)
    exact ⟨x.val.den, z, Subtype.ext hz⟩
  kill n h := by
    have he : (n.factorial : ℚ)⁻¹ = 0 := congrArg Subtype.val h
    simp [Nat.factorial_ne_zero] at he

def factorialIso : colimit (diagram (fun n => (n : ℤ) + 1)) ≅ ModuleCat.of ℤ ℚ :=
  factorialTower.iso ≪≫ AddSubgroup.topEquiv.toIntLinearEquiv.toModuleIso

/-- **Stage formula for the increasing degree tower.** For the tower in which the map from
stage $n$ to stage $n+1$ is multiplication by $n+1$, the comparison isomorphism from its
colimit to the additive group of $\mathbb Q$ sends the integer $z$ at stage $n$ to $z/n!$. -/
lemma factorialIso_read (n : ℕ) (z : ℤ) :
    factorialIso.hom (colimit.ι (diagram (fun j => (j : ℤ) + 1)) n z) = (z : ℚ) / n.factorial :=
  congrArg Subtype.val (factorialTower.iso_stage n z)

end IntegerDegreeTower
