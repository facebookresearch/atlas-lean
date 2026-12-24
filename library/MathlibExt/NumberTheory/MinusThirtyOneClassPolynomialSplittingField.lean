/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The splitting field $\mathbb Q(g,\sqrt{-31})$ of the class cubic for discriminant $-31$ -/

namespace MetaMathlibExt
open Polynomial IntermediateField
private abbrev P : Cubic ℚ := ⟨1,39491307,-58682638134,1566028350940383⟩
private abbrev N : ℕ := 3^19*11^2*13^3*17*23*29
private abbrev f {R : Type*} [CommRing R] (x : R) :=
  x^3+39491307*x^2-58682638134*x+1566028350940383

private lemma ir : Irreducible P.toPoly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Cubic.natDegree_of_a_ne_zero (by decide : P.a≠0)]; decide
  · intro q Q; change P.toPoly.eval q=0 at Q
    have E : f q=0 := by simpa [Cubic.toPoly,P,f,sub_eq_add_neg] using Q
    have I : IsIntegral ℤ q := by
      refine ⟨f (X:ℤ[X]),?_,?_⟩
      · dsimp [f]; monicity!
      · simpa [f,map_ofNat] using E
    obtain ⟨a,A⟩ := IsIntegrallyClosed.isIntegral_iff.mp I; rw [eq_intCast] at A; rw [← A] at E
    have H : f a=0 := by dsimp [f] at E ⊢; exact_mod_cast E
    have J := congrArg (fun z : ℤ ↦ (z:ZMod 2)) H; dsimp only [f] at J; push_cast at J
    exact (show ∀ z : ZMod 2, f z≠0 by decide) a J

/-- **The class cubic for discriminant minus thirty-one splits over $\mathbb Q(g,\sqrt{-31})$ for
any root $g$.** Let $H=X^3+39491307X^2-58682638134X+1566028350940383$ (Conrad gives its roots as
the values of $j$ at $\tfrac{1+\sqrt{-31}}2$, $\tfrac{1+\sqrt{-31}}4$, $\tfrac{-1+\sqrt{-31}}4$;
that identification is not formalized here). It is irreducible over $\mathbb Q$, and its
discriminant is $-31\cdot(3^{19}\cdot11^2\cdot13^3\cdot17\cdot23\cdot29)^2$. In an algebraically
closed field $K$ of characteristic zero, for every root $g$ of $H$ in $K$ and every $s\in K$ with
$s^2=-31$, the subfield generated over $\mathbb Q$ by the roots of $H$ is $\mathbb Q(g,s)$.

Source: K. Conrad, [*History of class field theory*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/cfthistory.pdf),
Example 2.2, p. 2. The irreducibility certificate modulo two is derived here. -/
public theorem minus_thirty_one_class_polynomial_splitting_field {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] : let H : Cubic ℚ := ⟨1,39491307,-58682638134,1566028350940383⟩
    Irreducible H.toPoly ∧ H.discr = -31 * (3^19 * 11^2 * 13^3 * 17 * 23 * 29)^2 ∧
    ∀ g ∈ H.toPoly.rootSet K, ∀ s : K, s ^ 2 = -31 →
      IntermediateField.adjoin ℚ (H.toPoly.rootSet K) = IntermediateField.adjoin ℚ {g,s} := by
  classical
  have D : P.discr= -31*(N:ℚ)^2 := by decide +kernel
  refine ⟨ir,by decide +kernel,?_⟩; intro g G s S
  let φ := algebraMap ℚ K
  obtain ⟨a,b,c,T⟩ := (Cubic.splits_iff_roots_eq_three (P:=P) (φ:=φ) (by decide)).mp
    (IsAlgClosed.splits _)
  have R : P.toPoly.rootSet K=({a,b,c}:Set K) := by
    rw [rootSet_def,aroots_def,← Cubic.map_roots]; change ((P.map φ).roots.toFinset : Set K)=_
    rw [T]; ext; simp
  change g∈P.toPoly.rootSet K at G; rw [R] at G
  obtain ⟨y,z,T'⟩ : ∃ y z, (P.map φ).roots={g,y,z} := by
    rcases G with rfl|rfl|G
    · exact ⟨b,c,T⟩
    · exact ⟨a,c,T.trans (by
        ext u; simp only [Multiset.insert_eq_cons,Multiset.count_cons,Multiset.count_singleton]
        omega)⟩
    · have C : g=c := G; subst g; exact ⟨a,b,T.trans (by
        ext u; simp only [Multiset.insert_eq_cons,Multiset.count_cons,Multiset.count_singleton]
        omega)⟩
  clear T R G a b c
  have R : P.toPoly.rootSet K=({g,y,z}:Set K) := by
    rw [rootSet_def,aroots_def,← Cubic.map_roots]; change ((P.map φ).roots.toFinset : Set K)=_
    rw [T']; ext; simp
  have L := Cubic.b_eq_three_roots (by decide : P.a≠0) T'
  have M := Cubic.c_eq_three_roots (by decide : P.a≠0) T'
  have V := Cubic.discr_eq_prod_three_roots (by decide : P.a≠0) T'
  rw [D] at V
  norm_num [P,φ] at L M V
  let d := (g-y)*(g-z); let v := d*(y-z)
  have E : v^2= -31*(N:K)^2 := by dsimp [v,d]; norm_num [N] at *; linear_combination -V
  have n0 : (N:K)≠0 := by norm_num [N]
  have sns : s≠0 := by rintro rfl; norm_num at S
  have eq : v=(N:K)*s ∨ v= -(N:K)*s := by
    have sp : v^2=((N:K)*s)^2 := by rw [mul_pow (N:K) s,S,E]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sp with B|B
    · exact Or.inl B
    · right; rw [B]; ring
  let B := IntermediateField.adjoin ℚ {g,s}; let A := IntermediateField.adjoin ℚ {g,y,z}
  have gB : g∈B := subset_adjoin _ _ (by simp)
  have sB : s∈B := subset_adjoin _ _ (by simp)
  have dB : d∈B := by
    have F : d=3*g^2+2*39491307*g-58682638134 := by dsimp [d]; linear_combination -2*g*L-M
    rw [F]; exact sub_mem (add_mem (mul_mem (by exact_mod_cast B.natCast_mem 3) (pow_mem gB 2))
      (mul_mem (by exact_mod_cast B.natCast_mem (2*39491307)) gB))
      (by exact_mod_cast B.natCast_mem 58682638134)
  have vB : v∈B := by
    rcases eq with h|h <;> rw [h]
    · exact mul_mem (B.natCast_mem N) sB
    · exact mul_mem (neg_mem (B.natCast_mem N)) sB
  have dn : d≠0 := by
    intro H; have Z : v=0 := by simp [v,H]
    rcases eq with J|J
    · exact mul_ne_zero n0 sns (J.symm.trans Z)
    · exact mul_ne_zero (neg_ne_zero.mpr n0) sns (J.symm.trans Z)
  have Y : y-z∈B := by
    have I : v/d=y-z := by dsimp [v]; field_simp
    rw [← I]; exact B.div_mem vB dB
  have YZ : y+z∈B := by
    rw [show y+z= -(39491307:K)-g by linear_combination L]
    exact sub_mem (neg_mem (by exact_mod_cast B.natCast_mem 39491307)) gB
  have yB : y∈B := by
    rw [show y=((y+z)+(y-z))/2 by ring]; exact B.div_mem (add_mem YZ Y)
      (by exact_mod_cast B.natCast_mem 2)
  have zB : z∈B := by rw [show z=(y+z)-y by ring]; exact sub_mem YZ yB
  change IntermediateField.adjoin ℚ (P.toPoly.rootSet K)=B; rw [R]
  apply le_antisymm (adjoin_le_iff.mpr (by
    intro t T; rcases T with rfl|rfl|T <;> first | exact gB | exact yB
                                                 | exact (Set.mem_singleton_iff.mp T) ▸ zB))
  apply adjoin_le_iff.mpr
  have gA : g∈A := subset_adjoin _ _ (by simp)
  have yA : y∈A := subset_adjoin _ _ (by simp)
  have zA : z∈A := subset_adjoin _ _ (by simp)
  have vA : v∈A := mul_mem (mul_mem (sub_mem gA yA) (sub_mem gA zA)) (sub_mem yA zA)
  have SA : s∈A := by
    rcases eq with H|H
    · have Z : s=v/N := by rw [H]; field_simp
      rw [Z]; exact A.div_mem vA (A.natCast_mem N)
    · have Z : s= -v/N := by rw [H]; field_simp
      rw [Z]; exact A.div_mem (neg_mem vA) (A.natCast_mem N)
  intro t T; rcases T with rfl|T
  · exact gA
  · obtain rfl := Set.mem_singleton_iff.mp T; exact SA

end MetaMathlibExt
