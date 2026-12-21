/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The radical containment in the comparison of discriminants minus fifteen and minus three

## References

* Andrew Sutherland, MIT 18.783, Fall 2025, Lecture 21, Remark 21.7.
-/

namespace IntermediateField
open scoped IntermediateField
open Polynomial NumberField

private lemma quadratic_dim {θ : ℂ} {n : ℕ} (h : θ ^ 2 = -(n : ℂ)) (hn : 0 < n) :
    Module.finrank ℚ ℚ⟮θ⟯=2 := by
  let f : ℚ[X] := X^2+C (n:ℚ)
  have hm : f.Monic := by dsimp [f]; monicity!
  have nd : f.natDegree=2 := by dsimp [f]; compute_degree!
  have ir : Irreducible f := irreducible_of_degree_le_three_of_not_isRoot (by simp [nd]) (by
    intro x hx; change eval x f=0 at hx; simp [f] at hx
    nlinarith [sq_nonneg x,show (0:ℚ)<n by exact_mod_cast hn])
  have he : aeval θ f=0 := by simp [f,h]
  rw [adjoin.finrank (show IsIntegral ℚ θ from ⟨f,hm,he⟩),
    ←minpoly.eq_of_irreducible_of_monic ir he hm,nd]

private lemma distinct (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {u v : K} (hu : u ^ 2 = -15) (hv : v ^ 2 = -3) : False := by
  have h1 := discr_eq_of_sq_eq (K := K) hK (m := -15) (θ := u) (by exact_mod_cast hu)
    (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
  have h2 := discr_eq_of_sq_eq (K := K) hK (m := -3) (θ := v) (by exact_mod_cast hv)
    (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide)
  norm_num at h1 h2; omega

/-- **$\mathbb Q(\sqrt{-3})$ lies properly inside $\mathbb Q(\sqrt{-15},\sqrt5)$, while
$\mathbb Q(\sqrt{-15})$ contains no primitive cube root of unity.**
With $u^2=-15$ and $v^2=5$ in $\mathbb C$, put $w=u/v$. Then $w^2=-3$, $\mathbb Q(w)$ has
degree $2$ over $\mathbb Q$ and is properly contained in $\mathbb Q(u,v)$, $(-1+w)/2$ is a
primitive cube root of unity, and $\mathbb Q(u)$ contains no primitive cube root of unity.

Source: Andrew Sutherland, [MIT 18.783, Lecture 21](https://math.mit.edu/classes/18.783/2025/LectureNotes21.pdf), Fall 2025, Remark 21.7, p. 5, gives the ring class fields for discriminants minus three and minus fifteen as a counterexample to the converse order inclusion. The explicit coordinates and degree certificates are derived here; no ring-class-field identification is proved here. -/
public theorem minus_fifteen_minus_three_ring_class_containment_witness {u v : ℂ}
    (hu : u ^ 2 = -15) (hv : v ^ 2 = 5) :
    let w := u/v; let K := ℚ⟮u⟯; let H := ℚ⟮w⟯; let L := ℚ⟮u,v⟯
    w^2= -3 ∧ Module.finrank ℚ H=2 ∧ H<L ∧
      IsPrimitiveRoot ((-1+w)/2) 3 ∧ ¬ ∃ z : K, IsPrimitiveRoot z 3 := by
  intro w K H L
  have nz : v≠0 := by rintro rfl; norm_num at hv
  have hw : w^2= -3 := by dsimp [w]; rw [div_pow,hu,hv]; norm_num
  have dk : Module.finrank ℚ K=2 := quadratic_dim (n := 15) (by simpa using hu) (by decide)
  have dh : Module.finrank ℚ H=2 := quadratic_dim (n := 3) (by simpa using hw) (by decide)
  let : FiniteDimensional ℚ H := FiniteDimensional.of_finrank_pos (by omega)
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by omega)
  let : NumberField H := ⟨⟩; let : NumberField K := ⟨⟩
  let wh : H := AdjoinSimple.gen ℚ w; let uk : K := AdjoinSimple.gen ℚ u
  have hh : wh^2= -3 := Subtype.ext hw; have hk : uk^2= -15 := Subtype.ext hu
  have le : H≤L := adjoin_simple_le_iff.mpr
    (L.div_mem (mem_adjoin_pair_left _ _ _) (mem_adjoin_pair_right _ _ _))
  have nu : u ∉ H := fun h => distinct H dh (u := ⟨u,h⟩) (Subtype.ext hu) hh
  have lt : H<L := lt_of_le_of_ne le (fun e => nu (e ▸ mem_adjoin_pair_left _ _ _))
  let z := (-1+w)/2
  have eq : z^2+z+1=0 := by dsimp [z]; linear_combination hw/4
  have z3 : z^3=1 := by linear_combination (z-1)*eq
  have zn : z≠1 := by intro e; rw [e] at eq; norm_num at eq
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have prim : IsPrimitiveRoot z 3 := by
    rw [←orderOf_eq_prime z3 zn]; exact IsPrimitiveRoot.orderOf _
  refine ⟨hw,dh,lt,prim,?_⟩; rintro ⟨a,ha⟩
  have eq3 := ha.pow_eq_one
  have ne := ha.ne_one (by decide : 1<3)
  have hcy : (a-1)*(a^2+a+1)=0 := by linear_combination eq3
  have hmin := (mul_eq_zero.mp hcy).resolve_left (sub_ne_zero.mpr ne)
  exact distinct K dk hk (v := 2*a+1) (by linear_combination 4*hmin)

end IntermediateField
