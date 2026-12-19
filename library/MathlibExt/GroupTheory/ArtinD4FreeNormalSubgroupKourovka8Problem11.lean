/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# A free basis for the normal closure in the Artin group of type D₄

In the presentation of Kourovka Notebook Problem 8.11, the normal closure of `z x⁻¹` is generated
as a subgroup by three explicit conjugates. The braid relations give the conjugation table for
`x, t, y`, so the generated subgroup is normal. Finite generation excludes an isomorphism with the
free group on `ℕ`. To show that the three generators form a free basis, we use the automorphisms
from Crisp and Paris, Proposition 2.3, to represent `M` in `F₃ ⋊ Aut(F₃)`: the three conjugates
map to the standard generators of the first factor. This does not require faithfulness of the
braid action.

## References

* E. I. Khukhro and V. D. Mazurov (eds.),
  *Unsolved Problems in Group Theory: The Kourovka Notebook*,
  21st issue (2026), Problem 8.11 (D. L. Johnson), https://arxiv.org/abs/1401.0300v49.
* John Crisp and Luis Paris, *Artin groups of type B and D*, Advances in Geometry 5 (2005),
  607–636, Proposition 2.3 and its proof, https://arxiv.org/abs/math/0210438.
* Bernard Perron and Jean-Pierre Vannier, *Groupe de monodromie géométrique des singularités
  simples*, Mathematische Annalen 306 (1996), 231–245, Corollaire 1,
  https://doi.org/10.1007/BF01445249.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ArtinD4FreeNormalSubgroupKourovka8Problem11Wanted

/-- The generators `x, y, z, t` of the free group on four letters. -/
abbrev genX : FreeGroup (Fin 4) := FreeGroup.of 0
/-- The generator `y`. -/
abbrev genY : FreeGroup (Fin 4) := FreeGroup.of 1
/-- The generator `z`. -/
abbrev genZ : FreeGroup (Fin 4) := FreeGroup.of 2
/-- The generator `t`. -/
abbrev genT : FreeGroup (Fin 4) := FreeGroup.of 3

/-- The relators of `M = ⟨x, y, z, t | [x, y] = [y, z] = [z, x] = (x, t) = (y, t) = (z, t) = 1⟩`,
with `[u, v] = u⁻¹v⁻¹uv` and `(u, t) = u⁻¹t⁻¹u⁻¹tut`. -/
def artinRelators : Set (FreeGroup (Fin 4)) :=
  {genX⁻¹ * genY⁻¹ * genX * genY, genY⁻¹ * genZ⁻¹ * genY * genZ, genZ⁻¹ * genX⁻¹ * genZ * genX,
    genX⁻¹ * genT⁻¹ * genX⁻¹ * genT * genX * genT, genY⁻¹ * genT⁻¹ * genY⁻¹ * genT * genY * genT,
    genZ⁻¹ * genT⁻¹ * genZ⁻¹ * genT * genZ * genT}

/-- The group `M` (the Artin group of type `D₄`). -/
abbrev artinGroupM : Type := PresentedGroup artinRelators

/-- The subgroup `N`: the normal closure of `z x⁻¹` in `M`. -/
def subgroupN : Subgroup artinGroupM :=
  Subgroup.normalClosure {PresentedGroup.of 2 * (PresentedGroup.of 0)⁻¹}

/-- Kourovka 8.11 (D. L. Johnson), freeness and rank: `N` is a free group (of rank `3`). -/
def subgroupNFreeOfRankThree : Prop := Nonempty (subgroupN ≃* FreeGroup (Fin 3))

/-- Kourovka 8.11 (D. L. Johnson), the rank asked for: `N` is free of countably infinite rank. -/
def subgroupNFreeOfCountableRank : Prop := Nonempty (subgroupN ≃* FreeGroup ℕ)

open Subgroup

local notation "x" => (PresentedGroup.of 0 : artinGroupM)
local notation "y" => (PresentedGroup.of 1 : artinGroupM)
local notation "z" => (PresentedGroup.of 2 : artinGroupM)
local notation "t" => (PresentedGroup.of 3 : artinGroupM)
private def a : artinGroupM := z * x⁻¹
private def b : artinGroupM := t * a * t⁻¹
private def c : artinGroupM := y * b * y⁻¹

/-- If `u⁻¹ * v` is one of the relators `artinRelators`, then the free-group words `u` and `v` have
equal images in `M`. When the membership proof is omitted, Lean tries to prove it with
`simp [artinRelators, mul_assoc]`. -/
private theorem mk_eq_mk_of_rel (u v : FreeGroup (Fin 4))
    (h : u⁻¹ * v ∈ artinRelators := by simp [artinRelators, mul_assoc]) :
    PresentedGroup.mk artinRelators u = PresentedGroup.mk artinRelators v :=
  PresentedGroup.mk_eq_mk_of_inv_mul_mem h

/-- **Commuting outer generators.** The generators `x` and `y` commute in the presentation. -/
theorem commute_genX_genY : Commute x y := (mk_eq_mk_of_rel (genY * genX) (genX * genY)).symm

private theorem commute_zx : Commute z x := (mk_eq_mk_of_rel (genX * genZ) (genZ * genX)).symm

private theorem commute_yz : Commute y z := (mk_eq_mk_of_rel (genZ * genY) (genY * genZ)).symm

/-- **Braid relation at `x`.** The generators `x` and `t` satisfy `xtx = txt`. -/
theorem braid_genX_genT : x * t * x = t * x * t :=
  mk_eq_mk_of_rel (genX * genT * genX) (genT * genX * genT)

private theorem braid_yt : y * t * y = t * y * t :=
  mk_eq_mk_of_rel (genY * genT * genY) (genT * genY * genT)

private theorem braid_zt : z * t * z = t * z * t :=
  mk_eq_mk_of_rel (genZ * genT * genZ) (genT * genZ * genT)

local notation "C[" g "]" => MulAut.conj g

private theorem conj_x_a : C[x] a = a := by
  change x * (z * x⁻¹) * x⁻¹ = _
  rw [← mul_assoc, ← commute_zx.eq]
  simp [a, mul_assoc]

private theorem conj_y_a : C[y] a = a := by
  change y * (z * x⁻¹) * y⁻¹ = _
  calc
    _ = (y * z) * x⁻¹ * y⁻¹ := by group
    _ = z * (y * x⁻¹) * y⁻¹ := by rw [commute_yz.eq]; group
    _ = _ := by rw [commute_genX_genY.symm.inv_right.eq]; simp [a, mul_assoc]

private theorem conj_x_b : C[x] b = a⁻¹ * b := by
  have h : a * C[x] b * (x * t * x) = b * (x * t * x) := calc
    _ = z * t * z := by simp only [MulAut.conj_apply, a, b]; group
    _ = t * z * t := braid_zt
    _ = b * (t * x * t) := by simp only [a, b]; group
    _ = _ := by rw [braid_genX_genT]
  exact eq_inv_mul_of_mul_eq (mul_right_cancel h)

private theorem conj_x_c : C[x] c = a⁻¹ * c := by
  change C[x] (C[y] b) = _
  have h : C[x] (C[y] b) = C[y] (C[x] b) :=
    DFunLike.congr_fun (commute_genX_genY.map MulAut.conj).eq b
  rw [h, conj_x_b, map_mul, map_inv, conj_y_a]
  rfl

/-- In a group, a braid relation `g * h * g = h * g * h` gives the same relation between the
conjugations by `g` and `h`, applied to any element `v`. -/
private theorem conj_braid {G : Type*} [Group G] {g h : G} (e : g * h * g = h * g * h) (v : G) :
    C[g] (C[h] (C[g] v)) = C[h] (C[g] (C[h] v)) := by
  simpa only [map_mul, MulAut.mul_apply] using congrArg (fun k : G => C[k] v) e

private theorem conj_t_b : C[t] b = b * a⁻¹ * b := by
  have h : C[x] (C[t] (C[x] a)) = C[t] (C[x] (C[t] a)) := conj_braid braid_genX_genT a
  change C[x] (C[t] (C[x] a)) = C[t] (C[x] b) at h
  rw [conj_x_a, show C[t] a = b from rfl, conj_x_b, map_mul, map_inv] at h
  change a⁻¹ * b = b⁻¹ * C[t] b at h
  calc
    _ = b * (b⁻¹ * C[t] b) := by group
    _ = _ := by rw [← h, mul_assoc]

private theorem conj_t_c : C[t] c = c := by
  have h : C[t] (C[y] (C[t] a)) = C[y] (C[t] (C[y] a)) := conj_braid braid_yt.symm a
  rw [conj_y_a] at h
  exact h

private theorem conj_y_c : C[y] c = c * b⁻¹ * c := by
  have h : C[y] (C[t] (C[y] b)) = C[t] (C[y] (C[t] b)) := conj_braid braid_yt b
  change C[y] (C[t] c) = C[t] (C[y] (C[t] b)) at h
  rw [conj_t_c, conj_t_b] at h
  simpa only [map_mul, map_inv, conj_y_a, show C[y] b = c from rfl, conj_t_c,
    show C[t] a = b from rfl] using h

private abbrev K : Subgroup artinGroupM := closure {a, b, c}

private theorem a_mem : a ∈ K := subset_closure (by simp)
private theorem b_mem : b ∈ K := subset_closure (by simp)
private theorem c_mem : c ∈ K := subset_closure (by simp)

private theorem normalize_of_conj (g : artinGroupM)
    (ha : C[g] a ∈ K) (hb : C[g] b ∈ K) (hc : C[g] c ∈ K)
    (ha' : a ∈ (K).map C[g]) (hb' : b ∈ (K).map C[g]) (hc' : c ∈ (K).map C[g]) :
    g ∈ normalizer (K : Set artinGroupM) := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  refine le_antisymm ?_ ((closure_le _).mpr ?_)
  · change Subgroup.map (C[g]).toMonoidHom K ≤ K
    rw [MonoidHom.map_closure, closure_le]
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha', hb', hc'⟩

private theorem x_mem_normalizer : x ∈ normalizer (K : Set artinGroupM) := by
  have ha : a ∈ (K).map C[x] := ⟨a, a_mem, conj_x_a⟩
  have hab : a⁻¹ * b ∈ (K).map C[x] := ⟨b, b_mem, conj_x_b⟩
  have hac : a⁻¹ * c ∈ (K).map C[x] := ⟨c, c_mem, conj_x_c⟩
  apply normalize_of_conj x <;> try assumption
  · rw [conj_x_a]; exact a_mem
  · rw [conj_x_b]; exact mul_mem (inv_mem a_mem) b_mem
  · rw [conj_x_c]; exact mul_mem (inv_mem a_mem) c_mem
  · simpa using mul_mem ha hab
  · simpa using mul_mem ha hac

private theorem t_mem_normalizer : t ∈ normalizer (K : Set artinGroupM) := by
  have hb : b ∈ (K).map C[t] := ⟨a, a_mem, rfl⟩
  have hd : b * a⁻¹ * b ∈ (K).map C[t] := ⟨b, b_mem, conj_t_b⟩
  have hc : c ∈ (K).map C[t] := ⟨c, c_mem, conj_t_c⟩
  apply normalize_of_conj t <;> try assumption
  · exact b_mem
  · rw [conj_t_b]; exact mul_mem (mul_mem b_mem (inv_mem a_mem)) b_mem
  · rw [conj_t_c]; exact c_mem
  · convert mul_mem (mul_mem hb (inv_mem hd)) hb using 1
    group

private theorem y_mem_normalizer : y ∈ normalizer (K : Set artinGroupM) := by
  have ha : a ∈ (K).map C[y] := ⟨a, a_mem, conj_y_a⟩
  have hc : c ∈ (K).map C[y] := ⟨b, b_mem, rfl⟩
  have hd : c * b⁻¹ * c ∈ (K).map C[y] := ⟨c, c_mem, conj_y_c⟩
  apply normalize_of_conj y <;> try assumption
  · rw [conj_y_a]; exact a_mem
  · exact c_mem
  · rw [conj_y_c]; exact mul_mem (mul_mem c_mem (inv_mem b_mem)) c_mem
  · convert mul_mem (mul_mem hc (inv_mem hd)) hc using 1
    group

private theorem closure_normal : (K).Normal := by
  apply normalizer_eq_top_iff.mp
  apply eq_top_iff.mpr
  intro g _
  apply PresentedGroup.generated_by artinRelators _ _ g
  intro i
  have hz : z ∈ normalizer (K : Set artinGroupM) := by
    simpa [a, mul_assoc] using mul_mem (le_normalizer a_mem) x_mem_normalizer
  fin_cases i
  · exact x_mem_normalizer
  · exact y_mem_normalizer
  · exact hz
  · exact t_mem_normalizer

/-- **Three generators for the normal closure.** For `a = zx⁻¹`, `b = tat⁻¹` and `c = yby⁻¹`,
`N` is the subgroup generated by `a, b, c`. -/
theorem subgroupN_eq_closure :
    let a := z * x⁻¹
    let b := t * a * t⁻¹
    let c := y * b * y⁻¹
    subgroupN = closure {a, b, c} := by
  change subgroupN = K
  have : K.Normal := closure_normal
  have : subgroupN.Normal := inferInstanceAs (normalClosure {a}).Normal
  have ha : a ∈ subgroupN := subset_normalClosure (Set.mem_singleton a)
  have hb : b ∈ subgroupN := Subgroup.Normal.conj_mem _ ha t
  have hc : c ∈ subgroupN := Subgroup.Normal.conj_mem _ hb y
  apply le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr a_mem))
  apply (closure_le _).mpr
  simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using ⟨ha, hb, hc⟩

private theorem subgroupN_isMulFG : IsMulFG subgroupN :=
  Subgroup.isMulFG_iff_finite.mpr ⟨{a, b, c}, by simp, subgroupN_eq_closure.symm⟩

private theorem not_isMulFG_freeGroup_nat : ¬ IsMulFG (FreeGroup ℕ) := by
  classical
  intro hfg
  obtain ⟨s, hs⟩ := Group.isMulFG_iff.mp hfg
  have hword (g : FreeGroup ℕ) : ∃ l : List (ℕ × Bool), FreeGroup.mk l = g := by
    exact Quot.exists_rep g
  choose w hw using hword
  let letters := s.biUnion fun g => ((w g).map Prod.fst).toFinset
  obtain ⟨i, hi⟩ := letters.exists_notMem
  let f := FreeGroup.lift fun j : ℕ => (if j = i then Multiplicative.ofAdd (1 : ℤ) else 1)
  have hf (g : FreeGroup ℕ) (hg : g ∈ s) : f g = 1 := by
    have ha (p : ℕ × Bool) (hp : p ∈ w g) : p.1 ≠ i := by
      intro e
      apply hi
      exact Finset.mem_biUnion.mpr ⟨g, hg, List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨p, hp, e⟩)⟩
    rw [← hw g, show f = _ from rfl, FreeGroup.lift_mk]
    apply List.prod_eq_one
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    cases p.2 <;> simp [ha p hp]
  have hker : (⊤ : Subgroup (FreeGroup ℕ)) ≤ f.ker := hs ▸ (closure_le f.ker).mpr hf
  have hone := MonoidHom.mem_ker.mp (hker (show FreeGroup.of i ∈ (⊤ : Subgroup _) from trivial))
  simp only [f, FreeGroup.lift_apply_of] at hone
  exact Int.one_ne_zero (congrArg Multiplicative.toAdd hone)

/--
**Negation of $N$ being free of countably infinite rank (Kourovka 8.11), as a statement.** In the
group $M = \langle x, y, z, t \mid [x, y] = [y, z] = [z, x] = (x, t) = (y, t) = (z, t) = 1 \rangle$
with $[u, v] = u^{-1}v^{-1}uv$ and $(u, t) = u^{-1}t^{-1}u^{-1}tut$, the normal closure $N$ of
$zx^{-1}$ is not isomorphic to the free group on a countably infinite basis.
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 8.11 (D. L. Johnson); B. Perron and J. P.
Vannier, Groupe de monodromie géométrique des singularités simples, Math. Ann. 306 (1996), 231-245;
remark of Y. Antolín, Kourovka Notebook 21st issue, Problem 8.11: M is the Artin group of type D₄; N
is a free group of rank 3 and H acts on N faithfully by conjugation (Perron and Vannier); paper,
Corollaire 1 (semidirect product of a free group of rank n - 1 by the braid group B_n) and Théorème
1 (faithfulness), as quoted in Crisp and Paris, arXiv:math/0210438, Propositions 2.3 and 2.5,
https://doi.org/10.1007/BF01445249.
-/
theorem subgroupNFreeOfCountableRank_refuted : ¬ subgroupNFreeOfCountableRank := by
  rintro ⟨e⟩
  exact not_isMulFG_freeGroup_nat ((isMulFG_congr e).mp subgroupN_isMulFG)

/-! ## Freeness of the three generators -/

local notation "F" => FreeGroup (Fin 3)
local notation "v₁" => (FreeGroup.of 0 : F)
local notation "v₂" => (FreeGroup.of 1 : F)
local notation "v₃" => (FreeGroup.of 2 : F)

-- These are the three substitutions of Crisp and Paris, Proposition 2.3(1), for n = 4.
-- Check the inverse substitutions and the braid relations on the free generators.
private def twistX : MulAut F := by
  refine MonoidHom.toMulEquiv (FreeGroup.lift ![v₁, v₁⁻¹ * v₂, v₁⁻¹ * v₃])
    (FreeGroup.lift ![v₁, v₁ * v₂, v₁ * v₃]) ?_ ?_ <;>
    ext i <;> fin_cases i <;> simp [FreeGroup.lift_apply_of]

private def twistT : MulAut F := by
  refine MonoidHom.toMulEquiv (FreeGroup.lift ![v₂, v₂ * v₁⁻¹ * v₂, v₃])
    (FreeGroup.lift ![v₁ * v₂⁻¹ * v₁, v₁, v₃]) ?_ ?_ <;>
    ext i <;> fin_cases i <;> simp [FreeGroup.lift_apply_of, mul_assoc]

private def twistY : MulAut F := by
  refine MonoidHom.toMulEquiv (FreeGroup.lift ![v₁, v₃, v₃ * v₂⁻¹ * v₃])
    (FreeGroup.lift ![v₁, v₂ * v₃⁻¹ * v₂, v₂]) ?_ ?_ <;>
    ext i <;> fin_cases i <;> simp [FreeGroup.lift_apply_of, mul_assoc]

private theorem twistX_of (i : Fin 3) :
    twistX (FreeGroup.of i) = ![v₁, v₁⁻¹ * v₂, v₁⁻¹ * v₃] i := FreeGroup.lift_apply_of

private theorem twistT_of (i : Fin 3) :
    twistT (FreeGroup.of i) = ![v₂, v₂ * v₁⁻¹ * v₂, v₃] i := FreeGroup.lift_apply_of

private theorem twistY_of (i : Fin 3) :
    twistY (FreeGroup.of i) = ![v₁, v₃, v₃ * v₂⁻¹ * v₃] i := FreeGroup.lift_apply_of

private theorem commute_twist : twistX * twistY = twistY * twistX := by
  apply MulEquiv.toMonoidHom_injective
  ext i
  fin_cases i <;> simp [MulAut.mul_apply, twistX_of, twistY_of, mul_assoc]

private theorem twistX_braid : twistT * (twistX * twistT) = twistX * (twistT * twistX) := by
  apply MulEquiv.toMonoidHom_injective
  ext i
  fin_cases i <;> simp [MulAut.mul_apply, twistX_of, twistT_of, mul_assoc]

private theorem twistY_braid : twistT * (twistY * twistT) = twistY * (twistT * twistY) := by
  apply MulEquiv.toMonoidHom_injective
  ext i
  fin_cases i <;> simp [MulAut.mul_apply, twistY_of, twistT_of, mul_assoc]

open SemidirectProduct

local notation "P" => F ⋊[MonoidHom.id (MulAut F)] MulAut F

-- The images of x, y, z, t. Only z has a nontrivial translation part.
private def affineGen : Fin 4 → P :=
  ![inr twistX, inr twistY, inl v₁ * inr twistX, inr twistT]

private theorem affineGen_rels (r : FreeGroup (Fin 4)) (hr : r ∈ artinRelators) :
    FreeGroup.lift affineGen r = 1 := by
  simp only [artinRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [genX, genY, genZ, genT, map_mul, map_inv, FreeGroup.lift_apply_of, mul_assoc,
      inv_mul_eq_iff_eq_mul, mul_one] <;>
    apply SemidirectProduct.ext <;>
    simp [affineGen, twistX_of, twistT_of, twistY_of, commute_twist, twistX_braid, twistY_braid]

private def artinAffine : artinGroupM →* P := PresentedGroup.toGroup affineGen_rels

-- The representation sends a, b, c to the basis in the translation subgroup.
private theorem artinAffine_comp :
    artinAffine.comp (FreeGroup.lift ![a, b, c]) = inl := by
  have ha : artinAffine a = inl v₁ := by simp [a, artinAffine, affineGen]
  have hb : artinAffine b = inl v₂ := by
    rw [b, map_mul, map_mul, ha, map_inv]
    simp [artinAffine, affineGen, ← map_inv, ← inl_aut, twistT_of]
  have hc : artinAffine c = inl v₃ := by
    rw [c, map_mul, map_mul, hb, map_inv]
    simp [artinAffine, affineGen, ← map_inv, ← inl_aut, twistY_of]
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [FreeGroup.lift_apply_of, ha, hb, hc]

/--
Resolved true: the 21st issue marks 8.11 solved: as Antolín pointed out, `M` is the Artin group of
type `D₄`, and Perron and Vannier (1996) proved that `N` is a free group of rank `3`. Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Problem 8.11 (D. L. Johnson); resolution: B. Perron and J. P.
Vannier, Groupe de monodromie géométrique des singularités simples, Math. Ann. 306 (1996), 231-245;
remark of Y. Antolín, Kourovka Notebook 21st issue, Problem 8.11, marked solved: M is the Artin
group of type D₄; N is a free group of rank 3 and H acts on N faithfully by conjugation (Perron and
Vannier); paper, Corollaire 1 (semidirect product of a free group of rank n - 1 by the braid group
B_n) and Théorème 1 (faithfulness), as quoted in Crisp and Paris, arXiv:math/0210438, Propositions
2.3 and 2.5, https://doi.org/10.1007/BF01445249.
-/
theorem subgroupNFreeOfRankThree_holds : subgroupNFreeOfRankThree := by
  let f := FreeGroup.lift ![a, b, c]
  have hi : Function.Injective f := by
    apply Function.Injective.of_comp (f := artinAffine)
    change Function.Injective (artinAffine.comp f)
    rw [artinAffine_comp]
    exact inl_injective
  have hr : f.range = subgroupN := by
    unfold f
    rw [FreeGroup.range_lift_eq_closure, Matrix.range_cons, Matrix.range_cons_cons_empty,
      Set.singleton_union]
    exact subgroupN_eq_closure.symm
  exact ⟨(MulEquiv.subgroupCongr hr.symm).trans (MonoidHom.ofInjective hi).symm⟩

end MathlibExt.GroupTheory.ArtinD4FreeNormalSubgroupKourovka8Problem11Wanted
